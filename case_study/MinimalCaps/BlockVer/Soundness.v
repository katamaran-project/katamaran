(******************************************************************************)
(* Copyright (c) 2020 Steven Keuchel, Dominique Devriese, Sander Huyghebaert  *)
(* All rights reserved.                                                       *)
(*                                                                            *)
(* Redistribution and use in source and binary forms, with or without         *)
(* modification, are permitted provided that the following conditions are     *)
(* met:                                                                       *)
(*                                                                            *)
(* 1. Redistributions of source code must retain the above copyright notice,  *)
(*    this list of conditions and the following disclaimer.                   *)
(*                                                                            *)
(* 2. Redistributions in binary form must reproduce the above copyright       *)
(*    notice, this list of conditions and the following disclaimer in the     *)
(*    documentation and/or other materials provided with the distribution.    *)
(*                                                                            *)
(* THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS        *)
(* "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED  *)
(* TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR *)
(* PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR          *)
(* CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL,      *)
(* EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO,        *)
(* PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR         *)
(* PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF     *)
(* LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING       *)
(* NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS         *)
(* SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.               *)
(******************************************************************************)

(* Soundness of the MinimalCaps block verifier (BlockVer/Verifier.v), for
   partial correctness, following the RISC-V PMP partial block verifier
   (case_study/RiscvPmp/BlockVer/PartialVerifier.v).

   The verifier executes [exec_instr i] for each instruction [i] of a block.
   The machine instead runs [loop], whose [step] checks the pc, reads the
   memory at the pc and decodes it before executing the instruction. The
   soundness statement therefore assumes that the instructions of the block
   are in memory, encoded (see [ptsto_instrs]); the pc checks need no
   assumption: if one fails, the machine fails, which is trivially safe for
   partial correctness. Debug breaks end a block ([BreakEndsBlock]).

   [semWP_loop_step] relates one iteration of [loop] to [exec_instr]; it
   reuses [is_correct_pc_false] from LoopVerification.v for the pc check.
   The rest mirrors the RISC-V proof: [sound_exec_instruction],
   [sound_exec_block_addr], and the final theorems
   [sound_sblock_verification_condition] and
   [sound_sannotated_block_verification_condition]. *)

From Stdlib Require Import
     Classes.Morphisms
     Lists.List
     Strings.String
     ZArith.ZArith
     micromega.Lia.
From Equations Require Import
     Equations.
From Katamaran Require Import
     Environment
     Iris.Instance
     Iris.Base
     Notations
     Semantics
     Sep.Hoare
     Symbolic.Propositions
     Symbolic.Worlds
     MicroSail.ShallowExecutor
     MicroSail.ShallowSoundness
     MicroSail.SymbolicExecutor
     MicroSail.RefineExecutor
     MicroSail.Soundness
     MicroSail.BlockVerifier
     MicroSail.BlockVerifierRefine
     MinimalCaps.BlockVer.Spec
     MinimalCaps.BlockVer.Verifier
     MinimalCaps.Logic
     MinimalCaps.LoopVerification
     MinimalCaps.Machine
     MinimalCaps.Model
     MinimalCaps.Sig.
From iris.base_logic Require lib.gen_heap lib.iprop.
From iris.proofmode Require Import string_ident proofmode.
From stdpp Require namespaces fin_maps.

Set Implicit Arguments.
Import ctx.notations.
Import ctx.resolution.
Import env.notations.
Import ListNotations.
Open Scope string_scope.
Open Scope ctx_scope.

(* Soundness of the contracts and lemmas of the block verifier's
   specification in the Iris model of MinimalCaps. *)
Module MinCapsBlockVerifSpecSound.
  Import MinCapsBlockVerifSpec MinCapsProgramLogic.
  Import MinCapsIrisBase MinCapsIrisInstance MinCapsIrisInstanceWithContracts.
  #[local] Existing Instance mincaps_blockverif_specification.

  Section WithSailGS.
    Context `{sg : sailGS Σ}.
    Import iris.base_logic.lib.gen_heap.

    Lemma rM_sound : ValidContractForeign sep_contract_rM rM.
    Proof.
      intros Γ es δ ι Heq; destruct_syminstance ι; cbn in *.
      iIntros "Hptsto".
      iApply (semWP_foreign (f := rM)).
      iIntros (γ μ) "[Hregs Hmem]".
      iDestruct "Hmem" as (memmap) "[Hmem' %Hmap]".
      iMod (fupd_mask_subseteq empty) as "Hclose"; first set_solver.
      iModIntro.
      iIntros (res γ' μ') "%fcall".
      rewrite Heq in fcall; cbn in fcall.
      dependent elimination fcall.
      repeat iModIntro.
      iPoseProof (gen_heap.gen_heap_valid with "Hmem' Hptsto") as "%Hlook".
      iMod "Hclose" as "_".
      iModIntro.
      iFrame "Hregs".
      iSplitL "Hmem'".
      { iApply (mem_state_interp_not_modified $! Hmap with "Hmem'"). }
      rewrite semWP_val; cbn.
      iFrame "Hptsto".
      apply map_Forall_lookup_1 with (i := address) (x := v) in Hmap; auto.
    Qed.

    Lemma wM_sound : ValidContractForeign sep_contract_wM wM.
    Proof.
      intros Γ es δ ι Heq; destruct_syminstance ι; cbn in *.
      iIntros "Hptsto".
      iApply (semWP_foreign (f := wM)).
      iIntros (γ μ) "[Hregs Hmem]".
      iDestruct "Hmem" as (memmap) "[Hmem' %Hmap]".
      iMod (fupd_mask_subseteq empty) as "Hclose"; first set_solver.
      iModIntro.
      iIntros (res γ' μ') "%fcall".
      rewrite Heq in fcall; cbn in fcall.
      dependent elimination fcall.
      repeat iModIntro.
      iMod (gen_heap.gen_heap_update _ _ _ new_value with "Hmem' Hptsto") as "[Hmem' Hptsto]".
      iMod "Hclose" as "_".
      iModIntro.
      iFrame "Hregs".
      iSplitL "Hmem'".
      { iApply (mem_state_interp_update $! Hmap with "Hmem'"). }
      rewrite semWP_val; cbn.
      iFrame "Hptsto". iPureIntro. split; auto.
    Qed.

    Lemma dI_sound : ValidContractForeign sep_contract_dI dI.
    Proof.
      intros Γ es δ ι Heq; destruct_syminstance ι; cbn.
      now iIntros "[%HFalse _]".
    Qed.

    Lemma foreignSem : ForeignSem.
    Proof. intros Δ τ f; destruct f; eauto using rM_sound, wM_sound, dI_sound. Qed.

    Lemma lemSem : LemmaSem.
    Proof. intros Δ []; intros ι; destruct_syminstance ι; cbn; auto. Qed.

    Lemma contractsSound : ⊢ ValidContractEnvSem CEnv.
    Proof. iIntros (σs σ f). done. Qed.

  End WithSailGS.

End MinCapsBlockVerifSpecSound.

(* Soundness of the block verifier: a verified block, with its instructions
   in memory, runs from its precondition to its postcondition, or fails. *)
Module MinCapsBlockVerifSound.
  Import MinCapsProgram MinCapsSignature MinCapsProgramLogic.
  Import MinCapsIrisPrelims MinCapsIrisBase MinCapsIrisInstance MinCapsIrisInstanceWithContracts.
  Import MinCapsBlockVerifSpec MinCapsBlockVerifSpecSound.
  Import MinCapsBlockVerifAnnot MinCapsBlockVerifKit MinCapsBlockVerifier MinCapsBlockVerifierRefine.
  Import MinCapsShallowExec MinCapsShallowSoundness.
  #[local] Existing Instance mincaps_blockverif_specification.

  Section Soundness.
    Import iris.base_logic.lib.iprop iris.base_logic.lib.gen_heap iris.proofmode.proofmode.
    Import CHeapSpec.
    Context `{sg : sailGS Σ}.

    Local Notation "r '↦' val" := (reg_pointsTo r val) (at level 70).
    Local Ltac wp_fail :=
      repeat (first [done | rewrite semWP_fail; iModIntro; cbn | iModIntro]).

    Definition WP_loop : iProp Σ := semWP [env] (FunDef loop) (fun _ _ => True%I).

    (* The instruction [i] is in memory, encoded, at the cursor of [c]. *)
    Definition ptsto_instr (c : Val ty.cap) (i : Instruction) : iProp Σ :=
      ∃ n, ⌜pure_decode n = inr i⌝ ∗ pointsto (cap_cursor c) (DfracOwn 1) (inl n).

    Fixpoint ptsto_instrs (c : Val ty.cap) (instrs : list Instruction) : iProp Σ :=
      match instrs with
      | cons i instrs' => ptsto_instr c i ∗ ptsto_instrs (cnext_pc c) instrs'
      | nil       => True
      end.

    (* One iteration of [loop] executes [exec_instr] on the instruction at the
       pc, or fails. *)
    Lemma semWP_loop_step (c : Val ty.cap) (n : Z) (i : Instruction) :
      pure_decode n = inr i ->
      ⊢ pc ↦ c -∗ pointsto (cap_cursor c) (DfracOwn 1) (inl n) -∗
        (pc ↦ c -∗ pointsto (cap_cursor c) (DfracOwn 1) (inl n) -∗
           semWP [env].["i"∷ty.instr ↦ i] (FunDef exec_instr)
             (λ v _, match v with inl _ => WP_loop | inr _ => True end)) -∗
        WP_loop.
      Proof.
        iIntros (Hdec) "Hpc Hi Hk".
        unfold WP_loop at 2. cbn [FunDef]. unfold fun_loop.
        iApply semWP_seq. iApply semWP_call_inline. cbn [FunDef]. unfold fun_step.
        iApply semWP_let. iApply semWP_read_register. iExists c. iFrame "Hpc". iIntros "Hpc".
        iApply semWP_let. iApply semWP_call_inline. cbn.
        iApply (semWP_mono with "[]"). { iApply (is_correct_pc_false eq_refl). }
        iIntros ([v|m] δ') "Hv"; cbn; last first.
        { rewrite semWP_fail. iModIntro. cbn. rewrite semWP_fail. auto. }
        iDestruct "Hv" as "->".
        unfold stm_if. iApply semWP_pattern_match. iApply semWP_exp. cbn.
        destruct (decide_correct_pc c) eqn:Hcpc; cbn; last first.
        { rewrite semWP_fail. iModIntro. cbn. rewrite semWP_fail. auto. }
        iApply semWP_seq. iApply semWP_call_inline. cbn [FunDef]. unfold fun_exec.
        iApply semWP_let. iApply semWP_read_register. iExists c. iFrame "Hpc". iIntros "Hpc".
        destruct c as [p b e a]. iApply semWP_pattern_match. iApply semWP_exp. cbn.
        iApply semWP_seq. iApply semWP_lemmak. rewrite semWP_val. iModIntro. cbn.
        iApply semWP_let. iApply semWP_call_inline. cbn [FunDef]. unfold fun_read_mem.
        iApply semWP_pattern_match. iApply semWP_exp. cbn.
        iApply semWP_let. iApply semWP_call_inline. cbn [FunDef]. unfold fun_within_bounds.
        iApply semWP_pattern_match. iApply semWP_exp. cbn. iApply semWP_exp. cbn.
        iApply semWP_seq. unfold stm_assert. iApply (semWP_assertk with "[-] []"); cbn; last first.
        { iIntros (_). wp_fail. }
        iIntros (Hq). rewrite semWP_val. iModIntro. cbn.
        iApply (semWP_foreign (f := rM)).
        iIntros (γ μ) "[Hregs Hmem]".
        iDestruct "Hmem" as (memmap) "[Hmem' %Hmap]".
        iMod (fupd_mask_subseteq empty) as "Hclose"; first set_solver.
        iModIntro.
        iIntros (res γ' μ') "%fcall". cbn in fcall.
        dependent elimination fcall.
        repeat iModIntro.
        iPoseProof (gen_heap_valid with "Hmem' Hi") as "%Hlook".
        iMod "Hclose" as "_".
        iModIntro.
        iFrame "Hregs".
        iSplitL "Hmem'".
        { iApply (mem_state_interp_not_modified $! Hmap with "Hmem'"). }
        apply map_Forall_lookup_1 with (i := a) (x := inl n) in Hmap; auto. cbn in Hmap.
        rewrite semWP_val. iModIntro. cbn. unfold fun_rM. rewrite Hmap.
        iApply semWP_pattern_match. iApply semWP_exp. cbn.
        iApply semWP_let.
        iApply (semWP_foreign (f := dI)).
        iIntros (γ1 μ1) "Hstate".
        iMod (fupd_mask_subseteq empty) as "Hclose"; first set_solver.
        iModIntro.
        iIntros (res γ2 μ2) "%fcall". cbn in fcall.
        dependent elimination fcall. rewrite Hdec.
        repeat iModIntro. iMod "Hclose" as "_". iModIntro. iFrame "Hstate".
        rewrite semWP_val. iModIntro. cbn.
        iApply semWP_call_inline. cbn.
        iApply (semWP_mono with "(Hk Hpc Hi)").
        iIntros ([v|m] δ) "H"; cbn; last wp_fail.
        rewrite semWP_val. iModIntro. cbn.
        iApply semWP_call_inline. iExact "H".
      Qed.

    Lemma cnext_pc_m_sound (a : Val ty_pc) (Φ : Val ty_pc -> SCHeap -> Prop) h :
      cnext_pc_m (M := CHeapSpec) a Φ h -> Φ (cnext_pc a) h.
    Proof.
      destruct a as [p b e c]. unfold cnext_pc_m. cbn. intros H.
      exact (H p b e c eq_refl).
    Qed.

    Lemma sound_exec_instruction {i} a Φ (h : SCHeap) :
      cexec_instruction (M := CHeapSpec) i a Φ h ->
      ⊢ semTriple (instr_args i) (interpret_scheap h ∗ pc ↦ a) instr_stm
          (fun _ _ => ∃ an, pc ↦ an ∗ ∃ h' : SCHeap, interpret_scheap h' ∧ ⌜Φ an h'⌝).
    Proof.
      cbv [cexec_instruction instr_prologue instr_epilogue inline_fuel CHeapSpecM.produce
           CStoreT.evalStoreT CHeapSpecM.bind CHeapSpecM.pure CHeapSpecM.demonic CHeapSpecM.angelic
           CHeapSpecM.assert_formula CHeapSpecM.produce_chunk CHeapSpec.cheapspecm_cheapspec
           CHeapSpec.bind CHeapSpec.pure CHeapSpec.demonic CHeapSpec.angelic
           CHeapSpec.assert_formula CHeapSpec.produce_chunk CHeapSpec.lift_purespec
           CPureSpec.produce_chunk CPureSpec.pure CPureSpec.demonic CPureSpec.angelic
           CPureSpec.assert_formula CPureSpec.assert_pathcondition].
      cbn - [CHeapSpecM.consume instr_stm instr_args].
      intros Hverif%sound_cexec. iIntros "[Hheap Hpc]".
      iApply (semWP_mono with "[-]").
      { iApply (sound_stm foreignSem lemSem Hverif with "[] [$Hpc $Hheap]").
        iApply contractsSound. }
      iIntros ([v|m] _); last done; iIntros "(%h1 & Hh1 & %Htrip)". clear Hverif.
      cbn - [CHeapSpecM.consume] in Htrip. destruct Htrip as [an Htrip].
      iPoseProof (consume_sound _ _ Htrip with "Hh1") as "[Hpc (%h2 & Hh2 & %HΦ)]".
      iExists an. cbn. by iFrame.
    Qed.

    Lemma sound_exec_block_addr {instrs ainstr apc} Φ (h : SCHeap) :
      cexec_block_addr (M := CHeapSpec) instrs ainstr apc Φ h ->
      interpret_scheap h ∗ pc ↦ apc ∗ ptsto_instrs ainstr instrs ⊢
      (∀ an, pc ↦ an ∗ ptsto_instrs ainstr instrs ∗
             (∃ h', interpret_scheap h' ∧ ⌜Φ an h'⌝) -∗ WP_loop) -∗ WP_loop.
    Proof.
      revert ainstr apc Φ h.
      induction instrs as [|i instrs]; cbn [cexec_block_addr ptsto_instrs];
        intros ainstr apc Φ h;
        cbv [CHeapSpecM.bind CHeapSpecM.pure CHeapSpecM.assert_formula
             CHeapSpec.cheapspecm_cheapspec CHeapSpec.bind CHeapSpec.pure
             CHeapSpec.assert_formula CHeapSpec.lift_purespec
             CPureSpec.pure CPureSpec.assert_formula].
      - intros HΦ. iIntros "(Hh & Hpc & _) Hk".
        iApply "Hk"; iFrame; auto.
      - intros [-> Hverif%sound_exec_instruction].
        iIntros "(Hh & Hpc & [(%n & %Hdec & Hi) Hinstrs]) Hk".
        iApply (semWP_loop_step _ Hdec with "Hpc Hi"). iIntros "Hpc Hi".
        iApply (semWP_mono with "[Hh Hpc]"). { iApply (Hverif with "[$Hh $Hpc]"). }
        iIntros ([v|m] δ); cbn - [cnext_pc_m]; last by iIntros "_".
        iIntros "(%an & Hpc & %h' & Hh' & %Hk')".
        apply cnext_pc_m_sound in Hk'.
        iApply (IHinstrs _ _ _ _ Hk' with "[$Hh' $Hpc $Hinstrs]").
        iIntros (an2) "(Hpc & Hinstrs & HPOST)".
        iApply ("Hk" with "[$Hpc $HPOST $Hinstrs Hi]").
        iExists n. by iFrame.
    Qed.

    Definition semTripleBlock (PRE : Val ty.cap -> iProp Σ) (instrs : list Instruction)
      (POST : Val ty.cap -> Val ty.cap -> iProp Σ) : iProp Σ :=
      (∀ a,
         (PRE a ∗ pc ↦ a ∗ ptsto_instrs a instrs) -∗
         (∀ an, pc ↦ an ∗ ptsto_instrs a instrs ∗ POST a an -∗ WP_loop) -∗
         WP_loop)%I.
    #[global] Arguments semTripleBlock PRE%_I instrs POST%_I.

    Lemma sound_cexec_triple_addr {Γ : LCtx} {pre post instrs} {ι : Valuation Γ} :
      cexec_triple_addr (M := CHeapSpec) pre instrs post (fun _ _ => True) []%list ->
      ⊢ semTripleBlock (λ a, asn.interpret pre (ι.[a_var∷ty_pc ↦ a])) instrs
          (λ a an, asn.interpret post (ι.[a_var∷ty_pc ↦ a].[an_var∷ty_pc ↦ an])).
    Proof.
      cbv [cexec_triple_addr].
      cbn [CHeapSpecM.bind CHeapSpecM.demonic CHeapSpec.cheapspecm_cheapspec
           CHeapSpec.bind CHeapSpec.demonic CHeapSpec.lift_purespec CPureSpec.demonic].
      cbv [CHeapSpec.bind CHeapSpec.demonic CHeapSpec.lift_purespec CPureSpec.demonic].
      iIntros (Htrip a) "(Hpre & Hpc & Hinstrs) Hk".
      rewrite CHeapSpec.wp_demonic_ctx in Htrip.
      specialize (Htrip ι a). apply produce_sound in Htrip.
      iPoseProof (Htrip with "[$] Hpre") as "(%h2 & [Hh2 %Hexec])". clear Htrip.
      apply sound_exec_block_addr in Hexec.
      iApply (Hexec with "[$]"). clear Hexec.
      iIntros (an2) "(Hpc & Hinstrs & (%h3 & [Hh3 %Hconsume]))".
      apply consume_sound in Hconsume.
      iPoseProof (Hconsume with "Hh3") as "[HPOST _]".
      iApply ("Hk" with "[$]").
    Qed.

    Lemma sound_sblock_verification_condition {Γ pre post instrs} :
      safeE (postprocess2 (sblock_verification_condition pre instrs post wnil)) ->
      forall ι : Valuation Γ,
      ⊢ semTripleBlock (λ a, asn.interpret pre (ι.[a_var∷ty_pc ↦ a])) instrs
          (λ a an, asn.interpret post (ι.[a_var∷ty_pc ↦ a].[an_var∷ty_pc ↦ an])).
    Proof.
      intros Hverif ι.
      apply sound_cexec_triple_addr.
      apply (safeE_safe env.nil), postprocess2_sound in Hverif.
      apply LogicalSoundness.psafe_safe in Hverif; [|done].
      revert Hverif.
      apply (rexec_triple_addr (RM := @RHeapSpec)).
      - easy.
      - easy.
      - easy.
      - constructor.
    Qed.

    (* Annotated blocks. Debug breaks end the block, so that the
       postcondition can be checked at any point. *)

    Lemma sound_exec_annotated_block_addr {instrs ainstr apc} (h : SCHeap)
      (POST : Val ty_pc -> iProp Σ) :
      cexec_annotated_block_addr (M := CHeapSpec) BreakEndsBlock instrs ainstr apc
        (fun res h' => interpret_scheap h' ⊢ POST res) h ->
      ⊢ ((interpret_scheap h ∗ pc ↦ apc ∗ ptsto_instrs ainstr (omap extract_instr instrs)) -∗
         (∀ an, pc ↦ an ∗ ptsto_instrs ainstr (omap extract_instr instrs) ∗ POST an -∗ WP_loop) -∗
         WP_loop)%I.
    Proof.
      revert ainstr apc h POST.
      induction instrs as [|instr instrs];
        cbn [cexec_annotated_block_addr omap ptsto_instrs]; intros ainstr apc h POST.
      - cbv [CHeapSpecM.pure CHeapSpec.cheapspecm_cheapspec CHeapSpec.pure].
        iIntros (->) "(Hpre & Hpc & _) Hk".
        iApply "Hk"; iFrame. by cbn.
      - cbv [CHeapSpecM.bind CHeapSpecM.pure CHeapSpecM.assert_formula
             CHeapSpec.cheapspecm_cheapspec CHeapSpec.bind CHeapSpec.pure
             CHeapSpec.assert_formula CHeapSpec.lift_purespec
             CPureSpec.pure CPureSpec.assert_formula].
        destruct instr as [i| |Δ lem es]; cbn [extract_instr omap list_omap ptsto_instrs].
        + intros [-> Hverif%sound_exec_instruction]. cbn [extract_instr ptsto_instrs].
          iIntros "(Hh & Hpc & [(%n & %Hdec & Hi) Hinstrs]) Hk".
          iApply (semWP_loop_step _ Hdec with "Hpc Hi"). iIntros "Hpc Hi".
          iApply (semWP_mono with "[Hh Hpc]"). { iApply (Hverif with "[$Hh $Hpc]"). }
          iIntros ([v|m] δ); cbn - [cnext_pc_m]; last by iIntros "_".
          iIntros "(%an & Hpc & %h' & Hh' & %Hk')".
          apply cnext_pc_m_sound, IHinstrs in Hk'.
          iApply (Hk' with "[$Hh' $Hpc $Hinstrs]").
          iIntros (an2) "(Hpc & Hinstrs & HPOST)".
          iApply ("Hk" with "[$Hpc $HPOST $Hinstrs Hi]").
          iExists n. by iFrame.
        + iIntros (->) "(Hh & Hpc & Hinstrs) Hk".
          now iApply ("Hk" with "[$Hpc $Hinstrs Hh]").
        + iIntros (Hlemcall) "(Hh & Hpc & Hinstrs) Hk".
          pose proof (Hlem := lemSem lem).
          apply call_lemma_sound in Hlemcall.
          destruct (LEnv lem) as [Σl δl req ens]. destruct Hlemcall. cbn in *.
          iPoseProof (H with "Hh") as "(%ι & %Heq & Hreq & Hk2)". clear H.
          iPoseProof (Hlem with "Hreq") as "Hens".
          iPoseProof ("Hk2" with "Hens") as "(%h' & Hh' & %Hk2)".
          apply IHinstrs in Hk2.
          iApply (Hk2 with "[$Hh' $Hpc $Hinstrs] Hk").
    Qed.

    Definition semTripleAnnotatedBlock (PRE : Val ty.cap -> iProp Σ)
      (instrs : list (AnnotInstr Instruction))
      (POST : Val ty.cap -> Val ty.cap -> iProp Σ) : iProp Σ :=
      semTripleBlock PRE (omap extract_instr instrs) POST.
    #[global] Arguments semTripleAnnotatedBlock PRE%_I instrs POST%_I.

    Lemma sound_cexec_annotated_block_triple_addr {Γ pre post instrs} :
      cexec_annotated_block_triple_addr (M := CHeapSpec) BreakEndsBlock (Σ := Γ)
        pre instrs post (λ _ _ , True) []%list ->
      forall ι : Valuation Γ,
      ⊢ semTripleAnnotatedBlock (λ a, asn.interpret pre (ι.[a_var∷ty_pc ↦ a])) instrs
          (λ a an, asn.interpret post (ι.[a_var∷ty_pc ↦ a].[an_var∷ty_pc ↦ an])).
    Proof.
      intros Hexec ι.
      iIntros (a) "(Hpre & Hpc & Hinstrs) Hk".
      hnf in Hexec.
      cbn [CHeapSpecM.bind CHeapSpecM.demonic CHeapSpec.cheapspecm_cheapspec
           CHeapSpec.bind CHeapSpec.demonic CHeapSpec.lift_purespec
           CPureSpec.demonic] in Hexec.
      cbv [CHeapSpec.bind CHeapSpec.demonic CHeapSpec.lift_purespec
           CPureSpec.demonic] in Hexec.
      rewrite CHeapSpec.wp_demonic_ctx in Hexec.
      specialize (Hexec ι a).
      iPoseProof (produce_sound _ _ Hexec with "[//] [$Hpre]") as "(%h2 & Hh2 & %Hexec')".
      clear Hexec.
      iApply (sound_exec_annotated_block_addr (apc := a) h2 with "[$Hh2 $Hpc $Hinstrs]"); auto.
      revert Hexec'.
      apply (mon_cexec_annotated_block_addr BreakEndsBlock (RM := @MHeapSpec)).
      intros [? ?] ? <- h3 Hcons.
      iIntros "Hh3".
      now iPoseProof (consume_sound _ _ Hcons with "Hh3") as "[Hcons _]".
    Qed.

    Lemma sound_sannotated_block_verification_condition {Γ pre post instrs} :
      safeE (postprocess2 (sannotated_block_verification_condition BreakEndsBlock (Σ := Γ)
                            pre instrs post wnil)) ->
      forall ι : Valuation Γ,
      ⊢ semTripleAnnotatedBlock (λ a, asn.interpret pre (ι.[a_var∷ty_pc ↦ a])) instrs
          (λ a an, asn.interpret post (ι.[a_var∷ty_pc ↦ a].[an_var∷ty_pc ↦ an])).
    Proof.
      unfold sannotated_block_verification_condition, SHeapSpec.run.
      intros Hverif ι.
      apply sound_cexec_annotated_block_triple_addr.
      apply (safeE_safe env.nil), postprocess2_sound in Hverif.
      apply LogicalSoundness.psafe_safe in Hverif; [|done].
      revert Hverif.
      apply (rexec_annotated_block_triple_addr (RM := @RHeapSpec)).
      - easy.
      - easy.
      - easy.
      - constructor.
    Qed.

  End Soundness.
End MinCapsBlockVerifSound.
