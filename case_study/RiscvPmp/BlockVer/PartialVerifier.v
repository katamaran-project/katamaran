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

From Stdlib Require Import
     Classes.Morphisms_Prop
     ZArith.ZArith
     Lists.List
     micromega.Lia
     Strings.String.
From Equations Require Import
     Equations.
From Katamaran Require Import
     Iris.Instance
     Iris.Base
     Notations
     Semantics
     Bitvector
     Refinement.Monads
     Sep.Hoare
     Symbolic.Propositions
     Symbolic.Solver
     Symbolic.Worlds
     MicroSail.ShallowExecutor
     MicroSail.ShallowSoundness
     MicroSail.SymbolicExecutor
     MicroSail.RefineExecutor
     MicroSail.Soundness
     RiscvPmp.Model
     MicroSail.BlockVerifier
     RiscvPmp.BlockVer.Spec
     RiscvPmp.BlockVer.Verifier
     RiscvPmp.IrisModel
     RiscvPmp.IrisInstance
     RiscvPmp.Machine
     RiscvPmp.Logic
     RiscvPmp.trace
     RiscvPmp.Sig.
From iris.base_logic Require lib.gen_heap lib.iprop invariants.
From iris.bi Require interface big_op.
From iris.algebra Require dfrac.
From iris.program_logic Require weakestpre adequacy.
From iris.proofmode Require string_ident proofmode.
From stdpp Require namespaces.

Import RiscvPmpProgram.

Set Implicit Arguments.
Import ctx.resolution.
Import ctx.notations.
Import env.notations.
Import ListNotations.
Open Scope string_scope.
Open Scope ctx_scope.
Open Scope Z_scope.

Module RiscvPmpBlockVerifPartialVerifier
  (LOR : LeftOrRight)
  (Import RVPCOM : RiscvPmpIrisBaseCommon)
  (Import RVPBASE : RiscvPmpIrisBase LOR RVPCOM)
  (Import RVPPRED : RiscvPmpIrisInstancePredicates LOR RVPCOM RVPBASE)
  (Import RVPINST : RiscvPmpIrisInstance LOR RVPCOM RVPBASE RVPPRED)
  (Import RVPCONTR : RiscvPmpIrisInstanceWithContracts LOR RVPCOM RVPBASE RVPPRED RVPINST).

  Import RiscvPmpBlockVerifKit RiscvPmpBlockVerifier RiscvPmpBlockVerifierRefine.

  Section BlockVerificationDerived.

    Import RiscvPmpExecutor.

    Import RiscvPmpShallowExec.

    Import RiscvPmpBlockVerifSpec.

    Section Soundness.

      Import iris.base_logic.lib.iprop iris.proofmode.proofmode.
      Import RiscvPmpProgramLogic.
      Import RiscvPmpProgramLogic.ProgLog.
      Import RiscvPmpShallowSoundness.
      Import CHeapSpec.

      Context {Σ} {GS : sailGS Σ}.

      Fixpoint ptsto_instrs (a : Val ty_word) (instrs : list AST) : iProp Σ :=
        match instrs with
        | cons inst insts => (interp_ptsto_instr a inst ∗ ptsto_instrs (bv.add a bv_instrsize) insts)%I
        | nil => True%I
        end.
      (* Arguments ptsto_instrs {Σ H} a%_Z_scope instrs%_list_scope : simpl never. *)

      Definition semTripleOneInstrStep (PRE : iProp Σ) (instr : AST) (POST : Val ty_word -> iProp Σ) (a : Val ty_word) : iProp Σ :=
        semTriple [env] (PRE ∗ (∃ v, lptsreg nextpc v) ∗ lptsreg pc a ∗ interp_ptsto_instr a instr)
          (FunDef RiscvPmpProgram.loop_body)
          (fun ret _ => (∃ an, lptsreg nextpc an ∗ lptsreg pc an ∗ POST an) ∗ interp_ptsto_instr a instr)%I.

      Definition semTripleBlock (PRE : Val ty_word -> iProp Σ) (instrs : list AST) (POST : Val ty_word -> Val ty_word -> iProp Σ) : iProp Σ :=
        (∀ a,
           (PRE a ∗ pc ↦ᵣ a ∗ (∃ v, nextpc ↦ᵣ v) ∗ ptsto_instrs a instrs) -∗
           (∀ an, pc ↦ᵣ an ∗ (∃ v, nextpc ↦ᵣ v) ∗ ptsto_instrs a instrs ∗ POST a an -∗ WP_loop) -∗
           WP_loop)%I.
      #[global] Arguments semTripleBlock PRE%_I instrs POST%_I.

      Lemma sound_stm_aux {τ} {PRE} {s : Stm [ctx] τ} {POST} :
        ⦃ PRE ⦄ s; [env] ⦃ POST ⦄ → ⊢ semTriple [env] PRE s POST.
      Proof.
        iIntros (Htrip) "PRE".
        iApply sound_stm; eauto using foreignSemBlockVerif, lemSemBlockVerif.
        iApply contractsSound.
      Qed.

      Lemma sound_exec_instruction {instr} a Φ (h : SCHeap) :
        cexec_instruction (M := CHeapSpec) instr a Φ h ->
        ⊢ semTripleOneInstrStep (interpret_scheap h) instr
            (fun an => ∃ h' : SCHeap, interpret_scheap h' ∧ ⌜Φ an h'⌝) a.
      Proof.
        cbv [cexec_instruction instr_prologue instr_stm instr_args inline_fuel CHeapSpecM.produce
             CStoreT.evalStoreT CHeapSpecM.bind CHeapSpecM.pure CHeapSpecM.demonic CHeapSpecM.angelic
             CHeapSpecM.assert_formula CHeapSpecM.produce_chunk CHeapSpec.cheapspecm_cheapspec
             CHeapSpec.bind CHeapSpec.pure CHeapSpec.demonic CHeapSpec.angelic
             CHeapSpec.assert_formula CHeapSpec.produce_chunk CHeapSpec.lift_purespec
             CPureSpec.produce_chunk CPureSpec.pure CPureSpec.demonic CPureSpec.angelic
             CPureSpec.assert_formula CPureSpec.assert_pathcondition].
        cbn - [CHeapSpecM.consume].
        iIntros (Hverif) "(Hheap & [%npc Hnpc] & Hpc & Hinstrs)".
        specialize (Hverif npc). apply sound_cexec in Hverif.
        iApply (semWP_mono with "[-]").
        iApply (sound_stm foreignSemBlockVerif lemSemBlockVerif Hverif with "[] [$]").
        iApply contractsSound.
        iIntros ([v|m] _); last done; iIntros "(%h1 & Hh1 & %Htrip)". clear Hverif.
        cbn - [CHeapSpecM.consume] in Htrip. destruct Htrip as [an Htrip].
        iPoseProof (consume_sound _ _ Htrip with "Hh1")
          as "[(Hpc & $ & Han) (%h2 & Hh2 & %HΦ)]".
        iExists an. cbn. by iFrame.
      Qed.

      Lemma sound_exec_block_addr {instrs ainstr apc} Φ (h : SCHeap) :
        cexec_block_addr (M := CHeapSpec) instrs ainstr apc Φ h ->
        interpret_scheap h ∗ lptsreg pc apc ∗ (∃ v, lptsreg nextpc v) ∗ ptsto_instrs ainstr instrs ⊢
        (∀ an, lptsreg pc an ∗ (∃ v, lptsreg nextpc v) ∗ ptsto_instrs ainstr instrs ∗
               (∃ h', interpret_scheap h' ∧ ⌜Φ an h'⌝) -∗ WP_loop) -∗ WP_loop.
      Proof.
        revert ainstr apc Φ h.
        induction instrs as [|instr instrs]; cbn [cexec_block_addr]; intros ainstr apc Φ h;
          cbv [cnext_pc_m cnext_pc CHeapSpecM.bind CHeapSpecM.pure CHeapSpecM.demonic CHeapSpecM.angelic
             CHeapSpecM.assert_formula CHeapSpecM.produce_chunk CHeapSpec.cheapspecm_cheapspec
             CHeapSpec.bind CHeapSpec.pure CHeapSpec.demonic CHeapSpec.angelic
             CHeapSpec.assert_formula CHeapSpec.produce_chunk CHeapSpec.lift_purespec
             CPureSpec.produce_chunk CPureSpec.pure CPureSpec.demonic CPureSpec.angelic
             CPureSpec.assert_formula CPureSpec.assert_pathcondition].
        - intros HΦ. iIntros "(Hpre & Hpc & Hnpc & _) Hk".
          iApply "Hk"; iFrame; auto.
        - intros [-> Hverif%sound_exec_instruction].
          unfold semTripleOneInstrStep, semTriple in Hverif.
          iIntros "(Hh & Hpc & Hnpc & Hinstr & Hinstrs) Hk".
          iApply semWP_fun_loop. iSplit; last done. iIntros (Γon δon).
          iApply semWP_seq.
          iApply semWP_call_inline.
          iApply (semWP_mono with "[-Hinstrs Hk] [Hinstrs Hk]").
          iApply Hverif. iFrame. clear Hverif.
          cbn.
          iIntros ([v|m] _); last (iIntros "_"; now rewrite semWP_fail);
            iIntros "([%an (Hnpc & Hpc & Hk2)] & Hinstr)".
          iDestruct "Hk2" as "(%h' & Hh' & %Hexec)".
          specialize (IHinstrs _ _ _ _ Hexec). clear Hexec.
          iApply (semWP_call_inline loop).
          iApply (IHinstrs with "[$Hh' $Hpc Hnpc $Hinstrs]").
          { now iExists an. }
          iIntros (an2) "(Hpc & Hnpc & Hinstrs & HPOST)".
          iApply ("Hk" with "[$]").
      Qed.

      Lemma sound_cexec_triple_addr {Γ : LCtx} {pre post instrs} {ι : Valuation Γ} :
        cexec_triple_addr (M := CHeapSpec) pre instrs post (fun _ _ => True) []%list ->
        ⊢ semTripleBlock (λ a : Val ty_word, asn.interpret pre (ι.[("a"::ty_xlenbits) ↦ a])) instrs
            (λ a na : Val ty_word, asn.interpret post (ι.[("a"::ty_xlenbits) ↦ a].[("an"::ty_xlenbits) ↦ na])).
      Proof.
        cbv [cexec_triple_addr].
        cbn [CHeapSpecM.bind CHeapSpecM.demonic CHeapSpec.cheapspecm_cheapspec
             CHeapSpec.bind CHeapSpec.demonic CHeapSpec.lift_purespec CPureSpec.demonic].
        cbv [CHeapSpec.bind CHeapSpec.demonic CHeapSpec.lift_purespec CPureSpec.demonic].
        iIntros (Htrip a) "(Hpre & Hpc & Hnpc & Hinstrs) Hk".
        rewrite CHeapSpec.wp_demonic_ctx in Htrip.
        specialize (Htrip ι a). apply produce_sound in Htrip.
        iPoseProof (Htrip with "[$] Hpre") as "(%h2 & [Hh2 %Hexec])". clear Htrip.
        apply sound_exec_block_addr in Hexec.
        iApply (Hexec with "[$]"). clear Hexec.
        iIntros (an2) "(Hpc & Hnpc & Hinstrs & (%h3 & [Hh3 %Hconsume]))".
        apply consume_sound in Hconsume.
        iPoseProof (Hconsume with "Hh3") as "[HPOST Hheap]".
        iApply ("Hk" with "[$]").
      Qed.

      Lemma sound_cblock_verification_condition {Γ pre post instrs} :
        cblock_verification_condition pre instrs post ->
        forall ι : Valuation Γ,
        ⊢ semTripleBlock (fun a => asn.interpret pre (ι.[("a"::ty_xlenbits) ↦ a]))
            instrs
            (fun a na => asn.interpret post (ι.[("a"::ty_xlenbits) ↦ a].[("an"::ty_xlenbits) ↦ na])).
      Proof.
        intros Hverif ι.
        now apply sound_cexec_triple_addr.
      Qed.

      Lemma sound_sblock_verification_condition {Γ pre post instrs} :
        safeE (postprocess2 (sblock_verification_condition pre instrs post wnil)) ->
        forall ι : Valuation Γ,
        ⊢ semTripleBlock (fun a => asn.interpret pre (ι.[("a"::ty_xlenbits) ↦ a]))
            instrs
            (fun a na => asn.interpret post (ι.[("a"::ty_xlenbits) ↦ a].[("an"::ty_xlenbits) ↦ na])).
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

    End Soundness.

  End BlockVerificationDerived.

  Section AnnotatedBlockVerification.

    Import RiscvPmpBlockVerifSpec.

    Section Soundness.

      Import iris.base_logic.lib.iprop iris.proofmode.proofmode.
      Import RiscvPmpProgramLogic.
      Import RiscvPmpProgramLogic.ProgLog.
      Import RiscvPmpShallowSoundness.
      Import CHeapSpec.

      Context {Σ} {GS : sailGS Σ} {rG : trivGS Σ}.

      Lemma sound_exec_annotated_block_addr {instrs ainstr apc} (h : SCHeap) (POST : Val ty_xlenbits -> iProp Σ) :
        LemmaSem ->
        cexec_annotated_block_addr (M := CHeapSpec) BreakEndsBlock instrs ainstr apc (fun res h' => interpret_scheap h' ⊢ POST res) h ->
        ⊢ ((interpret_scheap h ∗ lptsreg pc apc ∗ (∃ v, lptsreg nextpc v) ∗ ptsto_instrs ainstr (omap extract_AST instrs)) -∗
           (∀ an, lptsreg pc an ∗ (∃ v, lptsreg nextpc v) ∗ ptsto_instrs ainstr (omap extract_AST instrs) ∗ POST an -∗ WP_loop) -∗
           WP_loop)%I.
      Proof.
        intros lemSem.
        revert ainstr apc h POST.
        induction instrs as [|instr instrs]; cbn; intros ainstr apc h POST.
        - iIntros (->) "(Hpre & Hpc & Hnpc & _) Hk".
          iApply "Hk"; iFrame.
        - cbv [cnext_pc_m cnext_pc CHeapSpecM.bind CHeapSpecM.pure CHeapSpecM.demonic CHeapSpecM.angelic
             CHeapSpecM.assert_formula CHeapSpecM.produce_chunk CHeapSpec.cheapspecm_cheapspec
             CHeapSpec.bind CHeapSpec.pure CHeapSpec.demonic CHeapSpec.angelic
             CHeapSpec.assert_formula CHeapSpec.produce_chunk CHeapSpec.lift_purespec
             CPureSpec.produce_chunk CPureSpec.pure CPureSpec.demonic CPureSpec.angelic
             CPureSpec.assert_formula CPureSpec.assert_pathcondition].
          destruct instr as [instr| |Δ lem es].
          + intros [-> Hverif]. cbn [extract_AST extract_instr ptsto_instrs].
            iIntros "(Hh & Hpc & Hnpc & Hinstr & Hinstrs) Hk".
            iApply semWP_fun_loop. iSplit; last done. iIntros (Γon δon).
            iApply semWP_seq.
            iApply semWP_call_inline.
            iApply (semWP_mono with "[-Hinstrs Hk]").
            { iApply (sound_exec_instruction Hverif). iFrame. }
            clear Hverif.
            iIntros ([v|m] _); last (iIntros "_"; now rewrite semWP_fail);
              iIntros "([%an (Hnpc & Hpc & (%h2 & Hh2 & %Hverif))] & Hinstr)".
            iApply (semWP_call_inline loop).
            specialize (IHinstrs _ _ _ _ Hverif).
            iApply (IHinstrs with "[$Hh2 $Hpc Hnpc $Hinstrs]").
            by iExists _.
            iIntros (an2) "(Hpc & Hnpc & Hinstrs & HPOST)".
            iApply ("Hk" with "[$]").
          + iIntros (->) "(Hh & Hpc & Hnpc & Hinstrs) Hk".
            now iApply ("Hk" with "[$Hpc $Hnpc $Hinstrs Hh]").
          + iIntros (Hlemcall) "(Hh & Hpc & Hnpc & Hinstrs) Hk".
            pose proof (Hlem := lemSem _ lem). cbn in Hlem.
            apply call_lemma_sound in Hlemcall. destruct Hlemcall. cbn in *.
            iPoseProof (H with "Hh") as "(%ι & %Heq & Hreq & Hk2)". clear H.
            iPoseProof (Hlem with "Hreq") as "Hens".
            iPoseProof ("Hk2" with "Hens") as "(%h' & Hh' & %Hk2)".
            apply IHinstrs in Hk2.
            iApply (Hk2 with "[$Hh' $Hpc $Hnpc $Hinstrs] Hk").
      Qed.

      Definition semTripleAnnotatedBlock (PRE : Val ty_word -> iProp Σ)
        (instrs : list (AnnotInstr AST)) (POST : Val ty_word -> Val ty_word -> iProp Σ) : iProp Σ :=
        (∀ a,
           (PRE a ∗ pc ↦ᵣ a ∗ (∃ v, nextpc ↦ᵣ v) ∗ ptsto_instrs a (omap extract_AST instrs)) -∗
           (∀ an, pc ↦ᵣ an ∗ (∃ v, nextpc ↦ᵣ v) ∗ ptsto_instrs a (omap extract_AST instrs) ∗ POST a an -∗ WP_loop) -∗
           WP_loop)%I.
      Global Arguments semTripleAnnotatedBlock PRE%_I instrs POST%_I.

      Lemma sound_cexec_annotated_block_triple_addr {Γ pre post instrs} :
        LemmaSem ->
        (cexec_annotated_block_triple_addr (M := CHeapSpec) BreakEndsBlock (Σ := Γ) pre instrs post (λ _ _ , True) []%list) ->
        forall ι : Valuation Γ,
        ⊢ semTripleAnnotatedBlock (λ a : Val ty_word, asn.interpret pre (ι.[("a"::ty_xlenbits) ↦ a])) instrs
            (λ a na : Val ty_word, asn.interpret post (ι.[("a"::ty_xlenbits) ↦ a].[("an"::ty_xlenbits) ↦ na])).
      Proof.
        intros lemSem Hexec ι.
        iIntros (a) "(Hpre & Hpc & Hnpc & Hinstrs) Hk".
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
        iApply (sound_exec_annotated_block_addr (apc := a) h2 with "[$Hh2 $Hpc $Hnpc $Hinstrs]"); auto.
        revert Hexec'.
        apply (mon_cexec_annotated_block_addr BreakEndsBlock (RM := @MHeapSpec)).
        intros [? ?] ? <- h3 Hcons.
        iIntros "Hh3".
        now iPoseProof (consume_sound _ _ Hcons with "Hh3") as "[Hcons _]".
      Qed.

      Lemma sound_sannotated_block_verification_condition {Γ pre post instrs} :
        LemmaSem ->
        safeE (postprocess2 (sannotated_block_verification_condition BreakEndsBlock (Σ := Γ)
                              pre instrs post wnil)) ->
        forall ι : Valuation Γ,
        ⊢ semTripleAnnotatedBlock (fun a => asn.interpret pre (ι.[("a"::ty_xlenbits) ↦ a]))
            instrs (fun a na => asn.interpret post (ι.[("a"::ty_xlenbits) ↦ a].[("an"::ty_xlenbits) ↦ na])).
      Proof.
        unfold sannotated_block_verification_condition, SHeapSpec.run.
        intros lemSem Hverif ι.
        apply sound_cexec_annotated_block_triple_addr; auto.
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

  End AnnotatedBlockVerification.
End RiscvPmpBlockVerifPartialVerifier.
