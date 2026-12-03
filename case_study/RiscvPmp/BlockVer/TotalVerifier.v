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

Module ns := stdpp.namespaces.

(*   Definition pmp_entry_cfg := ty_prod ty_pmpcfg_ent ty_xlenbits. *)

Module Type RiscvPmpBlockVerifTotalVerifier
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

      (* we hardcode reasoning about the right execution for now *)

      #[local] Notation "a '↦' t" := (reg_pointsTo a t) (at level 70).
      #[local] Notation "a '↦ₘ' t" := (interp_ptsto a t) (at level 70).

      Context {Σ} {GS : sailGS Σ}.

      Definition exec_instructions_prologue (a : Val ty_xlenbits) (l : list AST) : iProp Σ :=
        pc ↦ a ∗
        ptsto_instrs a l ∗
        ∃ v, nextpc ↦ v.

      Definition exec_instructions_epilogue (a an : Val ty_xlenbits) (l : list AST) : iProp Σ :=
        pc ↦ an ∗
        ptsto_instrs a l ∗
        ∃ v, nextpc ↦ v.

      Fixpoint step_n (instrs : list AST) (ainstr apc : Val ty_xlenbits) (POST : Val ty_xlenbits -> iProp Σ) : iProp Σ :=
        match instrs with
        | []   => POST apc
        | i :: instrs => ⌜ainstr = apc⌝
                  ∗ (asn.interpret (instr_prologue i) [env].["a"∷ty_xlenbits ↦ ainstr]  -∗
                     semTWP [env] fun_loop_body
                       (λ v δ, match v with
                               | inl v => ∃ na, asn.interpret (instr_epilogue i) [env].["a"∷ty_xlenbits ↦ ainstr].["an"∷ty_xlenbits ↦ na] ∗ step_n instrs (bv.add ainstr bv_instrsize) na POST
                               | inr _ =>
                                 if fail_rule_pre
                                 then True
                                 else False
                               end)%I)
        end.

      Lemma step_n_mono {instrs : list AST} {a apc : Val ty_xlenbits} {POST1 POST2 : Val ty_xlenbits -> iProp Σ} :
        step_n instrs a apc POST1 -∗
        (∀ an, POST1 an -∗ POST2 an) -∗
        step_n instrs a apc POST2.
      Proof.
        revert a apc.
        iInduction instrs as [|instr instrs]; iIntros (a apc) "H HPOSTS".
        - cbn. now iApply "HPOSTS".
        - cbn. iDestruct "H" as "(<- & H)". iSplitR; first auto.
          iIntros "Hpro". iSpecialize ("H" with "Hpro").
          iApply (semTWP_mono with "H").
          iIntros ([] ?); auto.
          iIntros "H". iDestruct "H" as "(%na & $ & H)".
          iApply ("IHinstrs" with "H HPOSTS").
      Qed.

      Definition stepTriple (l : list AST) (a apc : Val ty_xlenbits)
        (PRE : Val ty_xlenbits -> iProp Σ) (POST : Val ty_xlenbits -> Val ty_xlenbits -> iProp Σ) : iProp Σ :=
        PRE a -∗
          step_n l a apc (POST a).

      Definition semTripleOneInstrStep (PRE : Val ty_xlenbits -> iProp Σ) (instr : AST) (POST : Val ty_xlenbits -> Val ty_xlenbits -> iProp Σ) (a : Val ty_xlenbits) : iProp Σ :=
        stepTriple [instr] a a PRE POST.

      Definition semTripleBlock (PRE : Val ty_xlenbits -> iProp Σ) (a : Val ty_xlenbits) (instrs : list AST) (POST : Val ty_xlenbits -> Val ty_xlenbits -> iProp Σ) : iProp Σ :=
        stepTriple instrs a a PRE POST.

      Lemma sound_exec_instruction {instr} a Φ (h : SCHeap) :
        cexec_instruction (M := CHeapSpec) instr a Φ h ->
        ⊢ semTripleOneInstrStep (λ a, interpret_scheap h) instr
          (λ a an, ∃ h' : SCHeap, interpret_scheap h' ∧ ⌜Φ an h'⌝) a.
      Proof.
        cbv [cexec_instruction instr_prologue instr_stm instr_args inline_fuel CHeapSpecM.produce
             CStoreT.evalStoreT CHeapSpecM.bind CHeapSpecM.pure CHeapSpecM.demonic CHeapSpecM.angelic
             CHeapSpecM.assert_formula CHeapSpecM.produce_chunk CHeapSpecM.error
             CHeapSpec.cheapspecm_cheapspec CHeapSpec.bind CHeapSpec.pure CHeapSpec.demonic
             CHeapSpec.angelic CHeapSpec.assert_formula CHeapSpec.produce_chunk
             CHeapSpec.error CHeapSpec.lift_purespec CPureSpec.produce_chunk CPureSpec.pure
             CPureSpec.demonic CPureSpec.angelic CPureSpec.assert_formula
             CPureSpec.assert_pathcondition].
        cbn - [CHeapSpecM.consume].
        iIntros (Hverif) "Hheap". iSplitR; first auto.
        iIntros "(Hpc & Hinstr & [%npc Hnpc])". cbn.
        specialize (Hverif npc). apply sound_cexec in Hverif.
        iApply (semTWP_mono with "[-]").
        iApply (sound_tstm (callgraph.mkNode loop_body) TforeignSemBlockVerif lemSemBlockVerif Hverif with "[] [$]").
        - apply callgraph.InvokedByStmList_WellFormed_aux; auto.
        - iIntros (n R) "!>". iApply TcontractsSound. iPureIntro.
          apply (Transitive_Closure.Acc_inv_trans _ _ _ _ R).
          apply accessible_loop_body.
        - iIntros ([v|m] _); last done; iIntros "(%h1 & Hh1 & %Htrip)". clear Hverif.
          cbn - [CHeapSpecM.consume] in Htrip. destruct Htrip as [an Htrip].
          iPoseProof (consume_sound _ _ Htrip with "Hh1")
            as "[(Hpc & Hinstr & Han) (%h2 & Hh2 & %HΦ)]".
          iExists an. iFrame "Hpc Hinstr Han".
          iExists h2. by iFrame.
      Qed.

      Lemma sound_exec_block_addr {instrs ainstr apc} Φ (h : SCHeap) :
        cexec_block_addr (M := CHeapSpec) instrs ainstr apc Φ h ->
        ⊢ (stepTriple instrs ainstr apc (λ a, interpret_scheap h)
             (λ a an, ∃ h', interpret_scheap h' ∧ ⌜Φ an h'⌝))%I.
      Proof.
        revert ainstr apc Φ h.
        iInduction instrs as [|instr instrs]; cbn [cexec_block_addr]; iIntros (ainstr apc Φ h);
          cbv [cnext_pc_m cnext_pc CHeapSpecM.bind CHeapSpecM.pure CHeapSpecM.demonic CHeapSpecM.angelic
             CHeapSpecM.assert_formula CHeapSpecM.produce_chunk CHeapSpecM.error
             CHeapSpec.cheapspecm_cheapspec CHeapSpec.bind CHeapSpec.pure CHeapSpec.demonic
             CHeapSpec.angelic CHeapSpec.assert_formula CHeapSpec.produce_chunk
             CHeapSpec.error CHeapSpec.lift_purespec CPureSpec.produce_chunk CPureSpec.pure
             CPureSpec.demonic CPureSpec.angelic CPureSpec.assert_formula
             CPureSpec.assert_pathcondition].
        - iIntros (HΦ) "Hh". iFrame "Hh". done.
        - iIntros ([-> Hverif%sound_exec_instruction]).
          unfold semTripleOneInstrStep, semTTriple in Hverif.
          iIntros "Hh". iSplitR; first auto.
          iIntros "(Hpc & Hinstr & Hnpc)".
          iPoseProof (Hverif with "[$]") as "(_ & H)".
          cbn. iSpecialize ("H" with "[$]").
          iApply (semTWP_mono with "H").
          iIntros ([] ?); auto.
          iIntros "(%an & Hepi & %h' & Hh' & %Hexec)".
          iFrame "Hepi".
          destruct instrs. cbn.
          + iExists h'. now iFrame "Hh'".
          + remember Hexec as Hexec'.
            cbn [cexec_block_addr] in Hexec'.
            cbv [cnext_pc_m cnext_pc CHeapSpecM.bind CHeapSpecM.pure CHeapSpecM.demonic CHeapSpecM.angelic
             CHeapSpecM.assert_formula CHeapSpecM.produce_chunk CHeapSpecM.error
             CHeapSpec.cheapspecm_cheapspec CHeapSpec.bind CHeapSpec.pure CHeapSpec.demonic
             CHeapSpec.angelic CHeapSpec.assert_formula CHeapSpec.produce_chunk
             CHeapSpec.error CHeapSpec.lift_purespec CPureSpec.produce_chunk CPureSpec.pure
             CPureSpec.demonic CPureSpec.angelic CPureSpec.assert_formula
             CPureSpec.assert_pathcondition] in Hexec'.
            destruct Hexec' as [<- Hexec']. clear HeqHexec' Hexec'.
            iSpecialize ("IHinstrs" $! _ _ _ _ Hexec with "[$]").
            iApply (step_n_mono with "IHinstrs"). auto.
      Qed.

      Lemma sound_cexec_triple_addr {Γ : LCtx} {pre post instrs} {ι : Valuation Γ} {a : Val ty_xlenbits} :
        cexec_triple_addr (M := CHeapSpec) pre instrs post (fun _ _ => True) []%list ->
        ⊢ semTripleBlock (λ a : Val ty_xlenbits, asn.interpret pre (ι.[("a"::ty_xlenbits) ↦ a])) a instrs
            (λ a na : Val ty_xlenbits, asn.interpret post (ι.[("a"::ty_xlenbits) ↦ a].[("an"::ty_xlenbits) ↦ na])).
      Proof.
        cbv [cexec_triple_addr].
        cbn [CHeapSpecM.bind CHeapSpecM.demonic CHeapSpec.cheapspecm_cheapspec
             CHeapSpec.bind CHeapSpec.demonic CHeapSpec.lift_purespec CPureSpec.demonic].
        cbv [CHeapSpec.bind CHeapSpec.demonic CHeapSpec.lift_purespec CPureSpec.demonic].
        iIntros (Htrip). unfold semTripleBlock, stepTriple.
        rewrite CHeapSpec.wp_demonic_ctx in Htrip.
        specialize (Htrip ι a). apply produce_sound in Htrip.
        destruct instrs as [|instr instrs].
        - iIntros "Hpre".
          iPoseProof (Htrip with "[$] Hpre") as "(%h2 & [Hh2 %Hexec])". clear Htrip.
          apply sound_exec_block_addr in Hexec.
          iPoseProof (Hexec with "[$]") as "H". clear Hexec.
          iDestruct "H" as "(%h' & Hh' & %Hconsume)".
          apply consume_sound in Hconsume.
          iDestruct (Hconsume with "Hh'") as "($ & _)".
        - iIntros "Hpre".
          iPoseProof (Htrip with "[$] Hpre") as "(%h2 & [Hh2 %Hexec])". clear Htrip.
          apply sound_exec_block_addr in Hexec.
          iPoseProof (Hexec with "[$]") as "H". clear Hexec.
          iApply (step_n_mono with "H").
          iIntros (an) "(%h' & Hh' & %Hconsume)".
          apply consume_sound in Hconsume.
          iDestruct (Hconsume with "Hh'") as "($ & _)".
      Qed.

      Lemma sound_cblock_verification_condition {Γ pre post a instrs} :
        cblock_verification_condition pre instrs post ->
        forall ι : Valuation Γ,
        ⊢ semTripleBlock (fun a => asn.interpret pre (ι.[("a"::ty_xlenbits) ↦ a]))
            a instrs
            (fun a na => asn.interpret post (ι.[("a"::ty_xlenbits) ↦ a].[("an"::ty_xlenbits) ↦ na])).
      Proof.
        intros Hverif ι.
        now apply sound_cexec_triple_addr.
      Qed.

      Lemma sound_sblock_verification_condition {Γ pre post a instrs} :
        safeE (postprocess2 (sblock_verification_condition pre instrs post wnil)) ->
        forall ι : Valuation Γ,
        ⊢ semTripleBlock (fun a => asn.interpret pre (ι.[("a"::ty_xlenbits) ↦ a]))
            a instrs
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

      Lemma WP_loop_semTTriple : ∀ PRE POST,
        PRE -∗
        semTTriple [env] PRE fun_loop_body POST -∗
        (∀ v1 δ1, POST v1 δ1 -∗ WP_loop) -∗
        WP_loop.
      Proof.
        iIntros (PRE POST) "HPRE Htrip Hk".
        unfold semTTriple.
        iSpecialize ("Htrip" with "HPRE").
        unfold WP_loop at 2.
        iApply semWP_fun_loop. iSplit; last done. iIntros (Γon δon).
        iApply semWP_seq.
        iApply semWP_call_inline.
        iPoseProof (semTWP_semWP with "Htrip") as "Htrip".
        iApply (semWP_mono with "Htrip").
        iIntros ([] ?) "H"; auto.
        iSpecialize ("Hk" with "H").
        now iApply semWP_call_inline.
      Qed.

      Lemma WP_loop_semTripleBlock : ∀ PRE a instrs POST,
        (exec_instructions_prologue a instrs) -∗
        (PRE a) -∗
        semTripleBlock PRE a instrs POST -∗
        (∀ an, POST a an ∗ exec_instructions_epilogue a an instrs -∗ WP_loop) -∗
        WP_loop.
      Proof.
        iIntros (PRE a instrs).
        iRevert (PRE a).
        iInduction instrs as [|instr instrs] "IH";
          iIntros (PRE a POST) "Hpro HPRE Htrip Hk".
        - cbn. iSpecialize ("Htrip" with "HPRE").
          iApply ("Hk" with "[$Htrip $Hpro]").
        - cbn. iDestruct ("Htrip" with "HPRE") as "(_ & Htrip)".
          iDestruct "Hpro" as "(Hpc & Hinstrs & Hnpc)"; cbn.
          iEval (rewrite ptsto_instrs_cons) in "Hinstrs".
          iDestruct "Hinstrs" as "(Hinstr & Hinstrs)".
          iSpecialize ("Htrip" with "[$]").
          unfold WP_loop at 4.
          iApply semWP_fun_loop. iSplit; last done. iIntros (Γon δon).
          iApply semWP_seq.
          iApply semWP_call_inline. simpl.
          rewrite semTWP_semWP.
          iApply (semWP_mono with "Htrip").
          iIntros ([] ?) "H"; auto.
          iDestruct "H" as "(%na & (Hpc & Hinstr & Hnpc) & Htrip)".
          iApply semWP_call_inline.
          destruct instrs.
          + cbn. iApply ("Hk" with "[$Htrip $Hpc $Hnpc Hinstr]").
            iEval (rewrite ptsto_instrs_cons ptsto_instrs_nil). by iFrame.
          + cbn. iDestruct "Htrip" as "(<- & Htrip)".
            iApply ("IH" $! (λ _, True)%I _ (λ a' an, ⌜a' = bv.add a bv_instrsize⌝ ∗ POST a an)%I with "[$Hpc $Hinstrs $Hnpc] [] [Htrip]");
              auto.
            { iIntros "_". iSplitR; first auto. iIntros "H".
              iSpecialize ("Htrip" with "H"). iApply (semTWP_mono with "Htrip").
              iIntros ([] ?); auto.
              iIntros "(%na & Hepi & H)". iExists na. iFrame "Hepi".
              iApply (step_n_mono with "H").
              iIntros (an) "$"; auto. }
            iIntros (an) "([-> HPOST] & Hpc & Hinstrs & Hnpc)".
            iApply ("Hk" with "[$HPOST $Hpc $Hnpc Hinstr Hinstrs]").
            iEval (rewrite ptsto_instrs_cons). iFrame.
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
        cexec_annotated_block_addr (M := CHeapSpec) BreakFails instrs ainstr apc (fun res h' => interpret_scheap h' ⊢ POST res) h ->
        (⊢ (stepTriple (filter_AST instrs) ainstr apc (λ a, interpret_scheap h) (λ a an, POST an)))%I.
      Proof.
        intros lemSem.
        revert ainstr apc h POST.
        induction instrs as [|instr instrs]; cbn [cexec_annotated_block_addr filter_AST];
          intros ainstr apc h POST;
          cbv [cnext_pc_m cnext_pc CHeapSpecM.bind CHeapSpecM.pure CHeapSpecM.demonic CHeapSpecM.angelic
             CHeapSpecM.assert_formula CHeapSpecM.produce_chunk CHeapSpecM.error
             CHeapSpec.cheapspecm_cheapspec CHeapSpec.bind CHeapSpec.pure CHeapSpec.demonic
             CHeapSpec.angelic CHeapSpec.assert_formula CHeapSpec.produce_chunk
             CHeapSpec.error CHeapSpec.lift_purespec CPureSpec.produce_chunk CPureSpec.pure
             CPureSpec.demonic CPureSpec.angelic CPureSpec.assert_formula
             CPureSpec.assert_pathcondition]; auto.
        - iIntros (H) "Hh". iApply (H with "Hh").
        - destruct instr as [instr | | Δ lem es].
          + intros [-> Hverif%sound_exec_instruction].
            cbn. iIntros "Hh".
            iPoseProof (Hverif with "Hh") as "H".
            iApply (step_n_mono with "H").
            iIntros (an) "(%h' & Hh' & %Hexec)".
            iPoseProof (IHinstrs _ _ _ _ Hexec) as "IH".
            destruct (filter_AST instrs).
            * cbn. now iApply "IH".
            * now iSpecialize ("IH" with "Hh'").
          + iIntros ([]).
          + intros Hexec.
            apply call_lemma_sound in Hexec.
            unfold blockver_spec in Hexec.
            cbn [LEnv riscvpmp_blockverif_specification] in Hexec.
            pose proof (lemSem _ lem) as H. cbn in H.
            destruct (lemma_environment lem) as [lvars lpats req ens].
            destruct Hexec as [lvars' lpats' req' ens' Hexec].
            cbn. destruct (filter_AST instrs) eqn:Einstrs.
            * cbn. iIntros "Hh". iPoseProof (Hexec with "Hh") as "H".
              iDestruct "H" as "(%ι & %Hes & Hreq & H)".
              cbn in H.
              iPoseProof (H ι with "Hreq") as "Hens".
              iDestruct ("H" with "Hens") as "(%h' & Hh' & %Hexec')".
              iPoseProof (IHinstrs _ _ _ _ Hexec') as "H".
              iApply ("H" with "Hh'").
            * cbn. iIntros "Hh".
              iPoseProof (Hexec with "Hh") as "H".
              iDestruct "H" as "(%ι & %Hes & Hreq & H)".
              cbn in H.
              iPoseProof (H ι with "Hreq") as "Hens".
              iDestruct ("H" with "Hens") as "(%h' & Hh' & %Hexec')".
              iPoseProof (IHinstrs _ _ _ _ Hexec') as "H".
              iSpecialize ("H" with "Hh'").
              now simpl.
      Qed.

      Lemma sound_cexec_annotated_block_triple_addr {Γ pre post a instrs} :
        LemmaSem ->
        (cexec_annotated_block_triple_addr (M := CHeapSpec) BreakFails (Σ := Γ) pre instrs post (λ _ _ , True) []%list) ->
        forall ι : Valuation Γ,
          ⊢ semTripleBlock (λ a : Val ty_xlenbits, asn.interpret pre (ι.[("a"::ty_xlenbits) ↦ a])) a (filter_AST instrs)
            (λ a na : Val ty_xlenbits, asn.interpret post (ι.[("a"::ty_xlenbits) ↦ a].[("an"::ty_xlenbits) ↦ na])).
      Proof.
        intros lemSem Hexec ι.
        hnf in Hexec.
        cbn [CHeapSpecM.bind CHeapSpecM.demonic CHeapSpec.cheapspecm_cheapspec
             CHeapSpec.bind CHeapSpec.demonic CHeapSpec.lift_purespec
             CPureSpec.demonic] in Hexec.
        cbv [CHeapSpec.bind CHeapSpec.demonic CHeapSpec.lift_purespec
             CPureSpec.demonic] in Hexec.
        rewrite CHeapSpec.wp_demonic_ctx in Hexec.
        specialize (Hexec ι a).
        destruct (filter_AST instrs) as [|ainstr ainstrs] eqn:Einstrs.
        - cbn. iIntros "Hpre".
          iPoseProof (produce_sound _ _ Hexec with "[//] [$Hpre]") as "(%h2 & Hh2 & %Hexec')".
          iRevert "Hh2".
          iAssert (stepTriple (filter_AST instrs) a a (λ _, interpret_scheap h2) (λ _ an, asn.interpret post ι.["a"∷ty_xlenbits ↦ a].["an"∷ty_xlenbits ↦ an]) -∗
                   (interpret_scheap h2 -∗ asn.interpret post ι.["a"∷ty_xlenbits ↦ a].["an"∷ty_xlenbits ↦ a]))%I as "Himpl".
          { rewrite Einstrs. cbn. iIntros "$". }
          iApply "Himpl". iClear "Himpl".
          iApply (sound_exec_annotated_block_addr (apc := a) h2); auto.
          eapply (mon_cexec_annotated_block_addr BreakFails (RM := @MHeapSpec)).
          intros ? ? <- h3 Hcons.
          iIntros "Hh3".
          iPoseProof (consume_sound _ _ Hcons with "Hh3") as "[Hcons _]".
          iFrame.
          apply Hexec'.
        - cbn. iIntros "Hpre". iSplitR; first auto.
          iPoseProof (produce_sound _ _ Hexec with "[//] [$Hpre]") as "(%h2 & Hh2 & %Hexec')".
          clear Hexec.
          iRevert "Hh2".
          iAssert (stepTriple (filter_AST instrs) a a (λ _, interpret_scheap h2) (λ _ an, asn.interpret post ι.["a"∷ty_xlenbits ↦ a].["an"∷ty_xlenbits ↦ an]) -∗
                   interpret_scheap h2 -∗
                   asn.interpret (instr_prologue ainstr) [env].["a"∷ty_xlenbits ↦ a] -∗
                   semTWP [env] fun_loop_body
                       (λ (v : IVal ty.unit) (_ : NamedEnv Val [ctx]),
                         match v with
                         | inl _ =>
                           ∃ na : bv 32,
                             asn.interpret (instr_epilogue ainstr) [env].["a"∷ty_xlenbits ↦ a].["an"∷ty_xlenbits ↦ na] ∗
                             step_n ainstrs (bv.add a bv_instrsize) na
                               (λ an : bv 32, asn.interpret post ι.["a"∷ty_xlenbits ↦ a].["an"∷ty_xlenbits ↦ an])
                         | inr _ => False
                         end))%I as "Himpl".
          { rewrite Einstrs. cbn. iIntros "H Hh2 Hpro".
            iDestruct ("H" with "Hh2") as "(_ & H)".
            now iSpecialize ("H" with "Hpro"). }
          iApply "Himpl". iClear "Himpl".
          iApply (sound_exec_annotated_block_addr (apc := a) h2); auto.
          eapply (mon_cexec_annotated_block_addr BreakFails (RM := @MHeapSpec)).
          intros ? ? <- h3 Hcons.
          iIntros "Hh3".
          iPoseProof (consume_sound _ _ Hcons with "Hh3") as "[Hcons _]".
          iFrame.
          apply Hexec'.
      Qed.

      Lemma sound_sannotated_block_verification_condition {Γ pre post a instrs} :
        LemmaSem ->
        safeE (postprocess2 (sannotated_block_verification_condition BreakFails (Σ := Γ)
                               pre instrs post wnil)) ->
        forall ι : Valuation Γ,
          ⊢ semTripleBlock (fun a => asn.interpret pre (ι.[("a"::ty_xlenbits) ↦ a]))
              a (filter_AST instrs) (fun a na => asn.interpret post (ι.[("a"::ty_xlenbits) ↦ a].[("an"::ty_xlenbits) ↦ na])).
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

End RiscvPmpBlockVerifTotalVerifier.
