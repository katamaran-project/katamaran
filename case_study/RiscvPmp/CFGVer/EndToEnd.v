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


(* ========================================================================= *)
(* EndToEnd.v — generic end-to-end wiring.                                   *)
(*                                                                           *)
(* From a cfg_vc (the VC) to noninterferent_strong: the                     *)
(* cfg_instrs_* contract lemmas, gen_implpre (machine-level register         *)
(* initialization to the generated register precondition), the              *)
(* cfg_instrs_endToEnd_gen / cfg_instrs_endToEnd wiring, ni_cells /          *)
(* ni_of_cells (the bridge's conclusion and its step to the kernel           *)
(* statement), and gen_implpre_data (the data-memory ImplPre).  The one      *)
(* generator bridge, gen_prog_noninterferent, lives in GenProg.v.            *)
(* ========================================================================= *)

From Coq Require Import
     ZArith.ZArith
     Lists.List
     micromega.Lia
     Strings.String.
From Katamaran Require Import
     Notations
     Bitvector
     Semantics
     RiscvPmp.CFGVer.Spec
     RiscvPmp.Machine
     RiscvPmp.Sig.
From stdpp Require Import gmap.
From Katamaran Require Import
     RiscvPmp.CFGVer.Verifier
     RiscvPmp.CFGVer.VerifierRel
     RiscvPmp.CFGVer.SpecIris
     RiscvPmp.CFGVer.TablesRel
     RiscvPmp.CFGVer.Noninterference
     RiscvPmp.CFGVer.SpecLists
     RiscvPmp.CFGVer.Tables
     RiscvPmp.CFGVer.Contracts
     RiscvPmp.CFGVer.GenSegment
     RiscvPmp.CFGVer.Adequacy.
(* The sealed validity the bridges take (PLAN-valid-blk-annot.md
   Phase 4).  Re-exported so that the Result files keep seeing solve_valid. *)
From Katamaran Require Export RiscvPmp.CFGVer.Validity.
(* The statement front-end (PLAN-spec-layer D25): every Result file states its
   memory as `compile start <regions>`. *)
From Katamaran Require Export RiscvPmp.CFGVer.Layout.
From iris.base_logic Require Import lib.gen_heap lib.iprop invariants.
From iris.bi Require interface big_op.
From iris.algebra Require dfrac big_op.
From iris.program_logic Require weakestpre adequacy.
From iris.proofmode Require string_ident tactics.
From stdpp Require namespaces.
From Equations Require Import Equations.

Import RiscvPmpProgram.

Set Implicit Arguments.
Import ctx.resolution.
Import ctx.notations.
Import bv.notations.
Import env.notations.
Import ListNotations.

Import RiscvPmpCFGVerifExecutor.
Import Assembly.
Import RiscvPmp.Sig.
Import iris.proofmode.tactics.
Import iris.proofmode.tactics.
Import IrisInstanceBinary.
Import RiscvPmpIrisInstance2.
Import RiscvPmpSemantics.
Import RiscvPmpIrisAdeqParams2.
Import SmallStepNotations.
Import IrisModelBinary.RiscvPmpIrisBase2.
Import iris.algebra.excl.
Import iris.algebra.gmap.
Import IrisModel.RiscvPmpIrisBase.


  Lemma cfg_instrs_verified_with_mem `{sailGS2 Σ} {instrs} exit_addr γ1 γ2
    {R} {ι : Valuation R}
    (data_specs : list mem_cell) (μ1 μ2 : Memory)
    (contract : @CFGVerifierContract R)
    (* THE CONTRACT, VALID -- sealed (PLAN-valid-blk-annot.md Phase 4): no
       annotated list, no raw VC, no block premise at this level. *)
    (valid_contract : ValidCFGVerifierContract contract)
    (contractInstrs : cfg_instrs contract = instrs)
    (init_addr : N)
    (contractPlacement : inst (T := fun Σ => Term Σ ty_xlenbits) (cfg_placement contract) ι
                      = ty.SyncVal (@bv.of_N xlenbits init_addr))
    (Hleninstrs : (init_addr + 4 * N.of_nat (length instrs) < lenAddr)%N)
    (HexitFaith : etable_rel (w := wlctx R)
                     (ty.SyncVal (bv.of_N exit_addr)) (cfg_exit contract) ι)
    (ImplPre : interp_gprs_with_registers γ1 γ2 ∗
               interp_mem_with_public_memory μ1 μ2 data_specs ∗
               cur_privilege ↦ᵣ ty.SyncVal Machine ∗
               interp_inv_constant_time -∗
               asn.interpret (extend_to_minimal_pre (cfg_precondition contract))
                 ι.["a"∷ty_xlenbits ↦ SyncVal (bv.of_N init_addr)]) :
    RiscvPmpProgram.read_register γ1 cur_privilege = Machine ->
    RiscvPmpProgram.read_register γ2 cur_privilege = Machine ->
    RiscvPmpProgram.read_register γ1 pc = (bv.of_N init_addr) ->
    RiscvPmpProgram.read_register γ2 pc = (bv.of_N init_addr) ->
    ⊢ own_regstore2 γ1 γ2 ∗
      ptsto_instrs
        (instrs_of_list (bv.of_N init_addr) instrs) ∗
      interp_mem_with_public_memory μ1 μ2 data_specs ∗
      interp_inv_constant_time
    -∗ exitCond_WP2_loop (atPc exit_addr).
  Proof.
    (* THE SEAL COMES OFF HERE, once per chain (PLAN-valid-blk-annot.md
       Phase 4): the annotated program `instrs'` exists only inside this
       proof.  Memory is stated over the spec `instrs`, which is `strip
       instrs'`; the executor-level lemmas want the projection of the map over
       instrs' (fmap_instrs_of_list; `unfold strip` because strip is not
       syntactically `map`). *)
    apply ValidCFGVerifierContract_elim in valid_contract.
    destruct valid_contract as (instrs' & valid_contract & Hstrip & Hval).
    subst instrs.
    rewrite <- Hstrip in Hleninstrs. rewrite strip_length in Hleninstrs.
    assert (Hbridge : instrs_of_list (bv.of_N init_addr) (cfg_instrs contract)
                    = ai_instr <$> instrs_of_list (bv.of_N init_addr) instrs')
      by (rewrite <- Hstrip; unfold strip; now rewrite fmap_instrs_of_list).
    rewrite Hbridge. clear Hbridge Hstrip.
    assert (Hbs : forall wds : bv xlenbits -> bv word,
                   ⊢ blocksSound wds (instrs_of_list (bv.of_N init_addr) instrs'))
      by (intros wds; apply blocksSound_of_annotsValid, Hval).
    iIntros (γ1curpriv γ2curpriv γ1pc γ2pc) "Hpre".
    iDestruct "Hpre" as "(Hregs & Hinstrs & Hmem & #Hinv)".
    cbn.
    iDestruct "Hregs" as
      "(Hpc & Hnpc & Hstatus & Htvec & Hcause & Hepc & Hpriv & Hregs)".
    rewrite γ1curpriv γ1pc γ2curpriv γ2pc.
    rewrite !regPstsTo_sync_is_nonsync.
    unfold exitCond_WP2_loop.
    destruct contract.
    cbn in valid_contract, contractPlacement,
      HexitFaith, ImplPre.
    unfold cfg_vc, Valid_CFG_VC, CFG_VC_triple in valid_contract.
    assert (Hif : itable_rel (w := wlctx R)
                    (instrs_of_list (bv.of_N init_addr) instrs')
                    (table_of_list cfg_placement 0 instrs') ι).
    { apply itable_faith_of_list; [exact contractPlacement|].
      apply table_bound_of_lenAddr, Hleninstrs. }
    (* Hbs discharges the block premise vacuously, so this end-to-end theorem
       is exactly as strong as before the hook existed. *)
    iApply (sound_scfg_verification_condition_myWP2
              valid_contract _ Hif HexitFaith
              Hbs
              $! (SyncVal (bv.of_N init_addr))
              with "[Hpc Hnpc Hstatus Htvec Hcause Hepc Hpriv Hregs Hinstrs Hmem]").
    - iSplitL "Hpriv Hregs Hmem".
      + iApply ImplPre. iFrame "Hinv Hpriv Hmem".
        rewrite gprs_with_registers_equiv. cbn.
        repeat (iDestruct "Hregs" as "($ & Hregs)").
      + iSplit. { done. }
        iFrame.
    (* `& _` absorbs the re-threaded exit assertion (Adequacy.v,
         sound_cexec_triple_addr_myWP2).  These callers want only pc-in-exit,
         and CFG_VC_triple still passes a trivial post, so there is nothing to
         use here — but the conjunct has to be introduced. *)
    - iIntros (an) "(%Hexit & Hpc & Hnpc & Hinstrs & _)".
      destruct Hexit as (v & -> & Hexit).
      (* exit_hit on a pair tests both sides: keep the left test *)
      cbn in Hexit. apply andb_prop in Hexit as [Hexit _].
      iExists v. iFrame "Hpc". iPureIntro. unfold atPc. rewrite Hexit. exact I.
  Qed.

  Lemma cfg_instrs_safe_with_mem `{sailGS2 Σ} {instrs} exit_addr γ1 γ2
    {R} {ι : Valuation R}
    (data_specs : list mem_cell) (μ1 μ2 : Memory)
    (contract : @CFGVerifierContract R)
    (* THE CONTRACT, VALID -- sealed (PLAN-valid-blk-annot.md Phase 4): no
       annotated list, no raw VC, no block premise at this level. *)
    (valid_contract : ValidCFGVerifierContract contract)
    (contractInstrs : cfg_instrs contract = instrs)
    (init_addr : N)
    (contractPlacement : inst (T := fun Σ => Term Σ ty_xlenbits) (cfg_placement contract) ι
                      = ty.SyncVal (@bv.of_N xlenbits init_addr))
    (Hleninstrs : (init_addr + 4 * N.of_nat (length instrs) < lenAddr)%N)
    (HexitFaith : etable_rel (w := wlctx R)
                     (ty.SyncVal (bv.of_N exit_addr)) (cfg_exit contract) ι)
    (ImplPre : interp_gprs_with_registers γ1 γ2 ∗
               interp_mem_with_public_memory μ1 μ2 data_specs ∗
               cur_privilege ↦ᵣ ty.SyncVal Machine ∗
               interp_inv_constant_time -∗
               asn.interpret (extend_to_minimal_pre (cfg_precondition contract))
                 ι.["a"∷ty_xlenbits ↦ SyncVal (bv.of_N init_addr)]) :
    RiscvPmpProgram.read_register γ1 cur_privilege = Machine ->
    RiscvPmpProgram.read_register γ2 cur_privilege = Machine ->
    RiscvPmpProgram.read_register γ1 pc = (bv.of_N init_addr) ->
    RiscvPmpProgram.read_register γ2 pc = (bv.of_N init_addr) ->
    ⊢ own_regstore2 γ1 γ2 ∗
      ptsto_instrs
        (instrs_of_list (bv.of_N init_addr) instrs) ∗
      interp_mem_with_public_memory μ1 μ2 data_specs ∗
      interp_inv_constant_time
    -∗ exitCond_WP2_loop (atPc exit_addr).
  Proof.
    iIntros (γ1curpriv γ2curpriv γ1pc γ2pc) "H".
    iApply cfg_instrs_verified_with_mem; eauto.
  Qed.

    (* The Iris layer (IrisInstanceBinary.v) takes its public registers as a
       sigma list; the kernel's are plain general-purpose registers. *)
    Definition pub_regs_sig (rs : list (Reg ty_xlenbits)) : list (sigT 𝑹𝑬𝑮) :=
      List.map (existT ty_xlenbits) rs.

    Lemma something_registers `{sailGS2 Σ} {γ1 γ2} {public_registers : list (Reg ty_xlenbits)}
      (HpubReg : declare_public_registers γ1 γ2 public_registers)
      : interp_gprs_with_registers γ1 γ2 ⊣⊢
        interp_gprs_with_public_registers γ1 γ2 (pub_regs_sig public_registers).
    Proof.
      unfold interp_gprs_with_public_registers, interp_gprs_with_registers, interp_ptsreg_with_public_registers, interp_ptsreg_with_registers.
      iSplit;
        iApply big_sepS_mono;
        intros x Hx;
        destruct (reg_convert x); auto.
    Qed.

  (* ------------------------------------------------------------------ *)
  (* Public memory equivalence: analogous to something_registers         *)
  (* ------------------------------------------------------------------ *)

  (* When declare_public_memory holds, the all-NonSyncVal representation
     interp_mem_with_memory is equivalent to interp_mem_with_public_memory.
     Proof: walk the spec list; for public entries use ptstomem_sync_is_nonsync
     (worlds agree by HpubMem so NonSyncVal w w = SyncVal w). *)
  Lemma something_memory `{sailGS2 Σ} μ1 μ2 (specs : list mem_cell)
      (HpubMem : declare_public_memory μ1 μ2 (gen_public_addrs specs)) :
    interp_mem_with_memory μ1 μ2 specs ⊣⊢
    interp_mem_with_public_memory μ1 μ2 specs.
  Proof.
    unfold interp_mem_with_memory, interp_mem_with_public_memory.
    iApply big_sepL_proper.
    intros k [n sp] Hspec.
    unfold cell_pub. cbn [snd].
    destruct sp as [| |v]; [done| |done].
    rewrite <- ptstomem_sync_is_nonsync.
    (* Need: get_word μ1 a = get_word μ2 a, i.e., a ∈ gen_public_addrs specs *)
    assert (Heq : get_word μ1 (cell_addr (n, Public)) = get_word μ2 (cell_addr (n, Public))).
    { unfold declare_public_memory in HpubMem.
      rewrite Forall_forall in HpubMem.
      apply HpubMem.
      unfold gen_public_addrs.
      apply elem_of_list_omap.
      exists (n, Public). split; [|done].
      now apply elem_of_list_lookup_2 with k. }
    rewrite Heq. done.
  Qed.

  (* ------------------------------------------------------------------ *)
  (* gen_implpre: once-and-for-all ImplPre for the generated registers   *)
  (* (placed here: needs declare_public_registers + regPstsTo_sync)     *)
  (* ------------------------------------------------------------------ *)

  (* A register entry's 5-bit index: the bridges' NoDup is over these. *)
  Definition reg_spec_idx (s : reg_spec) : RegIdx := gpr_idx s.1.

  Lemma gen_reg_asn_of_ptsreg `{sailGS2 Σ}
      (r : gpr) (sp : val_spec (Val ty_xlenbits))
      (γ1 γ2 : RegStore)
      {Σ0} (ι : Valuation (Σ0 ▻ "a"∷ty_xlenbits))
      (Heq : sp = Public → read_register γ1 (gpr_reg r) = read_register γ2 (gpr_reg r))
      (HInit : ∀ v, sp = Known v →
                    read_register γ1 (gpr_reg r) = v ∧ read_register γ2 (gpr_reg r) = v) :
    interp_ptsreg_with_registers (gpr_idx r) γ1 γ2 ⊢
    asn.interpret (gen_reg_asn (r, sp)) ι.
  Proof.
    unfold interp_ptsreg_with_registers, gen_reg_asn.
    pose proof (reg_convert_gpr_idx r) as Hrc.
    destruct sp as [| |v].
    - rewrite Hrc. iIntros "Hr".
      iExists (NonSyncVal (read_register γ1 (gpr_reg r)) (read_register γ2 (gpr_reg r))).
      unfold asn_regidx_pts. rewrite Hrc. cbn. iExact "Hr".
    - specialize (Heq eq_refl) as Hval. rewrite Hrc. rewrite <- Hval.
      unfold reg_pointsTo21.
      rewrite regPstsTo_sync_is_nonsync.
      iIntros "Hr".
      iExists (SyncVal (read_register γ1 (gpr_reg r))).
      unfold asn_regidx_pts. rewrite Hrc. cbn. iFrame. done.
    - specialize (HInit v eq_refl) as [Hv1 Hv2].
      rewrite Hrc. rewrite Hv1. rewrite Hv2.
      unfold reg_pointsTo21.
      rewrite regPstsTo_sync_is_nonsync.
      iIntros "Hr".
      unfold asn_regidx_pts. rewrite Hrc. cbn. iExact "Hr".
  Qed.

  Lemma declare_pub_head r rest γ1 γ2 :
    declare_public_registers γ1 γ2 (gen_public_regs ((r, Public) :: rest)) →
    read_register γ1 (gpr_reg r) = read_register γ2 (gpr_reg r).
  Proof.
    unfold declare_public_registers, gen_public_regs.
    cbn [base.omap list_omap]. rewrite Forall_cons. tauto.
  Qed.

  Lemma declare_pub_tail r sp rest γ1 γ2 :
    declare_public_registers γ1 γ2 (gen_public_regs ((r, sp) :: rest)) →
    declare_public_registers γ1 γ2 (gen_public_regs rest).
  Proof.
    unfold declare_public_registers, gen_public_regs.
    cbn [base.omap list_omap].
    destruct sp; cbn; [tauto | rewrite Forall_cons; tauto | tauto].
  Qed.

  Lemma declare_init_tail_regs r sp rest γ :
    declare_init_registers γ (gen_init_regs ((r, sp) :: rest)) →
    declare_init_registers γ (gen_init_regs rest).
  Proof.
    unfold declare_init_registers, gen_init_regs.
    cbn [base.omap list_omap].
    destruct sp; cbn; [tauto | tauto | rewrite Forall_cons; tauto].
  Qed.

  Lemma gen_implpre_inner `{sailGS2 Σ}
      (specs : list reg_spec) (γ1 γ2 : RegStore)
      {Σ0} (ι : Valuation (Σ0 ▻ "a"∷ty_xlenbits))
      (HpubReg : declare_public_registers γ1 γ2 (gen_public_regs specs))
      (HND : NoDup (map reg_spec_idx specs))
      (HInitRegs1 : declare_init_registers γ1 (gen_init_regs specs))
      (HInitRegs2 : declare_init_registers γ2 (gen_init_regs specs))
      (S : gset RegIdx)
      (HS : ∀ s, s ∈ specs → reg_spec_idx s ∈ S) :
    ([∗ set] r ∈ S, interp_ptsreg_with_registers r γ1 γ2) ⊢
    asn.interpret (gen_pre specs) ι.
  Proof.
    iInduction specs as [|[r sp] rest] "IH"
        forall (HpubReg HND HInitRegs1 HInitRegs2 S HS).
    - simpl. iIntros "_". done.
    - simpl gen_pre. simpl asn.interpret.
      rewrite NoDup_cons in HND. destruct HND as [Hnotin HND].
      iIntros "H".
      iDestruct (big_sepS_delete _ _ (gpr_idx r) with "H") as "[Hr Hrest]".
      { apply (HS (r, sp)). apply elem_of_cons. left. done. }
      iSplitL "Hr".
      + iApply gen_reg_asn_of_ptsreg; [| |iExact "Hr"].
        * intros ->. by eapply declare_pub_head.
        * intros v ->.
          unfold declare_init_registers, gen_init_regs in HInitRegs1, HInitRegs2.
          cbn [base.omap list_omap] in HInitRegs1, HInitRegs2.
          apply Forall_inv in HInitRegs1. apply Forall_inv in HInitRegs2.
          split; assumption.
      + iApply ("IH" $!
                  (declare_pub_tail r sp rest HpubReg)
                  HND
                  (declare_init_tail_regs r sp rest HInitRegs1)
                  (declare_init_tail_regs r sp rest HInitRegs2)
                  (S ∖ {[gpr_idx r]}) with "[] [Hrest]").
        * iPureIntro.
          intros s Hs.
          rewrite elem_of_difference.
          split.
          -- apply HS. rewrite elem_of_cons. by right.
          -- rewrite elem_of_list_In in Hs.
             apply (in_map reg_spec_idx) in Hs.
             rewrite <- elem_of_list_In in Hs.
             intro Hcontr. rewrite elem_of_singleton in Hcontr.
             rewrite Hcontr in Hs. by apply Hnotin in Hs.
        * cbn. iFrame.
  Qed.

  Lemma gen_implpre `{sailGS2 Σ}
      (specs : list reg_spec) (γ1 γ2 : RegStore)
      {Σ0} (ι : Valuation (Σ0 ▻ "a"∷ty_xlenbits))
      (HpubReg : declare_public_registers γ1 γ2 (gen_public_regs specs))
      (HND : NoDup (map reg_spec_idx specs))
      (HInitRegs1 : declare_init_registers γ1 (gen_init_regs specs))
      (HInitRegs2 : declare_init_registers γ2 (gen_init_regs specs)) :
    interp_gprs_with_public_registers γ1 γ2 (pub_regs_sig (gen_public_regs specs)) ⊢
    asn.interpret (gen_pre specs) ι.
  Proof.
    rewrite <- (something_registers HpubReg).
    unfold interp_gprs_with_registers.
    apply gen_implpre_inner;
      [exact HpubReg | exact HND | exact HInitRegs1 | exact HInitRegs2 |].
    intros s _. unfold reg_file.
    apply elem_of_list_to_set, bv.finite.elem_of_enum.
  Qed.

    (* Note: these lemmas conclude the raw ∃ rather than noninterferent_strong
       because ImplPre closes over γ1/γ2 via the valuation ι, which would
       require abstracting mk_ι : RegStore → RegStore → Valuation R to make
       the conclusion universally quantified. *)
  (* ------------------------------------------------------------------ *)
  (* cfg_instrs_endToEnd_gen -- THE end-to-end theorem                    *)
  (* (PLAN-general-endtoend.md A2).  Data memory at any addresses         *)
  (* data_layout_ok allows; cfg_instrs_endToEnd (no data) is its         *)
  (* corollary.                                                           *)
    Lemma cfg_instrs_endToEnd_gen
        {γ1 γ2 γ1' : RegStore} {μ1 μ2 μ1' : Memory}
        {instrs} exit_addr n ws_instrs {R} {ι : Valuation R}
        public_registers
        (HpubReg : declare_public_registers γ1 γ2 public_registers)
        data_specs
        (HpubMem : declare_public_memory μ1 μ2 (gen_public_addrs data_specs))
        (contract : @CFGVerifierContract R)
        (* THE CONTRACT, VALID -- sealed (PLAN-valid-blk-annot.md Phase 4): no
           annotated list, no raw VC, no block premise at this level. *)
        (valid_contract : ValidCFGVerifierContract contract)
        (contractInstrs : cfg_instrs contract = instrs)
        (init_addr : N)
        (contractPlacement : inst (T := fun Σ => Term Σ ty_xlenbits) (cfg_placement contract) ι
                          = ty.SyncVal (@bv.of_N xlenbits init_addr))
        (HexitFaith : etable_rel (w := wlctx R)
                         (ty.SyncVal (bv.of_N exit_addr)) (cfg_exit contract) ι)
        (* the data cells ANYWHERE: in range, clear of the code, pairwise
           disjoint (Adequacy.data_layout_ok) *)
        (HLayout : data_layout_ok init_addr (length instrs) data_specs)
        (ImplPre : forall `{sailGS2 Σ},
            interp_gprs_with_public_registers γ1 γ2 (pub_regs_sig public_registers) ∗
            interp_mem_with_public_memory μ1 μ2 data_specs ∗
            cur_privilege ↦ᵣ ty.SyncVal Machine ∗
            interp_inv_constant_time -∗
            asn.interpret (extend_to_minimal_pre (cfg_precondition contract))
              ι.["a"∷ty_xlenbits ↦ SyncVal (bv.of_N init_addr)]) :
        (init_addr + 4 * N.of_nat (length instrs) < lenAddr)%N →
        mem_has_instrs μ1 (bv.of_N init_addr) ws_instrs instrs →
        mem_has_instrs μ2 (bv.of_N init_addr) ws_instrs instrs →
        RiscvPmpProgram.read_register γ1 cur_privilege = Machine →
        RiscvPmpProgram.read_register γ2 cur_privilege = Machine →
        RiscvPmpProgram.read_register γ1 pc = bv.of_N init_addr →
        RiscvPmpProgram.read_register γ2 pc = bv.of_N init_addr →
        ⟨ γ1, μ1 ⟩ -(atPc exit_addr, n)->* ⟨ γ1', μ1' ⟩ →
        leakage_trace μ1 = leakage_trace μ2 →
        ∃ γ2' μ2',
          ⟨ γ2, μ2 ⟩ -(atPc exit_addr, n)->* ⟨ γ2', μ2' ⟩ ∧
          leakage_trace μ1' = leakage_trace μ2'.
    Proof.
      intros Hlen μinit1 μinit2 γ1curpriv γ2curpriv γ1pc γ2pc
        steps1 Htrace.
      assert (Hleninstrs : (init_addr + 4 * N.of_nat (length instrs) < lenAddr)%N)
        by exact Hlen.
      apply (adequacy_gen_RiscVNStepsExitCond_strong
        (μ21 := μ2) (γ21 := γ2)
        (fun _ μ2' => leakage_trace μ1' = leakage_trace μ2')
        steps1).
      iIntros (Σ' H').
      iIntros "(Hmem & H')".
      iPoseProof (mem_res2_split_leak with "Hmem") as "(Hmem & Hleak)".
      iPoseProof (constant_time_from_mem_res2_only_leak with "Hleak")
        as "Hinv"; auto.
      iMod "Hinv" as "#Hinv".
      (* Extract instruction + data memory from raw byte ownership *)
      iMod (@instrsAndDataMemory_at _ _ μ1 μ2 init_addr ws_instrs data_specs instrs
              Hlen μinit1 μinit2 HLayout with "Hmem") as "[H Hmemdata]".
      (* Convert all-NonSyncVal to public form *)
      rewrite (something_memory data_specs HpubMem).
      iSplitR "".
      - iApply (cfg_instrs_safe_with_mem γ1 γ2 data_specs μ1 μ2 valid_contract).
        all: eauto.
        iIntros "(Hregs & Hmem & Hpriv & #Hinv')".
        iApply ImplPre.
        rewrite <- (something_registers HpubReg).
        iFrame "Hmem ∗ #".
        by iFrame "∗ #".
      - iModIntro.
        iIntros (γ22 μ22) "Rmem".
        iInv "Hinv" as "Hleak".
        iPoseProof (mem_inv2_split_leak with "Rmem") as "(Rmem & [Htr1 Htr2])".
        unfold mem_inv_only_leak.
        iMod "Hleak".
        iDestruct "Hleak" as "[%t [Hfrag1 Hfrag2]]".
        iDestruct (trace.trace_full_frag_eq with "Htr1 Hfrag1") as "->".
        iDestruct (trace.trace_full_frag_eq with "Htr2 Hfrag2") as "->".
        iModIntro. iFrame.
        iApply fupd_mask_intro; first set_solver.
        now iIntros "_".
    Qed.

    Lemma cfg_instrs_endToEnd {γ1 γ2 γ1' : RegStore} {μ1 μ2 μ1' : Memory}
      {instrs} exit_addr n ws {R} {ι : Valuation R}
      public_registers
      (HpubReg : declare_public_registers γ1 γ2 public_registers)
      (contract : @CFGVerifierContract R)
      (* THE CONTRACT, VALID -- sealed (PLAN-valid-blk-annot.md Phase 4): no
         annotated list, no raw VC, no block premise at this level. *)
      (valid_contract : ValidCFGVerifierContract contract)
      (contractInstrs : cfg_instrs contract = instrs)
      (init_addr : N)
      (contractPlacement : inst (T := fun Σ => Term Σ ty_xlenbits) (cfg_placement contract) ι
                        = ty.SyncVal (@bv.of_N xlenbits init_addr))
      (HexitFaith : etable_rel (w := wlctx R)
                       (ty.SyncVal (bv.of_N exit_addr)) (cfg_exit contract) ι)
      (ImplPre : forall `{sailGS2 Σ},
          interp_gprs_with_public_registers γ1 γ2 (pub_regs_sig public_registers) ∗
          cur_privilege ↦ᵣ ty.SyncVal Machine ∗
          interp_inv_constant_time -∗
          asn.interpret (extend_to_minimal_pre (cfg_precondition contract))
            ι.["a"∷ty_xlenbits ↦ SyncVal (bv.of_N init_addr)]) :
      (init_addr + 4 * N.of_nat (length instrs) < lenAddr)%N ->
      mem_has_instrs μ1 (bv.of_N init_addr) ws instrs ->
      mem_has_instrs μ2 (bv.of_N init_addr) ws instrs ->
      RiscvPmpProgram.read_register γ1 cur_privilege = Machine ->
      RiscvPmpProgram.read_register γ2 cur_privilege = Machine ->
      RiscvPmpProgram.read_register γ1 pc = bv.of_N init_addr ->
      RiscvPmpProgram.read_register γ2 pc = bv.of_N init_addr ->
      ⟨ γ1, μ1 ⟩ -(atPc exit_addr, n)->* ⟨ γ1', μ1' ⟩ ->
      leakage_trace μ1 = leakage_trace μ2 ->
      ∃ γ2' μ2',
        ⟨ γ2, μ2 ⟩ -(atPc exit_addr, n)->* ⟨ γ2', μ2' ⟩ ∧
        leakage_trace μ1' = leakage_trace μ2'.
    Proof.
      intros Hleninstrs.
      refine (@cfg_instrs_endToEnd_gen γ1 γ2 γ1' μ1 μ2 μ1' instrs exit_addr n ws R ι
                public_registers HpubReg [] _ contract valid_contract
                contractInstrs init_addr contractPlacement HexitFaith _ _ Hleninstrs).
      - constructor.
      - split; constructor.
      - intros Σ' H'. iIntros "(Hregs & _ & Hpriv & Hinv)". iApply ImplPre. iFrame.
    Qed.

  (* ---------------------------------------------------------------------- *)
  (* ni_cells: noninterferent_strong's universally quantified part, with the *)
  (* layout's cells given as a plain list.  The bridge (GenProg.v) concludes *)
  (* this; ni_of_cells turns it into the kernel statement for a mem_layout   *)
  (* whose cells are a permutation of the list (PLAN-spec-layer D12/§2a.5:   *)
  (* the per-Result "shallow data = the generator's specs" proof lands in    *)
  (* its two ≡ₚ premises), and whose blocks lie clear of the code (D19).     *)
  (* ---------------------------------------------------------------------- *)
  Definition ni_cells (init_addr : N) (instrs : list AST) (exit_addr : N)
      (reg_specs : list reg_spec) (cs : list mem_cell) : Prop :=
    ∀ (γ1 γ2 : RegStore) (μ1 μ2 : Memory) ws,
      mem_has_instrs μ1 (bv.of_N init_addr) ws instrs →
      mem_has_instrs μ2 (bv.of_N init_addr) ws instrs →
      declare_public_registers γ1 γ2 (gen_public_regs reg_specs) →
      declare_public_memory μ1 μ2 (gen_public_addrs cs) →
      declare_init_registers γ1 (gen_init_regs reg_specs) →
      declare_init_registers γ2 (gen_init_regs reg_specs) →
      declare_init_memory μ1 (gen_init_mem cs) →
      declare_init_memory μ2 (gen_init_mem cs) →
      RiscvPmpProgram.read_register γ1 cur_privilege = Machine →
      RiscvPmpProgram.read_register γ2 cur_privilege = Machine →
      RiscvPmpProgram.read_register γ1 pc = bv.of_N init_addr →
      RiscvPmpProgram.read_register γ2 pc = bv.of_N init_addr →
      leakage_trace μ1 = leakage_trace μ2 →
      ∀ n (γ1' : RegStore) (μ1' : Memory),
        ⟨ γ1, μ1 ⟩ -(atPc exit_addr, n)->* ⟨ γ1', μ1' ⟩ →
        ∃ γ2' μ2',
          ⟨ γ2, μ2 ⟩ -(atPc exit_addr, n)->* ⟨ γ2', μ2' ⟩ ∧
          leakage_trace μ1' = leakage_trace μ2'.

  Lemma omap_perm {A B} (f : A → option B) (l1 l2 : list A) :
    l1 ≡ₚ l2 → base.omap f l1 ≡ₚ base.omap f l2.
  Proof.
    induction 1 as [|x l1 l2 _ IH|x y l|l1 l2 l3 _ IH1 _ IH2]; cbn [base.omap list_omap].
    - done.
    - destruct (f x); [constructor|]; exact IH.
    - destruct (f x), (f y); try constructor; done.
    - by rewrite IH1 IH2.
  Qed.

  Lemma Forall_perm {A} (P : A → Prop) (l1 l2 : list A) :
    l1 ≡ₚ l2 → Forall P l1 → Forall P l2.
  Proof. intros Hp. rewrite !Forall_forall. intros H x Hx. apply H. by rewrite Hp. Qed.

  Lemma ni_of_cells (init_addr : N) (instrs : list AST) (exit_addr : N)
      (regs regs' : list reg_spec) (m : mem_layout) (cs : list mem_cell) :
    clear_of_code init_addr instrs m →
    in_range init_addr instrs m →
    regs ≡ₚ regs' →
    cells m ≡ₚ cs →
    ni_cells init_addr instrs exit_addr regs' cs →
    noninterferent_strong init_addr instrs exit_addr regs m.
  Proof.
    intros Hclear Hrange Hr Hc Hni. split; [exact Hclear|]. split; [exact Hrange|].
    intros γ1 γ2 μ1 μ2 ws Hm1 Hm2 Hregs Hmem.
    destruct (regs_sat_declare Hregs) as (Hpr & Hir1 & Hir2).
    destruct (mem_sat_declare Hmem) as (Hpm & Him1 & Him2).
    unfold gen_public_regs, gen_public_addrs, gen_init_regs, gen_init_mem,
      declare_public_registers, declare_public_memory,
      declare_init_registers, declare_init_memory in *.
    apply (Hni γ1 γ2 μ1 μ2 ws Hm1 Hm2).
    - eapply Forall_perm; [apply omap_perm; exact Hr | exact Hpr].
    - eapply Forall_perm; [apply omap_perm; exact Hc | exact Hpm].
    - eapply Forall_perm; [apply omap_perm; exact Hr | exact Hir1].
    - eapply Forall_perm; [apply omap_perm; exact Hr | exact Hir2].
    - eapply Forall_perm; [apply omap_perm; exact Hc | exact Him1].
    - eapply Forall_perm; [apply omap_perm; exact Hc | exact Him2].
  Qed.

  (* Equal lists are permutations: the per-Result cell correspondence is an
     equality up to N arithmetic (`ia + 116 + 4` vs `ia + 120`). *)
  Lemma perm_of_eq {A} (l1 l2 : list A) : l1 = l2 → l1 ≡ₚ l2.
  Proof. intros ->. reflexivity. Qed.

  (* Closes `[(a1, s1); …] = [(b1, t1); …]` cell by cell: each address by lia,
     each spec by reflexivity.  (A blanket f_equal would split
     `ia + 116 + 4 = ia + 120` into the false `ia + 116 = ia`.) *)
  Ltac solve_cells_eq :=
    repeat match goal with
      | |- @nil _ = @nil _ => reflexivity
      | |- cons (?a, ?s) _ = cons (?b, ?t) _ =>
          apply (f_equal2 cons); [apply (f_equal2 pair); [lia | reflexivity] |]
      | |- app (List.map _ (seq 0 ?n)) _ = app (List.map _ (seq 0 ?n)) _ =>
          apply (f_equal2 (@app _));
          [ apply List.map_ext; intros ?; apply (f_equal2 pair); [lia | reflexivity] | ]
      | |- List.map _ (seq 0 ?n) = List.map _ (seq 0 ?n) =>
          apply List.map_ext; intros ?; apply (f_equal2 pair); [lia | reflexivity]
      end.

  (* A block of n equal words, as cells: what concretize_data's arrays are. *)
  Lemma words_at_repeat (a : N) (s : val_spec (Val ty_word)) (n : nat) :
    words_at a (repeat s n) = List.map (fun i => ((a + 4 * N.of_nat i)%N, s)) (seq 0 n).
  Proof.
    revert a. induction n as [|n IH]; intros a; [reflexivity|].
    cbn [repeat words_at seq List.map]. rewrite IH.
    f_equal; [f_equal; lia|].
    rewrite <- seq_shift, List.map_map. apply List.map_ext. intros i. f_equal. lia.
  Qed.


(* ========================================================================== *)
(* gen_implpre_data: the ImplPre for GenSegment.gen_data_at, ONCE (2026-10-02) *)
(* ========================================================================== *)
(* The trusted statement quotes `concretize_data ι off ds` (the cells,
   ascending from `off`); this turns those cells into the contract's
   `gen_data_at a ds` at ι whenever `a` denotes `off` and `data_ok` holds:
   a pinned cell from the init-memory facts, an existential cell from its own
   value, an array as an arrv holding the two runs' lists (data_vals, chosen
   by the bridge after the runs -- PLAN-arrv D9/D12): up by data_cells_arrv,
   down by its flip, bytes by to_bytes and a take; an anchor from data_ok.  Developed
   interactively against this file's own context (pet holds it). *)
Section DataImplPre.
  Add Ring bvring_xlen_data : (bv.ring_theory xlenbits).

  Lemma data_ofN_4i (i : nat) :
    bv.of_N (n := xlenbits) (4 * N.of_nat i) = bv.mul (bv.of_Z 4) (bv.of_nat i).
  Proof.
    induction i as [|i IH].
    - change (bv.of_N (n := xlenbits) (4 * N.of_nat 0)) with (@bv.zero xlenbits).
      change (bv.of_nat (n := xlenbits) 0) with (@bv.zero xlenbits). ring.
    - rewrite bv.of_nat_S. replace (4 * N.of_nat (S i))%N with (4 * N.of_nat i + 4)%N by lia.
      rewrite -bv.of_N_add IH. change (bv.of_N (n := xlenbits) 4) with (bv.of_Z (n := xlenbits) 4). ring.
  Qed.

  Lemma data_ofN_lin (off : N) (i : nat) :
    bv.of_N (n := xlenbits) (off + 4 * N.of_nat i)
    = bv.add (bv.of_N off) (bv.mul (bv.of_Z 4) (bv.of_nat i)).
  Proof. rewrite -bv.of_N_add data_ofN_4i. reflexivity. Qed.

  Lemma data_unsigned_of_N_small (e : N) : (e < 4294967296)%N ->
    bv.unsigned (@bv.of_N xlenbits e) = Z.of_N e.
  Proof. change xlenbits with 32%nat in *. intros He. unfold bv.unsigned. f_equal. apply bv.bin_of_N_small. exact He. Qed.

  Lemma inst_t_add4 {Σc} (ι : Valuation Σc) (a : Term Σc ty_xlenbits) (off : N) :
    inst (T := fun Σ => Term Σ ty_xlenbits) a ι = SyncVal (@bv.of_N xlenbits off) ->
    inst (T := fun Σ => Term Σ ty_xlenbits) (t_add a 4) ι = SyncVal (@bv.of_N xlenbits (off + 4)).
  Proof. intros Ha. cbn. rewrite Ha. cbn. f_equal; rewrite -bv.of_N_add; reflexivity. Qed.

  Lemma data_count_spec {Σc} (ι : Valuation Σc) (c : Term Σc ty_xlenbits) :
    bv.of_nat (n := xlenbits) (data_count ι c) = rv_val (inst (T := fun Σ => Term Σ ty_xlenbits) c ι).
  Proof. unfold data_count. apply RiscvPmpIrisInstanceWithContracts.arr_of_nat_bin. Qed.

  Lemma inst_t_add4n {Σc} (ι : Valuation Σc) (a c : Term Σc ty_xlenbits) (off : N) :
    inst (T := fun Σ => Term Σ ty_xlenbits) a ι = SyncVal (@bv.of_N xlenbits off) ->
    inst (T := fun Σ => Term Σ ty_xlenbits) c ι = SyncVal (rv_val (inst (T := fun Σ => Term Σ ty_xlenbits) c ι)) ->
    inst (T := fun Σ => Term Σ ty_xlenbits) (t_add4n a c) ι
    = SyncVal (@bv.of_N xlenbits (off + 4 * N.of_nat (data_count ι c))).
  Proof.
    intros Ha Hc. cbn. rewrite Ha Hc. cbn. f_equal; rewrite data_ofN_lin data_count_spec;
    change (bv.of_N (n := xlenbits) 4) with (bv.of_Z (n := xlenbits) 4); reflexivity.
  Qed.

  (* data_count of ⌈c/4⌉: (c + 3) / 4, for a c far from overflow *)
  Lemma data_count_ceil4_eq {Σc} (ι : Valuation Σc) (c : Term Σc ty_xlenbits) :
    inst (T := fun Σ => Term Σ ty_xlenbits) c ι = SyncVal (rv_val (inst (T := fun Σ => Term Σ ty_xlenbits) c ι)) ->
    (N.of_nat (data_count ι c) + 3 < 4294967296)%N ->
    data_count ι (t_ceil4 c) = ((data_count ι c + 3) / 4)%nat.
  Proof.
    intros Hc Hb. unfold data_count in *.
    set (v := rv_val (inst (T := fun Σ => Term Σ ty_xlenbits) c ι)) in *.
    unfold t_ceil4, t_add. cbn [inst inst_term]. rewrite Hc.
    cbn [ty.liftBinOp rv_val ty.projLeft bop.eval].
    match goal with |- context [bv.bin (rv_val ?X)] =>
      change (rv_val X) with (bv.shiftr (bv.add v (@bv.of_Z xlenbits 3)) (@bv.of_N 5 2)) end.
    assert (E : bv.unsigned (bv.shiftr (bv.add v (@bv.of_Z xlenbits 3)) (@bv.of_N 5 2))
                = ((bv.unsigned v + 3) / 4)%Z).
    { pose proof (bv.unsigned_bounds v) as Bv.
      assert (Hv : (bv.unsigned v + 3 < 4294967296)%Z) by (unfold bv.unsigned; lia).
      unfold bv.shiftr. rewrite bv.unsigned_of_Z bv.unsigned_add.
      change (bv.unsigned (@bv.of_Z xlenbits 3)) with 3%Z. change (bv.unsigned (@bv.of_N 5 2)) with 2%Z.
      change xlenbits with 32%nat in *. unfold bv.truncz. cbn [Z.of_nat Z.pow].
      rewrite (Z.mod_small (bv.unsigned v + 3)); [|lia].
      rewrite Z.shiftr_div_pow2; [|lia]. change (2 ^ 2)%Z with 4%Z.
      rewrite Z.mod_small; [reflexivity|]. split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; lia. }
    unfold bv.unsigned in E.
    set (x := bv.bin v) in *. set (y := bv.bin (bv.shiftr (v + bv.of_Z 3) (bv.of_N 2))) in *.
    clearbody x y.
    pose proof (Z.div_mod (Z.of_N x + 3) 4 ltac:(lia)).
    pose proof (Z.mod_pos_bound (Z.of_N x + 3) 4 ltac:(lia)).
    pose proof (Nat.div_mod (N.to_nat x + 3) 4 ltac:(lia)).
    pose proof (Nat.mod_upper_bound (N.to_nat x + 3) 4 ltac:(lia)).
    lia.
  Qed.

  Lemma data_count_ceil4 {Σc} (ι : Valuation Σc) (c : Term Σc ty_xlenbits) :
    inst (T := fun Σ => Term Σ ty_xlenbits) c ι = SyncVal (rv_val (inst (T := fun Σ => Term Σ ty_xlenbits) c ι)) ->
    (N.of_nat (data_count ι c) + 3 < 4294967296)%N ->
    (data_count ι c <= 4 * data_count ι (t_ceil4 c))%nat.
  Proof.
    intros Hc Hb. rewrite (data_count_ceil4_eq ι c Hc Hb).
    pose proof (Nat.div_mod (data_count ι c + 3) 4 ltac:(lia)).
    pose proof (Nat.mod_upper_bound (data_count ι c + 3) 4 ltac:(lia)). lia.
  Qed.

  Lemma gen_init_mem_none_app (g : nat -> N) (pub : bool) (l : list nat) (rest : list mem_cell) :
    gen_init_mem (List.map (fun i => (g i, pub_spec pub)) l ++ rest) = gen_init_mem rest.
  Proof.
    unfold gen_init_mem. rewrite omap_app.
    induction l as [|i l IH]; [reflexivity|]. destruct pub; exact IH.
  Qed.

  (* ---- the arrays' VALUES (PLAN-arrv D9/D12) ------------------------- *)
  (* k statement words from off, as one run's list *)
  Definition data_words (μ : Memory) (off : N) (k : nat) : list (bv (4 * byte)) :=
    List.map (fun i => get_word μ (bv.of_N (off + 4 * N.of_nat i))) (seq 0 k).

  (* a public array's value is ONE list (its secLeak holds); a secret one's
     is the pair of the two runs' lists *)
  Definition data_rv {σ} (pub : bool) (L R : list (Val σ)) : RelVal (ty.list σ) :=
    if pub then SyncVal L else NonSyncVal L R.

  Definition data_dir {A} (dir : arr_dir) (L : list A) : list A :=
    match dir with ArrUp => L | ArrDown => rev L end.

  (* the value valuation the bridge chooses AFTER the runs: walks the data as
     concretize_data does, one value per array *)
  Fixpoint data_vals {S} (ι : Valuation S) (off : N) (μ1 μ2 : Memory)
      (ds : list (data_spec S)) : Valuation (data_vctx ds) :=
    match ds return Valuation (data_vctx ds) with
    | nil => [env]
    | cons (DCell _) ds => data_vals ι (off + 4) μ1 μ2 ds
    | cons (DArr pub dir c v) ds =>
        env.snoc (data_vals ι (off + 4 * N.of_nat (data_count ι c)) μ1 μ2 ds) (v∷clemv_ty 4)
          (data_rv (σ := clem_cell_ty 4) pub (data_dir dir (data_words μ1 off (data_count ι c)))
                       (data_dir dir (data_words μ2 off (data_count ι c))))
    | cons (DBytes pub c v) ds =>
        env.snoc (data_vals ι (off + 4 * N.of_nat (data_count ι (t_ceil4 c))) μ1 μ2 ds) (v∷clemv_ty 1)
          (data_rv (σ := clem_cell_ty 1) pub (firstn (data_count ι c) (flat_map bv.le_bytes (data_words μ1 off (data_count ι (t_ceil4 c)))))
                       (firstn (data_count ι c) (flat_map bv.le_bytes (data_words μ2 off (data_count ι (t_ceil4 c))))))
    | cons (DAt _) ds => data_vals ι off μ1 μ2 ds
    | cons (DPtr x) ds =>
        data_vals ι (bv.bin (rv_val (inst (T := fun Σ => Term Σ ty_xlenbits) x ι))) μ1 μ2 ds
    end.

  (* k statement words ARE an up-arrv holding the two runs' lists *)
  Lemma data_cells_arrv `{sailGS2 Σ} (pub : bool) (off : N) (k : nat) (μ1 μ2 : Memory) :
    (off + 4 * N.of_nat k <= maxAddr)%N ->
    interp_mem_with_public_memory μ1 μ2 (List.map (fun i => ((off + 4 * N.of_nat i)%N, pub_spec pub)) (seq 0 k))
    ⊢@{iPropI Σ} interp_arrv 4 4 (SyncVal (bv.of_N off)) (SyncVal (bv.of_nat k))
                   (SyncVal (bv.add (bv.of_N off) (bv.mul (bv.of_Z 4) (bv.of_nat k))))
                   (data_rv (σ := clem_cell_ty 4) pub (data_words μ1 off k) (data_words μ2 off k)).
  Proof.
    intros Hk. iIntros "H". rewrite interp_arrv_SV; unfold interp_arrv_body.
    assert (HL : forall μ, length (data_words μ off k) = k)
      by (intros; unfold data_words; rewrite length_map length_seq; reflexivity).
    destruct pub; cbn [data_rv]; cbv [ty.projLeft ty.projRight ty.projLeftRV ty.projRightRV].
    all: iSplit; [done|]; iSplit; [iPureIntro; rewrite !HL; reflexivity|];
      iSplit; [iPureIntro; rewrite HL; reflexivity|].
    all: unfold interp_mem_with_public_memory, data_words.
    all: change (List.map ?f (seq 0 k)) with (f <$> seq 0 k).
    all: assert (Hz : forall {A B C} (f : A -> B) (g : A -> C) (l : list A),
                   zip (f <$> l) (g <$> l) = (fun x => (f x, g x)) <$> l)
           by (intros A B C f g l; induction l as [|x l IH]; [reflexivity|cbn; f_equal; exact IH]).
    all: rewrite big_sepL_fmap Hz big_sepL_fmap.
    all: iApply (big_sepL_impl with "H"); iIntros "!>" (j i Hi) "Hc";
      apply lookup_seq in Hi as [-> Hlt]; cbn [fst snd].
    all: unfold cell_addr, cell_pub, pub_spec; cbn [fst snd]; rewrite Nat.add_0_l -data_ofN_lin.
    all: iSplit; [iPureIntro; rewrite data_unsigned_of_N_small;
                  [|unfold maxAddr, minAddr, lenAddr in Hk; lia]; unfold maxAddr, minAddr in *; lia|].
    - rewrite ptstomem_sync_is_nonsync. iExact "Hc".
    - iExact "Hc".
  Qed.

  (* ... and, flipped, a down-arrv from the top holding the reversed lists *)
  Lemma data_cells_arrv_down `{sailGS2 Σ} (pub : bool) (off : N) (k : nat) (μ1 μ2 : Memory) :
    (off + 4 * N.of_nat k <= maxAddr)%N ->
    interp_mem_with_public_memory μ1 μ2 (List.map (fun i => ((off + 4 * N.of_nat i)%N, pub_spec pub)) (seq 0 k))
    ⊢@{iPropI Σ} interp_arrv 4 (-4)
                   (SyncVal (bv.add (bv.add (bv.of_N off) (bv.mul (bv.of_Z 4) (bv.of_nat k))) (bv.of_Z (-4))))
                   (SyncVal (bv.of_nat k)) (SyncVal (bv.add (bv.of_N off) (bv.of_Z (-4))))
                   (data_rv (σ := clem_cell_ty 4) pub (rev (data_words μ1 off k)) (rev (data_words μ2 off k))).
  Proof.
    intros Hk. iIntros "H".
    iPoseProof (data_cells_arrv pub off k μ1 μ2 Hk with "H") as "H".
    iPoseProof (RiscvPmpIrisInstanceWithContracts.interp_arrv_flip with "H") as "H".
    iApply (RiscvPmpIrisInstanceWithContracts.interp_arrv_proj with "H"); destruct pub; reflexivity.
  Qed.

  (* m statement words ARE an arrv of their first k ≤ 4m bytes; the tail
     bytes are dropped *)
  Lemma data_cells_arrv_bytes `{sailGS2 Σ} (pub : bool) (off : N) (k m : nat) (μ1 μ2 : Memory) :
    (k <= 4 * m)%nat -> (off + 4 * N.of_nat m <= maxAddr)%N ->
    interp_mem_with_public_memory μ1 μ2 (List.map (fun i => ((off + 4 * N.of_nat i)%N, pub_spec pub)) (seq 0 m))
    ⊢@{iPropI Σ} interp_arrv 1 1 (SyncVal (bv.of_N off)) (SyncVal (bv.of_nat k))
                   (SyncVal (bv.add (bv.of_N off) (bv.of_nat k)))
                   (data_rv (σ := clem_cell_ty 1) pub
                      (firstn k (flat_map bv.le_bytes (data_words μ1 off m)))
                      (firstn k (flat_map bv.le_bytes (data_words μ2 off m)))).
  Proof.
    intros Hkm Hm. iIntros "H".
    iPoseProof (data_cells_arrv pub off m μ1 μ2 Hm with "H") as "H".
    iPoseProof (RiscvPmpIrisInstanceWithContracts.interp_arrv_to_bytes with "H") as "H".
    destruct (RiscvPmpIrisInstanceWithContracts.arrv_proj_regroup
                (data_rv (σ := clem_cell_ty 4) pub (data_words μ1 off m) (data_words μ2 off m))) as [EL ER].
    iEval (rewrite interp_arrv_SV) in "H". rewrite interp_arrv_SV; unfold interp_arrv_body. rewrite EL ER.
    iDestruct "H" as "(_ & %HLR & _ & H)".
    assert (Hlen : forall μ, length (flat_map bv.le_bytes (data_words μ off m)) = 4 * m).
    { intros μ. rewrite RiscvPmpIrisInstanceWithContracts.arrv_flat_length.
      unfold data_words. rewrite length_map length_seq. reflexivity. }
    destruct pub; cbn [data_rv] in *; cbv [ty.projLeft ty.projRight ty.projLeftRV ty.projRightRV] in *.
    all: assert (E1 : forall X : bv xlenbits, bv.mul bv.one X = X) by (intros; ring).
    all: iSplit; [iPureIntro; rewrite bv.of_Z_one E1; reflexivity|].
    all: iSplit; [iPureIntro; rewrite !length_take !Hlen; reflexivity|].
    all: iSplit; [iPureIntro; rewrite length_take Hlen; f_equal; lia|].
    all: assert (Hzt : forall {A B} (l : list A) (r : list B), zip (take k l) (take k r) = take k (zip l r))
           by (intros; symmetry; apply zip_with_take).
    all: rewrite Hzt.
    all: rewrite (big_sepL_take_drop _ _ k); iDestruct "H" as "[H _]"; iExact "H".
  Qed.

  Lemma gen_implpre_data `{sailGS2 Σ} {S Σc} (ζ : Sub S Σc) (ιc : Valuation Σc) (ι : Valuation S)
      (Hζ : inst ζ ιc = ι) (μ1 μ2 : Memory) (ds : list (data_spec S)) :
    forall (a : Term Σc ty_xlenbits) (off : N) (ν : Sub (data_vctx ds) Σc),
    inst (T := fun Σ => Term Σ ty_xlenbits) a ιc = SyncVal (@bv.of_N xlenbits off) ->
    inst ν ιc = data_vals ι off μ1 μ2 ds ->
    data_ok ι off ds ->
    declare_init_memory μ1 (gen_init_mem (concretize_data ι off ds)) ->
    declare_init_memory μ2 (gen_init_mem (concretize_data ι off ds)) ->
    interp_mem_with_public_memory μ1 μ2 (concretize_data ι off ds)
    ⊢@{iPropI Σ} asn.interpret (gen_data_at ζ a ds ν) ιc.
  Proof.
    assert (Hs : forall t : Term S ty_xlenbits,
               inst (T := fun Σ => Term Σ ty_xlenbits) (subst t ζ) ιc = inst t ι)
      by (intros t; rewrite inst_subst Hζ; reflexivity).
    (* `t_add x z` at ιc, for the down-array's shifted bounds *)
    assert (Hta : forall (x : Term Σc ty_xlenbits) (vx : bv xlenbits) (z : Z),
              inst (T := fun Σ => Term Σ ty_xlenbits) x ιc = SyncVal vx ->
              inst (T := fun Σ => Term Σ ty_xlenbits) (t_add x z) ιc = SyncVal (bv.add vx (bv.of_Z z)))
      by (intros x vx z Hx; cbn; rewrite Hx; reflexivity).
    induction ds as [|d ds IH]; intros a off ν Ha Hν Hok Hi1 Hi2.
    { iIntros "_". cbn. done. }
    destruct d as [[| |t]|pub dir c v|pub c v|x|x];
      cbn [gen_data_at concretize_data data_ok data_vals data_vctx val_spec_map] in *.
    3: { (* a pinned (Known) cell: per-run route, both words are the value *)
      destruct Hok as [Hrng [Ht Hok]].
      unfold declare_init_memory in Hi1, Hi2. cbn [gen_init_mem base.omap list_omap val_spec_map] in Hi1, Hi2.
      apply Forall_cons in Hi1 as [Hv1 Hi1]. apply Forall_cons in Hi2 as [Hv2 Hi2]. cbn in Hv1, Hv2.
      unfold interp_mem_with_public_memory. cbn [big_opL].
      unfold cell_pub, cell_addr. cbn [fst snd val_spec_map].
      iIntros "[Hc Hrest]". cbn [asn.interpret gen_cell_at interpret_chunk].
      rewrite Hv1 Hv2. rewrite ptstomem_sync_is_nonsync.
      iSplitL "Hc".
      { cbn. rewrite !Hs Ha Ht. iFrame "Hc". iSplit; [iPureIntro|done]. cbn. first [exact I | reflexivity | rewrite Ht; first [exact I | reflexivity]]. }
      iSplitR.
      { cbn. rewrite Ha. iSplit; [iPureIntro|done]. cbn.
        rewrite data_unsigned_of_N_small; [|unfold maxAddr, minAddr, lenAddr in Hrng; lia].
        unfold maxAddr, minAddr in *. lia. }
      iApply (IH (t_add a 4) (off + 4)%N ν (@inst_t_add4 Σc ιc a off Ha) Hν Hok Hi1 Hi2 with "Hrest"). }
    - (* a Secret cell *)
      destruct Hok as [Hrng [_ Hok]].
      unfold declare_init_memory in Hi1, Hi2. cbn [gen_init_mem base.omap list_omap val_spec_map] in Hi1, Hi2.
      unfold interp_mem_with_public_memory. cbn [big_opL].
      unfold cell_pub, cell_addr. cbn [fst snd val_spec_map].
      iIntros "[Hc Hrest]". cbn [asn.interpret gen_cell_at].
      iSplitL "Hc".
      { iExists (NonSyncVal (get_word μ1 (bv.of_N off)) (get_word μ2 (bv.of_N off))). cbn.
        rewrite inst_subst inst_sub_wk1 Ha. iExact "Hc". }
      iSplitR.
      { cbn. rewrite Ha. iSplit; [iPureIntro|done]. cbn.
        rewrite data_unsigned_of_N_small; [|unfold maxAddr, minAddr, lenAddr in Hrng; lia].
        unfold maxAddr, minAddr in *. lia. }
      iApply (IH (t_add a 4) (off + 4)%N ν (@inst_t_add4 Σc ιc a off Ha) Hν Hok Hi1 Hi2 with "Hrest").
    - (* a Public cell *)
      destruct Hok as [Hrng [_ Hok]].
      unfold declare_init_memory in Hi1, Hi2. cbn [gen_init_mem base.omap list_omap val_spec_map] in Hi1, Hi2.
      unfold interp_mem_with_public_memory. cbn [big_opL].
      unfold cell_pub, cell_addr. cbn [fst snd val_spec_map].
      iIntros "[Hc Hrest]". cbn [asn.interpret gen_cell_at].
      iSplitL "Hc".
      { iExists (SyncVal (get_word μ1 (bv.of_N off))). cbn [asn.interpret interpret_chunk].
        cbn. rewrite inst_subst inst_sub_wk1 Ha. iFrame "Hc". iSplit; [iPureIntro; first [exact I | reflexivity]|done]. }
      iSplitR.
      { cbn. rewrite Ha. iSplit; [iPureIntro|done]. cbn.
        rewrite data_unsigned_of_N_small; [|unfold maxAddr, minAddr, lenAddr in Hrng; lia].
        unfold maxAddr, minAddr in *. lia. }
      iApply (IH (t_add a 4) (off + 4)%N ν (@inst_t_add4 Σc ιc a off Ha) Hν Hok Hi1 Hi2 with "Hrest").
    - (* a word array: its value is ν's head *)
      destruct Hok as [Hc [Hrng Hok]].
      destruct (env.view ν) as [ν' tv].
      change (inst (env.snoc ν' (v∷clemv_ty 4) tv) ιc)
        with (env.snoc (inst ν' ιc) (v∷clemv_ty 4) (inst (T := fun Σ => Term Σ (clemv_ty 4)) tv ιc)) in Hν.
      apply env.inversion_eq_snoc in Hν as [Hν Htv].
      cbn [env.head env.tail].
      assert (Hcz : inst (T := fun Σ => Term Σ ty_xlenbits) (subst c ζ) ιc
                    = SyncVal (rv_val (inst (T := fun Σ => Term Σ ty_xlenbits) (subst c ζ) ιc)))
        by (rewrite Hs; exact Hc).
      assert (Hdc : data_count ιc (subst c ζ) = data_count ι c) by (unfold data_count; rewrite Hs; reflexivity).
      assert (Ha' : inst (T := fun Σ => Term Σ ty_xlenbits) (t_add4n a (subst c ζ)) ιc
                    = SyncVal (@bv.of_N xlenbits (off + 4 * N.of_nat (data_count ι c)))).
      { rewrite -Hdc. exact (@inst_t_add4n Σc ιc a (subst c ζ) off Ha Hcz). }
      unfold declare_init_memory in Hi1, Hi2. rewrite gen_init_mem_none_app in Hi1, Hi2.
      unfold interp_mem_with_public_memory at 1. rewrite big_sepL_app.
      iIntros "[Hcells Hrest]".
      iSplitL "Hcells".
      2: { iApply (IH (t_add4n a (subst c ζ)) (off + 4 * N.of_nat (data_count ι c))%N ν' Ha' Hν Hok Hi1 Hi2
                     with "Hrest"). }
      assert (Hcv : inst (T := fun Σ => Term Σ ty_xlenbits) (subst c ζ) ιc
                    = SyncVal (bv.of_nat (n := xlenbits) (data_count ι c)))
        by (rewrite Hs Hc data_count_spec; reflexivity).
      rewrite data_ofN_lin in Ha'.
      (* the chunk's arguments carry instances other than these equations';
         `pose proof (H : A = _)` re-states each at the goal's own term *)
      destruct dir, pub; cbn [gen_arr_at gen_pub_at clem_arrv interpret_chunk data_dir];
        cbn [luser inst inst_env env.map instprop instprop_formula].
      all: match goal with |- context [luser (arrv ?w ?s ?t) [?A; ?C; ?E; ?T]] =>
             change (luser (arrv w s t) [A; C; E; T]) with (interp_arrv w s A C E T);
             pose proof (Hcv : C = _) as EC; pose proof (Htv : T = _) as ET; rewrite EC ET
           end.
      1-2: match goal with |- context [interp_arrv ?w ?s ?A ?C ?E ?T] =>
             pose proof (Ha : A = _) as EA; pose proof (Ha' : E = _) as EE; rewrite EA EE end.
      3-4: match goal with |- context [interp_arrv ?w ?s ?A ?C ?E ?T] =>
             pose proof (Hta _ _ (-4)%Z Ha' : A = _) as EA; pose proof (Hta _ _ (-4)%Z Ha : E = _) as EE;
             rewrite EA EE end.
      all: cbn [data_dir].
      + iSplitL; [iApply (data_cells_arrv true off (data_count ι c) μ1 μ2 Hrng with "Hcells")
                 |iSplit; [iPureIntro; first [exact I | reflexivity]|done]].
      + iApply (data_cells_arrv false off (data_count ι c) μ1 μ2 Hrng with "Hcells").
      + iSplitL; [iApply (data_cells_arrv_down true off (data_count ι c) μ1 μ2 Hrng with "Hcells")
                 |iSplit; [iPureIntro; first [exact I | reflexivity]|done]].
      + iApply (data_cells_arrv_down false off (data_count ι c) μ1 μ2 Hrng with "Hcells").
    - (* a byte array *)
      destruct Hok as [Hc [Hbr [Hrng Hok]]].
      destruct (env.view ν) as [ν' tv].
      change (inst (env.snoc ν' (v∷clemv_ty 1) tv) ιc)
        with (env.snoc (inst ν' ιc) (v∷clemv_ty 1) (inst (T := fun Σ => Term Σ (clemv_ty 1)) tv ιc)) in Hν.
      apply env.inversion_eq_snoc in Hν as [Hν Htv].
      cbn [env.head env.tail].
      assert (Hcv : inst (T := fun Σ => Term Σ ty_xlenbits) (subst c ζ) ιc
                    = SyncVal (bv.of_nat (n := xlenbits) (data_count ι c)))
        by (rewrite Hs Hc data_count_spec; reflexivity).
      assert (Hc4 : inst (T := fun Σ => Term Σ ty_xlenbits) (t_ceil4 (subst c ζ)) ιc
                    = SyncVal (rv_val (inst (T := fun Σ => Term Σ ty_xlenbits) (t_ceil4 (subst c ζ)) ιc))).
      { change (t_ceil4 (subst c ζ)) with (subst (t_ceil4 c) ζ). rewrite Hs. cbn. rewrite Hc. reflexivity. }
      assert (Hdc : data_count ιc (t_ceil4 (subst c ζ)) = data_count ι (t_ceil4 c)).
      { unfold data_count. change (t_ceil4 (subst c ζ)) with (subst (t_ceil4 c) ζ). rewrite Hs. reflexivity. }
      assert (Ha' : inst (T := fun Σ => Term Σ ty_xlenbits) (t_add4n a (t_ceil4 (subst c ζ))) ιc
                    = SyncVal (@bv.of_N xlenbits (off + 4 * N.of_nat (data_count ι (t_ceil4 c))))).
      { rewrite -Hdc. exact (@inst_t_add4n Σc ιc a (t_ceil4 (subst c ζ)) off Ha Hc4). }
      assert (He : inst (T := fun Σ => Term Σ ty_xlenbits) (term_binop bop.bvadd a (subst c ζ)) ιc
                   = SyncVal (bv.add (bv.of_N off) (bv.of_nat (n := xlenbits) (data_count ι c)))).
      { cbn [inst inst_term]. rewrite Ha Hcv. reflexivity. }
      unfold declare_init_memory in Hi1, Hi2. rewrite gen_init_mem_none_app in Hi1, Hi2.
      unfold interp_mem_with_public_memory at 1. rewrite big_sepL_app.
      iIntros "[Hcells Hrest]".
      iSplitL "Hcells".
      2: { iApply (IH (t_add4n a (t_ceil4 (subst c ζ))) (off + 4 * N.of_nat (data_count ι (t_ceil4 c)))%N
                     ν' Ha' Hν Hok Hi1 Hi2 with "Hrest"). }
      assert (Hkm : (data_count ι c <= 4 * data_count ι (t_ceil4 c))%nat).
      { apply data_count_ceil4; [exact Hc|]. unfold maxAddr, minAddr, lenAddr in Hbr. lia. }
      destruct pub; cbn [gen_pub_at clem_arrv interpret_chunk];
        cbn [luser inst inst_env env.map instprop instprop_formula].
      all: match goal with |- context [luser (arrv ?w ?s ?t) [?A; ?C; ?E; ?T]] =>
             change (luser (arrv w s t) [A; C; E; T]) with (interp_arrv w s A C E T);
             pose proof (Ha : A = _) as EA; pose proof (Hcv : C = _) as EC; pose proof (He : E = _) as EE;
             pose proof (Htv : T = _) as ET; rewrite EA EC EE ET
           end.
      + iSplitL; [iApply (@data_cells_arrv_bytes _ _ true off _ _ μ1 μ2 Hkm Hrng with "Hcells")
                 |iSplit; [iPureIntro; first [exact I | reflexivity]|done]].
      + iApply (@data_cells_arrv_bytes _ _ false off _ _ μ1 μ2 Hkm Hrng with "Hcells").
    - (* an anchor *)
      destruct Hok as [Hx Hok]. iIntros "H". cbn [asn.interpret]. iSplitR.
      { cbn. iSplit; [iPureIntro|done]. rewrite Hs Hx Ha. reflexivity. }
      iApply (IH (subst x ζ) off ν (eq_trans (Hs x) Hx) Hν Hok Hi1 Hi2 with "H").
    - (* a pointer: the cells continue at x's value *)
      destruct Hok as [Hx Hok]. iIntros "H".
      assert (Hx' : inst (T := fun Σ => Term Σ ty_xlenbits) (subst x ζ) ιc
                    = SyncVal (@bv.of_N xlenbits (bv.bin (rv_val (inst (T := fun Σ => Term Σ ty_xlenbits) x ι))))).
      { rewrite Hs bv.of_N_bin. exact Hx. }
      iApply (IH (subst x ζ) _ ν Hx' Hν Hok Hi1 Hi2 with "H").
  Qed.

End DataImplPre.
