# PLAN-cleanup-2 archive: EndToEnd.v / Validity.v / GenCompose.v (2026-11-20)

## B4: `cfg_instrs_safe_with_mem` (EndToEnd.v), removed

Statement identical to `cfg_instrs_verified_with_mem`; its one user
(`cfg_instrs_endToEnd_gen`) now calls `cfg_instrs_verified_with_mem` directly.

```coq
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
```

## F7: unsealing preambles replaced by `Validity.contract_unseal`

Removed lines, in order: `EndToEnd.cfg_instrs_verified_with_mem` (lines 1-17;
`subst instrs.` kept), then `GenCompose.contract_setup` (lines 18-23).

```coq
    apply ValidCFGVerifierContract_elim in valid_contract.
    destruct valid_contract as (instrs' & valid_contract & Hstrip & Hval).
    rewrite <- Hstrip in Hleninstrs. rewrite strip_length in Hleninstrs.
    assert (Hbridge : instrs_of_list (bv.of_N init_addr) (cfg_instrs contract)
                    = ai_instr <$> instrs_of_list (bv.of_N init_addr) instrs')
      by (rewrite <- Hstrip; unfold strip; now rewrite fmap_instrs_of_list).
    rewrite Hbridge. clear Hbridge Hstrip.
    destruct contract.
    cbn in valid_contract, contractPlacement,
      HexitFaith, ImplPre.
    unfold cfg_vc, Valid_CFG_VC, CFG_VC_triple in valid_contract.
    assert (Hif : itable_rel (w := wlctx R)
                    (instrs_of_list (bv.of_N init_addr) instrs')
                    (table_of_list cfg_placement 0 instrs') ι).
    { apply itable_faith_of_list; [exact contractPlacement|].
      apply table_bound_of_lenAddr, Hleninstrs. }
              valid_contract _ Hif HexitFaith
    apply ValidCFGVerifierContract_elim in Hc as (annot & Hv & Hstrip & Hval).
    split; [destruct c; exact Hv|].
      assert (E1 : ai_instr <$> instrs_of_list pbase annot = instrs_of_list pbase (cfg_instrs c)).
      { rewrite <- Hstrip. unfold strip. now rewrite fmap_instrs_of_list. }
      + apply itable_faith_of_list; [exact Hplace|].
        rewrite <- (strip_length annot). rewrite Hstrip. exact Hfit.
```

## F8: `GenCompose.contract_setup` inlined into its one user `contract_run`

As it stood after F7. Its body now lives in `contract_run` as three
`assert`s (HM, HifM, Hbs) plus `rewrite <- HM`.

```coq
  Lemma contract_setup {R : LCtx} (c : @CFGVerifierContract R)
      (Hc : ValidCFGVerifierContract c)
      (ι : Valuation R) (pbase : bv xlenbits) (P : gmap (bv xlenbits) AST)
      (Hplace : inst (T := fun Σ => Term Σ ty_xlenbits) (cfg_placement c) ι = SyncVal pbase)
      (Hfit : (bv.bin pbase + 4 * N.of_nat (length (cfg_instrs c)) < bv.exp2 xlenbits)%N)
      (Hin : instrs_of_list pbase (cfg_instrs c) ⊆ P) :
    exists (annot : list AnnotInstr) (M : gmap (bv xlenbits) AnnotInstr),
      safeE (cfg_postprocess (scfg_verification_condition
        (extend_to_minimal_pre (cfg_precondition c))
        (table_of_list (cfg_placement c) 0 annot)
        (cfg_exit c) (cfg_fuel c) (cfg_postcondition c) wnil))
      /\ ai_instr <$> M = P
      /\ itable_rel (w := wlctx R) M
           (table_of_list (cfg_placement c) 0 annot) ι
      /\ (forall words, ⊢ blocksSound words M).
  Proof.
    destruct (contract_unseal c Hc ι pbase Hplace Hfit) as (annot & Hv & E1 & Hval & Hif).
    exists annot, (instrs_of_list pbase annot ∪ (AST_AnnotInstr <$> P)).
    split; [exact Hv|].
    split; [|split].
    - rewrite map_fmap_union.
      rewrite E1. rewrite <- map_fmap_compose.
      assert (E2 : (ai_instr ∘ AST_AnnotInstr) <$> P = P)
        by (apply map_eq; intros k; rewrite lookup_fmap; destruct (P !! k); reflexivity).
      rewrite E2. now apply map_subseteq_union.
    - apply (itable_faith_weaken (m := instrs_of_list pbase annot)).
      + apply map_union_subseteq_l.
      + exact Hif.
    - intros words. apply blocksSound_of_map.
      intros v ai Hlk. apply lookup_union_Some_raw in Hlk as [Hl|[_ Hr]].
      + apply instrs_of_list_elem_of in Hl.
        unfold annotsValid in Hval. rewrite List.Forall_forall in Hval.
        exact (Hval _ Hl).
      + rewrite lookup_fmap in Hr. destruct (P !! v); cbn in Hr; [|discriminate].
        injection Hr as <-. discriminate.
  Qed.

  (* contract_run's old proof *)
    destruct (contract_setup c Hc ι pbase P Hplace Hfit Hin) as (annot & M & Hv & HM & Hif & Hbs).
    subst P.
    exact (sound_scfg_verification_condition_myWP2 Hv ExitCond Hif Hef Hbs).
```
