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
