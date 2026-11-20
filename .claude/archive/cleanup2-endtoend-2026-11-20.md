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
