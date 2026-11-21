# PLAN-cleanup-2: VerifierRel.v removals (2026-11-20, not compiled)

## B2: the two rcfg_* proofs before the merge into rcfg_triple_verification_condition

```coq
    Lemma rcfg_verification_condition {Σ : LCtx}
      (req : Assertion (Σ ▻ "a"∷ty_xlenbits)) (instrs : gmap (bv xlenbits) AnnotInstr)
      (words : bv xlenbits -> bv word)
      (cexit : RelVal ty_xlenbits) (fuel : nat)
      (ens : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits))
      (tbl : SInstrTable (wlctx Σ)) (exits : SExitTable (wlctx Σ)) {w} :
      ⊢ RSat LogicalSoundness.RProp (w := w)
          (ccfg_verification_condition None req instrs words cexit fuel ens tbl exits)
          (scfg_verification_condition req tbl exits fuel ens w).
    Proof.
      unfold ccfg_verification_condition, scfg_verification_condition.
      rsolve.
    Qed.

    (* The same for a LOOP VC (PLAN-arrv-auto D5): only `self` differs, the
       loop's own block called back at its head. *)
    Lemma rcfg_loop_verification_condition (b : BlkAnnot)
      (req : Assertion (blk_ctx b ▻ "a"∷ty_xlenbits)) (instrs : gmap (bv xlenbits) AnnotInstr)
      (words : bv xlenbits -> bv word)
      (cexit : RelVal ty_xlenbits) (fuel : nat)
      (ens : Assertion (blk_ctx b ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits))
      (tbl : SInstrTable (wlctx (blk_ctx b))) (exits : SExitTable (wlctx (blk_ctx b))) {w} :
      ⊢ RSat LogicalSoundness.RProp (w := w)
          (ccfg_verification_condition (Some (self_of_blk b)) req instrs words cexit fuel
             ens tbl exits)
          (scfg_loop_verification_condition b req tbl exits fuel ens w).
    Proof.
      unfold ccfg_verification_condition, scfg_loop_verification_condition.
      rsolve.
    Qed.

```

## B3: the Monotonic (MHeapSpec eq) instances of Section Shallow (deleted unbuilt; plan: if VerifierRel.vo or Adequacy.vo fails, restore and record which lemma needed them)

```coq
    #[export] Instance mono_cchunk_gc :
      Monotonic (MHeapSpec eq) cchunk_gc.
    Proof. firstorder. Qed.

```

```coq
    Import (hints) CStoreSpec.

    #[export] Instance mono_cexec_instruction {i a np w} :
      Monotonic (MHeapSpec eq) (cexec_instruction i a np w).
    Proof. typeclasses eauto. Qed.

    (* mono_cexec_cfg_addr's `typeclasses eauto` needs these for the two ghost
       binds, exactly as it needs mono_cchunk_gc for chunk_gc's. *)
    #[export] Instance mono_cexec_ghost {a} :
      Monotonic (MHeapSpec eq) (cexec_ghost a).
    Proof. destruct a; typeclasses eauto. Qed.

    #[export] Instance mono_cexec_ghosts {gs} :
      Monotonic (MHeapSpec eq) (cexec_ghosts gs).
    Proof. induction gs; cbn; typeclasses eauto. Qed.

    #[export] Instance mono_cauto_ghosts :
      Monotonic (MHeapSpec eq) cauto_ghosts.
    Proof.
      intros P Q PQ h [gs H]. exists gs.
      exact (mono_cexec_ghosts PQ h H).
    Qed.

    #[export] Instance mono_cexec_before {ai} :
      Monotonic (MHeapSpec eq) (cexec_before ai).
    Proof. unfold cexec_before. typeclasses eauto. Qed.

    #[export] Instance mono_cauto_close {self} :
      Monotonic (MHeapSpec eq) (cauto_close self).
    Proof. destruct self; cbn; typeclasses eauto. Qed.

    #[export] Instance mono_cexec_block_at {b fx v} :
      Monotonic (MHeapSpec eq) (cexec_block_at b fx v).
    Proof. unfold cexec_block_at. typeclasses eauto. Qed.

    #[export] Instance mono_cexec_block {b v} :
      Monotonic (MHeapSpec eq) (cexec_block b v).
    Proof. unfold cexec_block. typeclasses eauto. Qed.

    #[export] Instance mono_cexec_block_chk {instrs b v} :
      Monotonic (MHeapSpec eq) (cexec_block_chk instrs b v).
    Proof. unfold cexec_block_chk, cexec_block. typeclasses eauto. Qed.

    #[export] Instance mono_cexec_cfg_addr {instrs words cexit fuel self first apc anp} :
      Monotonic (MHeapSpec eq) (cexec_cfg_addr instrs words cexit fuel self first apc anp).
    Proof.
      revert first apc anp. induction fuel; intros first apc anp.
      - typeclasses eauto.
      - cbn [cexec_cfg_addr]. destruct (ty.RVToOption apc) as [v|].
        + cbn [CHeapSpec.angelic_binary].
          destruct (negb first && exit_hit cexit v);
            destruct self as [[b fx]|]; destruct first;
            cbn [CHeapSpec.pure CHeapSpec.error bind];
            try destruct (instrs !! v) as [ai|]; try destruct (ai_block ai);
            unfold cexec_block_chk, cexec_block; typeclasses eauto.
        + typeclasses eauto.
    Qed.

```

## E4: the proof tails of itable/etable/wtable_rel_of_faith_forget before forgetting_rnenv_inst (statements unchanged)

```coq
      itable_rel instrs' tbl' ιΣ ->
      (forgetting θ (ℛ⟦RNEnv LVar Σ'⟧ ιΣ ζ) ⊢ itable_rel instrs' (subst_itable (persist ζ θ) tbl'))%I.
    Proof.
      intros Hfaith.
      constructor.
      intros ι Hpc Hrel.
      unfold forgetting, RNEnv, RInst in Hrel.
      cbn in Hrel.
      unfold itable_rel, subst_itable.
      rewrite List.Forall_map.
      eapply List.Forall_impl; [|exact Hfaith].
      intros [t i] (v & Hv & Hm).
      exists v.
      split; [|exact Hm].
      cbn.
      rewrite inst_subst inst_persist Hrel.
      exact Hv.
    Qed.
```

```coq
    Proof.
      intros Hfaith.
      constructor.
      intros ι Hpc Hrel.
      unfold forgetting, RNEnv, RInst in Hrel.
      cbn in Hrel.
      unfold etable_rel, subst_etable.
      destruct Hfaith as (v & Hv & Hc).
      exists v.
      split; [|exact Hc].
      rewrite inst_subst inst_persist Hrel.
      exact Hv.
    Qed.
```

```coq
    Proof.
      intros Hfaith.
      constructor.
      intros ι Hpc Hrel.
      unfold forgetting, RNEnv, RInst in Hrel.
      cbn in Hrel.
      unfold wtable_rel, subst_itable.
      eapply forall2_map_impl; [|exact Hfaith].
      intros [t i] cx (v & Hv & Hy).
      exists v.
      cbn.
      rewrite inst_subst inst_persist Hrel.
      split; [exact Hv|exact Hy].
    Qed.
```

