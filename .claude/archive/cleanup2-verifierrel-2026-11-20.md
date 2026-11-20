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
