# PLAN-cleanup-2 D5/D4 archive (2026-11-20)

## D5: theories/Symbolic/PartialEvaluation.v, original proofs replaced by `bool_binop_sound`

```coq
    Lemma peval_and_sound (t1 t2 : Term Σ ty.bool) :
      peval_and t1 t2 ≡ term_binop bop.and t1 t2.
    Proof with lsolve.
      depelim t1.
      - depelim t2... apply peval_and_val_sound.
      - cbn. rewrite term_and_comm. apply peval_and_val_sound.
      - depelim t2... apply peval_and_val_sound.
      - depelim t2... apply peval_and_val_sound.
      - depelim t2... apply peval_and_val_sound.
    Qed.

    Lemma peval_or_sound (t1 t2 : Term Σ ty.bool) :
      peval_or t1 t2 ≡ term_binop bop.or t1 t2.
    Proof with lsolve.
      depelim t1.
      - depelim t2...
        apply peval_or_val_sound.
      - rewrite term_or_comm. apply peval_or_val_sound.
      - depelim t2... apply peval_or_val_sound.
      - depelim t2... apply peval_or_val_sound.
      - depelim t2... apply peval_or_val_sound.
    Qed.
```

`peval_plus_sound` / `peval_minus_sound` already shared `int_binop_close`; unchanged.
