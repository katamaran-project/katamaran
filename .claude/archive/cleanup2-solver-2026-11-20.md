# PLAN-cleanup-2 removed proof text, theories/Symbolic/Solver.v (2026-11-20)

## B5 — primed contradiction lemmas (now derived via `formula_propeq_sym`)

```coq
    Lemma formula_propeq_neq_contra' {w : World} {σ} (t1 t2 : Term w σ) :
      ⊢ instpred (formula_relop bop.neq t2 t1) -∗
        (instpred (formula_propeq t1 t2) ∗-∗ instpred (@formula_false w)).
    Proof.
      rewrite formula_relop_term. unfold repₚ. crushPredEntails2. crushPredEntails3.
      cbn in H1. rewrite H2 in H1. destruct (inst t2 ι); cbn in H1;
        repeat destruct Classes.eq_dec; cbn in H1; try discriminate; try congruence.
    Qed.

    Lemma formula_neq_propeq_contra' {w : World} {σ} (t1 t2 : Term w σ) :
      ⊢ instpred (formula_propeq t2 t1) -∗
        (instpred (formula_relop bop.neq t1 t2) ∗-∗ instpred (@formula_false w)).
    Proof.
      rewrite formula_relop_term. unfold repₚ. crushPredEntails2. crushPredEntails3.
      cbn in H1. rewrite H1 in H2. destruct (inst t1 ι); cbn in H2;
        repeat destruct Classes.eq_dec; cbn in H2; try discriminate; try congruence.
    Qed.
```
