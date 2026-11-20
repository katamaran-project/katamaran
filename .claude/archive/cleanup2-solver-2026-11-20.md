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

## D2 — `simplify_eq_spec` plus case, six copies replaced by `plus_secLeak_case`

Original text from the first block to the sixth (blocks in between included):

```coq
{ destruct a as (H1 & H2 & eq12). subst.
                rewrite IHtl2. rewrite formula_relop_term.
                apply secLeakT_spec in H1.
                destruct H1.
                constructor; cbn. intros ι Hwco; cbn.
                specialize (fromEntails0 ι Hwco I).
                cbn in fromEntails0. unfold instpred_formula_secLeak in fromEntails0.
                destruct inst, inst, inst; cbn;
                  split; intro H; rv_crush.
                all: try contradiction.
              }
              destruct (Term_eqb_relval_spec tl2 tr2); subst.
              { destruct a as (H1 & H2 & eq12). subst.
                rewrite IHtl1. rewrite formula_relop_term.
                apply secLeakT_spec in H1.
                destruct H1.
                constructor; cbn. intros ι Hwco; cbn.
                specialize (fromEntails0 ι Hwco I).
                cbn in fromEntails0. unfold instpred_formula_secLeak in fromEntails0.
                destruct inst, inst, inst; cbn;
                  split; intro H; rv_crush.
                all: try contradiction.
              }
              destruct (Term_eqb_relval_spec tl1 tr2); subst.
              { destruct a as (H1 & H2 & eq12). subst.
                rewrite IHtl2. rewrite formula_relop_term.
                apply secLeakT_spec in H1.
                destruct H1.
                constructor; cbn. intros ι Hwco; cbn.
                specialize (fromEntails0 ι Hwco I).
                cbn in fromEntails0. unfold instpred_formula_secLeak in fromEntails0.
                destruct inst, inst, inst; cbn;
                  split; intro H; rv_crush.
                all: try contradiction.
              }
              destruct (Term_eqb_relval_spec tl2 tr1); subst.
              {
                destruct a as (H1 & H2 & eq12). subst.
                rewrite IHtl1. rewrite formula_relop_term.
                apply secLeakT_spec in H1.
                destruct H1.
                constructor; cbn. intros ι Hwco; cbn.
                specialize (fromEntails0 ι Hwco I).
                cbn in fromEntails0. unfold instpred_formula_secLeak in fromEntails0.
                destruct inst, inst, inst; cbn;
                  split; intro H; rv_crush.
                all: try contradiction.
              }
              arw. constructor; intros ι _; cbn.
              destruct inst, inst, inst, inst; cbn;
                split; intro H; rv_crush.
            * destruct (Term_eqb_relval_spec tl1 tr1); subst.
              { destruct a as (H1 & H2 & eq12). subst.
                rewrite IHtl2. rewrite formula_relop_term.
                apply secLeakT_spec in H1.
                destruct H1.
                constructor; cbn. intros ι Hwco; cbn.
                specialize (fromEntails0 ι Hwco I).
                cbn in fromEntails0. unfold instpred_formula_secLeak in fromEntails0.
                destruct inst, inst, inst; cbn;
                  split; intro H; rv_crush.
                all: try contradiction.
              }
              destruct (Term_eqb_relval_spec tl2 tr1); subst.
              { destruct a as (H1 & H2 & eq12). subst.
                rewrite IHtl1. rewrite formula_relop_term.
                apply secLeakT_spec in H1.
                destruct H1.
                constructor; cbn. intros ι Hwco; cbn.
                specialize (fromEntails0 ι Hwco I).
                cbn in fromEntails0. unfold instpred_formula_secLeak in fromEntails0.
                destruct inst, inst, inst; cbn;
                  split; intro H; rv_crush.
                all: try contradiction.
              }
```

## D2 (cont.) — `simplify_eq_spec` and/or cases: this block, identical in both, replaced by `andor_secLeak_case`

```coq
              destruct a as (Hl1 & Hr1 & eql1r1).
              destruct a0 as (Hl2 & Hr2 & eql2r2).
              subst.
              apply secLeakT_spec in Hl1. apply secLeakT_spec in Hl2.
              destruct Hl1, Hl2.
              constructor; cbn. intros ι Hwco; cbn.
              specialize (fromEntails0 ι Hwco I). specialize (fromEntails1 ι Hwco I).
              cbn in *. unfold instpred_formula_secLeak in fromEntails0, fromEntails1.
```
