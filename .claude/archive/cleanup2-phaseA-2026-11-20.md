# PLAN-cleanup-2 Phase A: removed text, verbatim (2026-11-20, from issue/cleanup-2 at bccf3bdd)

## theories/Symbolic/Solver.v (orig L1603-L1604) A1 commented-out code

```coq
              (* constructor; intros ι _; cbn. destruct inst, inst, ι.[? l∷ty.int]; cbn; *)
              (*   split; intro H; rv_crush. *)
```

## theories/Symbolic/Solver.v (orig L1609-L1610) A1 commented-out code

```coq
              (* constructor; intros ι _; cbn. destruct inst, inst, i; cbn; *)
              (*   split; intro H; rv_crush. *)
```

## theories/Symbolic/Solver.v (orig L2232-L2357) A1 commented-out code

```coq
        (* - rewrite instpred_formula_propeq_com'. *)
        (*   arw. *)
        (* - destruct op; cbn; auto. *)
        (*   + (*plus*) *)
        (*     destruct tr using Term_int_case; cbn; arw. *)
        (*     * destruct (Term_eqb_relval_spec tl1 tr1); subst; try destruct a as (sL1 & sL2 & H); try apply secLeakT_spec in sL1; try apply secLeakT_spec in sL2. *)
        (*       cbn in sL1. *)
        (*       { rewrite IHtl2. subst. constructor; intros ι Hwco. *)
        (*         destruct sL1. specialize (fromEntails0 ι Hwco I). unfold instpred_formula_secLeak in fromEntails0. *)
        (*         cbn. unfold instpred_formula_propeq. cbn. *)
        (*         destruct inst, inst, inst; cbn. *)
        (*         all: try contradiction. *)
        (*         all: split; intro H'; try congruence. *)
        (*         all: inversion H'; try apply f_equal; try apply f_equal2. *)
        (*         all: try lia. } *)
        (*       destruct (Term_eqb_relval_spec tl2 tr2); subst; try destruct a as (sL1 & sL2 & H); try apply secLeakT_spec in sL1; try apply secLeakT_spec in sL2. *)
        (*       cbn in sL1. *)
        (*       { rewrite IHtl1. subst. constructor; intros ι Hwco. *)
        (*         destruct sL1. specialize (fromEntails0 ι Hwco I). unfold instpred_formula_secLeak in fromEntails0. *)
        (*         cbn. unfold instpred_formula_propeq. cbn. *)
        (*         destruct inst, inst, inst; cbn. *)
        (*         all: try contradiction. *)
        (*         all: split; intro H'; try congruence. *)
        (*         all: inversion H'; try apply f_equal; try apply f_equal2. *)
        (*         all: try lia. } *)
        (*       destruct (Term_eqb_relval_spec tl1 tr2); subst; try destruct a as (sL1 & sL2 & H); try apply secLeakT_spec in sL1; try apply secLeakT_spec in sL2. *)
        (*       cbn in sL1. *)
        (*       { rewrite IHtl2. subst. constructor; intros ι Hwco. *)
        (*         destruct sL1. specialize (fromEntails0 ι Hwco I). unfold instpred_formula_secLeak in fromEntails0. *)
        (*         cbn. unfold instpred_formula_propeq. cbn. *)
        (*         destruct inst, inst, inst; cbn. *)
        (*         all: try contradiction. *)
        (*         all: split; intro H'; try congruence. *)
        (*         all: inversion H'; try apply f_equal. *)
        (*         all: try lia. *)
        (*         all: apply f_equal2; try lia. *)
        (*       } *)
        (*       destruct (Term_eqb_relval_spec tl2 tr1); subst; try destruct a as (sL1 & sL2 & H); try apply secLeakT_spec in sL1; try apply secLeakT_spec in sL2. *)
        (*       cbn in sL1. *)
        (*       { rewrite IHtl1. subst. constructor; intros ι Hwco. *)
        (*         destruct sL1. specialize (fromEntails0 ι Hwco I). unfold instpred_formula_secLeak in fromEntails0. *)
        (*         cbn. unfold instpred_formula_propeq. cbn. *)
        (*         destruct inst, inst, inst; cbn. *)
        (*         all: try contradiction. *)
        (*         all: split; intro H'; try congruence. *)
        (*         all: inversion H'; try apply f_equal. *)
        (*         all: try lia. *)
        (*         all: apply f_equal2; try lia. *)
        (*       } *)
        (*       arw. *)
        (*     * destruct (Term_eqb_relval_spec tl1 tr1); subst; try destruct a as (sL1 & sL2 & H); try apply secLeakT_spec in sL1; try apply secLeakT_spec in sL2. *)
        (*       cbn in sL1. *)
        (*       { rewrite IHtl2. subst. constructor; intros ι Hwco. *)
        (*         destruct sL1. specialize (fromEntails0 ι Hwco I). unfold instpred_formula_secLeak in fromEntails0. *)
        (*         cbn. unfold instpred_formula_propeq. cbn. *)
        (*         destruct inst, inst, inst; cbn. *)
        (*         all: try contradiction. *)
        (*         all: split; intro H'; try congruence. *)
        (*         all: inversion H'; try apply f_equal. *)
        (*         all: try lia. *)
        (*         all: apply f_equal2; try lia. *)
        (*       } *)
        (*       destruct (Term_eqb_relval_spec tl2 tr1); subst; try destruct a as (sL1 & sL2 & H); try apply secLeakT_spec in sL1; try apply secLeakT_spec in sL2. *)
        (*       cbn in sL1. *)
        (*       { rewrite IHtl1. subst. constructor; intros ι Hwco. *)
        (*         destruct sL1. specialize (fromEntails0 ι Hwco I). unfold instpred_formula_secLeak in fromEntails0. *)
        (*         cbn. unfold instpred_formula_propeq. cbn. *)
        (*         destruct inst, inst, inst; cbn. *)
        (*         all: try contradiction. *)
        (*         all: split; intro H'; try congruence. *)
        (*         all: inversion H'; try apply f_equal. *)
        (*         all: try lia. *)
        (*         all: apply f_equal2; try lia. *)
        (*       } *)
        (*       arw. *)
        (*   + (*minus*) unfold simplify_eq_binop_minus. arw. *)
        (*     (* constructor; intros ι _; cbn. lia. *) *)
        (*   + (*times*) unfold simplify_eq_binop_times. arw. *)
        (*     (* constructor; intros ι _; cbn. lia. *) *)
        (*   + (*and*) *)
        (*     destruct tr using Term_bool_case; cbn -[simplify_eq_val]; try rewrite simplify_propeq_val_spec; arw. *)
        (*     destruct (Term_eqb_spec tl1 tr1); cbn; subst; arw. *)
        (*     destruct (Term_eqb_spec tl2 tr2); subst; arw. *)
        (*   + (*or*) *)
        (*     destruct tr using Term_bool_case; cbn -[simplify_eq_val]; try rewrite simplify_propeq_val_spec; arw. *)
        (*     destruct (Term_eqb_spec tl1 tr1); cbn; subst; arw. *)
        (*     destruct (Term_eqb_spec tl2 tr2); subst; arw. *)
        (*   + (*pair*) *)
        (*     destruct tr using Term_prod_case; cbn -[simplify_eq_val]; try rewrite simplify_propeq_val_spec; auto; arw. *)
        (*     (* rewrite IHtl1 IHtl2. *) *)
        (*     (* rewrite !instpred_formula_propeqₚ'. *) *)
        (*     (* apply eqₚ_term_prod. *) *)
        (*   + (*cons*) destruct tr using Term_list_case; cbn -[simplify_eq_val]; try rewrite simplify_propeq_val_spec; auto; arw. *)
        (*     (* rewrite IHtl1 IHtl2. *) *)
        (*   + (*append*) *)
        (*     destruct tr using Term_list_case; cbn; auto; arw. *)
        (*     destruct (Term_eqb_spec tl1 tr1). subst; cbn; arw. *)
        (*     { rewrite IHtl2. constructor; intros ι _; cbn. *)
        (*       now rewrite app_inv_head_iff. } *)
        (*     destruct (Term_eqb_spec tl2 tr2). subst; cbn; arw. *)
        (*     { rewrite IHtl1. constructor; intros ι _; cbn. *)
        (*       now rewrite app_inv_tail_iff. } *)
        (*     arw. *)
        (*   + (*bvapp*) *)
        (*     assert (∀ mn (t : Term w (ty.bvec mn)) (e : m + n = mn), *)
        (*              instpred (simplify_eq_binop_bvapp' simplify_eq *)
        (*                          tl1 tl2 t e) ⊣⊢ *)
        (*              eqₚ (term_binop bop.bvapp tl1 tl2) *)
        (*                (eq_rect_r (fun l => Term w (ty.bvec l)) t e)); eauto. *)
        (*     intros mn t e. destruct mn, t using Term_bvec_case; subst; cbn; arw. *)
        (*     destruct eq_dec; arw; subst. *)
        (*     destruct transparent.nat_add_cancel_l, (uip eq_refl e); cbn. *)
        (*     arw. rewrite IHtl1 IHtl2. arw_slow. *)
        (*   + (*bvcons*) *)
        (*     assert (∀ sm (t : Term w (ty.bvec sm)) (e : S m = sm), *)
        (*               instpred (simplify_eq_binop_bvcons' simplify_eq *)
        (*                           tl1 tl2 t e) ⊣⊢ *)
        (*               eqₚ (term_binop bop.bvcons tl1 tl2) *)
        (*                 (eq_rect_r (fun l => Term w (ty.bvec l)) t e)); eauto. *)
        (*     intros sm t e. destruct sm, t using Term_bvec_case; subst; cbn; arw. *)
        (*     rewrite IHtl1 IHtl2. dependent elimination e; arw; arw_slow. *)
        (*   + (*relop*) *)
        (*     clear IHtl1 IHtl2. revert r tl1 tl2. *)
        (*     induction tr using Term_bool_ind; cbn; intros rop tl1 tl2; arw. *)
        (*     rewrite eqₚ_term_not eqₚ_term_not_relop. *)
        (*     destruct rop; cbn; auto. *)
```

## theories/Symbolic/Solver.v (orig L2391-L2411) A1 commented-out code

```coq
        (* - destruct tr using Term_tuple_case; cbn; arw. *)
        (*   induction IH; cbn. *)
        (*   { (* TODO: I didn't feel like making a lemma for this, but I should*) *)
        (*     constructor. intros ι _. destruct v. *)
        (*     split. *)
        (*     - cbn. auto. *)
        (*     - cbn. intro H. constructor. *)
        (*   } *)
        (*   destruct v; cbn; arw. *)
        (*   rewrite instpred_dlist_cat. *)
        (*   rewrite simplify_propeq_val_spec. *)
        (*   rewrite repₚ_term_tuple_snoc. apply bi.sep_proper. *)
        (*   by rewrite IHIH. auto. *)
        (*   induction ts0. *)
        (*   + env.destroy ts. cbn. (* TODO: Should have specialised lemma for this *) *)
        (*     constructor. intros ι _. unfold instpred_formula_propeq. cbn. split. *)
        (*     * auto. *)
        (*     * intro H. constructor. *)
        (*   + env.destroy ts. cbn. rewrite instpred_dlist_cat. rewrite IHts0. *)
        (*     rewrite IH. *)
        (*     Search instpred_formula_propeq term_tuple. *)
```

## theories/Symbolic/Solver.v (orig L4922-L4954) A1 commented-out code

```coq
          (*     match fact with *)
          (*     | @formula_secLeak _ σ t => *)
          (*         fun t1' t2' => *)
          (*           match eq_dec σ σ' with *)
          (*           | left Heqσ => *)
          (*               let t' := eq_rect σ (Term _) t σ' Heqσ in *)
          (*               if Term_eqb t' t1' || Term_eqb t' t2' *)
          (*               then Some (formula_propeq t1' t2') *)
          (*               else None *)
          (*           | right _ => None *)
          (*           end *)
          (*     | _ => fun _ _ => None *)
          (*     end *)
          (* | _ => fun _ _ => None *)
          (* end t1 t2 *)
          (* let hyp' := peval_formula_relop_neg op t1 t2 in *)
          (* if formula_eqb hyp' fact then Some formula_false else None *)
      (* | @formula_secLeak _ σ t => match fact with *)
      (*                             | @formula_relop _ σ' rop t1 t2 => *)
      (*                                 match rop with *)
      (*                                 | bop.eq => fun t1' t2' => *)
      (*                                               match eq_dec σ σ' with *)
      (*                                               | left Heqσ => *)
      (*                                                   let t' := eq_rect σ (Term _) t σ' Heqσ in *)
      (*                                                   if Term_eqb t' t1' || Term_eqb t' t2' *)
      (*                                                   then Some (formula_propeq t1' t2') *)
      (*                                                   else None *)
      (*                                               | right _ => None *)
      (*                                               end *)
      (*                                 | _ => fun _ _ => None *)
      (*                                 end t1 t2 *)
      (*                             | _ => None *)
      (*                             end *)
```

## theories/Symbolic/Solver.v (orig L5042-L5060) A1 commented-out code

```coq
            (* eapply option.wlp_some. *)
        (* destruct rop; try now eapply option.wlp_none. *)
        (* destruct fact; try now eapply option.wlp_none. *)
        (* destruct eq_dec; try now eapply option.wlp_none. subst. cbn. *)
        (* destruct (Term_eqb_spec t t1); *)
        (*   destruct (Term_eqb_spec t t2); cbn; *)
        (*   try now eapply option.wlp_none. *)
        (* all: eapply option.wlp_some. *)
        (* all: constructor. *)
        (* all: intros ι Hwco _; cbn. *)
        (* all: clear H. *)
        (* all: unfold instpred_formula_relop, instpred_formula_secLeak, instpred_formula_propeq. *)
        (* all: subst. *)
        (* all: intros Heq. all: split; intros H. *)
        (* all: try (cbn; destruct inst, inst; cbn in *; try contradiction; by subst). *)
        (* - reflexivity. *)
        (* - cbn in *. destruct inst; cbn in *; try contradiction. auto. *)
        (* - rewrite H. destruct inst, inst; cbn in *; try contradiction. auto. inversion H. *)
        (* - rewrite H. destruct inst, inst; cbn in *; try contradiction. auto. inversion H. *)
```

## theories/Symbolic/Solver.v (orig L5065-L5068) A1 commented-out code

```coq
      (* - iIntros "#Hfact'". *)
      (*   iDestruct (repₚ_antisym_left with "Hfact Hfact'") as "%Heq". *)
      (*   discriminate. *)
      (* - iIntros ([]). *)
```

## theories/Symbolic/Solver.v (orig L2262-L2271) A1 extra commented-out lemma attempt (contained a Search)

```coq
            (* assert (forall t, ty.valToRelVal (σ := ty.union _) v = ty.unionv_fold_rel U (existT K0 t) <-> SyncVal (unionv_unfold U v) = ty.liftUnOpRV (λ a : Val (unionk_ty U K0), existT K0 a) t). *)
            (* { split; intros H. *)
            (*   + apply (f_equal (ty.unionv_unfold_rel U)) in H. *)
            (*     by rewrite ty.unionv_unfold_fold_rel in H. *)
            (*   + Search SyncVal ty.liftUnOpRV. *)
            (*     apply symmetry in H. *)
            (*     apply ty.liftUnOpRVSyncVal in H. *)
            (*     destruct H as (v' & -> & eqv). *)
            (*     cbn. rewrite eqv. by rewrite unionv_fold_unfold. *)
            (* } *)
```

## theories/Symbolic/Solver.v (orig L1240-L1245) A3 unused definition

```coq
      Lemma eq_term_relval_eq {w1 : World} {σ : Ty} {v : Val σ} {rv : RelVal σ} :
        eqₚ (w := w1) (term_val σ v) (term_relval σ rv) ⊣⊢ ⌜ ty.valToRelVal v = rv ⌝.
      Proof.
        unfold eqₚ. crushPredEntails3.
      Qed.

```

## theories/Symbolic/Solver.v (orig L1417-L1427) A3 unused definition

```coq
      Lemma simplify_eq_binop_default_spec' [σ1 σ2 σ] (op : BinOp σ1 σ2 σ)
        (t1 : Term w σ1) (t2 : Term w σ2) (t : Term w σ) :
        secLeakT (term_binop op t1 t2) ->
        secLeakT t ->
        instpred (simplify_eq_binop_default (fun {σ} t1 t2 => dlist_eq t1 t2) op t1 t2 t) ⊣⊢
        eqₚ (term_binop op t1 t2) t.
      Proof.
        rewrite instpred_dlist_singleton.
        apply instpred_formula_relop_secLeak_eq.
      Qed.

```

## theories/Symbolic/Solver.v (orig L1437-L1447) A3 unused definition

```coq
      Lemma simplify_eq_unop_default_spec' [σ1 σ] (op : UnOp σ1 σ)
        (t1 : Term w σ1) (t : Term w σ) :
        secLeakT (term_unop op t1) ->
        secLeakT t ->
        instpred (simplify_eq_unop_default (fun {σ} t1 t2 => dlist_eq t1 t2) op t1 t) ⊣⊢
        eqₚ (term_unop op t1) t.
      Proof.
        rewrite instpred_dlist_singleton.
        apply instpred_formula_relop_secLeak_eq.
      Qed.

```

## theories/Symbolic/Solver.v (orig L1564-L1579) A3 unused definition

```coq
      Local Ltac rv_crush2 :=
        repeat (first [ match goal with
                        | H : _ /\ _ |- _ => destruct H
                        | |- _ /\ _ => split
                        | H : (_ , _) = (_ , _) |- _ => injection H as ? ?
                        | |- (_ , _) = (_ , _) => f_equal
                        | H : @eq (ty.RV _) _ _ |- _ => ty.rv_split
                        | |- @eq (ty.RV _) _ _ => ty.rv_split
                        | H : @eq (@RelVal _ _ _) _ _ |- _ => ty.rv_split
                        | |- @eq (@RelVal _ _ _) _ _ => ty.rv_split
                        | |- context[eq_dec _ _] => destruct eq_dec
                        | H : context[eq_dec _ _] |- _ => destruct eq_dec
                        end
                      | progress (cbn in *; subst) ]);
        try discriminate; try reflexivity; try lia; try congruence.

```

## theories/Symbolic/Solver.v A4: S2 block comment, original (measurements trimmed from the CHOICE paragraph)

```coq
    (* ---- PLAN-bv-arith-solver S2: solve a bv propeq for one unit variable ----
       Same linear view of `t1 - t2`.  Among the atoms that are a bare variable
       with coefficient +-1 and occur in no other atom, pick one and emit
       `x = -k * rest`, so unification eliminates that variable whatever the
       equation's orientation.  It replaced the pattern rule try_isolate_inner
       (`x + s = y` only; removed 2026-11-09, .claude/archive/
       old-bvadd-rules-2026-11-09.md).  Why the variable must be solved for at
       all: try_unify_eq eliminates only a BARE `var = term`, and in an ASSERT
       the variable to eliminate is the angelic one a consume introduced, not
       the state's universal one (postprocess cannot invert a term).
       CHOICE (pick_pref, PLAN-rsa O5): only a variable with NO publicness
       fact (secLeakT false), the innermost (smallest ctx.in_at) of those; if
       every candidate is public, the innermost candidate anyway (FALLBACK,
       2026-11-09, PLAN-bv-arith-solver O6: declining left RsaMontymulOuter's
       mmq-block entry `n = L4 + R` with the angelic R already public, since
       mmq_inv states `secLeakvar "R"` first; the removed try_isolate_inner had
       isolated R there) -- a public candidate is also preferred when its
       rest is variable-free: `x = constant` is a pin, not an
       elimination in terms of other variables, and it is pure gain (RsaCcopy's
       loop exit `5 - c + nl + s = 4 + nl + s`, c public: declined, `c = 1`
       reached the closer unsolved and cost ~1.5 s per leaf, valid_ccl_loop
       7.5 s -> 19.2 s; 2026-11-09).
       An existential has no facts, so the eliminations O5 is for still
       happen.  Eliminating a PUBLIC variable buys nothing and costs the
       closer: mmq's `R := T - L4`, `k := T - c` left T unsplit by rv_leaf (it
       destructs only variables with a secLeak fact) and turned the bounds
       into wrap-around differences lia cannot close (361 s -> killed at
       750 s).  Soundness only uses membership (pick_pref_in).
       UNGUARDED (D2): propeq is pair equality and the rewrite is an
       equivalence in both runs, secret or not. *)
```

## Solver.v A4: resimp COST paragraph, original lines

```coq
       COST (2026-11-13): re-simplifying at the new world w1 consults its wco
       (rng_table, fetch bounds, secLeakT) and cost LoopI 1.59x, RsaCcopy
       1.65x, RsaMontymul 2.4x.  So a fact is re-simplified against an EMPTY
```

## theories/Symbolic/PartialEvaluation.v (orig L687-L693) A5 commented-out code

```coq
    (* Definition CanonTermRep {σ : Ty} : CanonTerm σ -> Term Σ σ -> Prop := *)
    (*   match σ with *)
    (*   | ty.bvec n => fun ct t => RQuoteValid t ct *)
    (*   | ty.int => fun ct t => RQuoteValid t ct *)
    (*   | _ => fun ct t => ct ≡ t *)
    (*   end. *)

```

## theories/Symbolic/PartialEvaluation.v (orig L762-L784) A5 commented-out code

```coq
    (* Instance proper_CanonTermRep `{TermRing σ} : Proper (base.equiv ==> base.equiv ==> iff) (@CanonTermRep σ). *)
    (* Proof. *)
    (*   intros x1 x2 Hx y1 y2 Hy. *)
    (*   destruct σ; cbn; try now rewrite Hx, Hy; *)
    (*     cbn. *)
    (*   - split; intros Hrqv lo o; specialize (Hrqv lo o); specialize (Hx lo _ eq_refl o _ eq_refl); *)
    (*     destruct (x1 lo o), (x2 lo o), Hx; cbn in *; subst. *)
    (*     + intros -> la. *)
    (*       rewrite <-Hy, <-H1. *)
    (*       now apply Hrqv. *)
    (*     + intros -> la. *)
    (*       rewrite Hy, H1. *)
    (*       now apply Hrqv. *)
    (*   - split; intros Hrqv lo o; specialize (Hrqv lo o); specialize (Hx lo _ eq_refl o _ eq_refl); *)
    (*     destruct (x1 lo o), (x2 lo o), Hx; cbn in *; subst. *)
    (*     + intros -> la. *)
    (*       rewrite <-Hy, <-H1. *)
    (*       now apply Hrqv. *)
    (*     + intros -> la. *)
    (*       rewrite Hy, H1. *)
    (*       now apply Hrqv. *)
    (* Qed. *)

```

## theories/Symbolic/PartialEvaluation.v (orig L785-L792) A5 commented-out code

```coq
    (* Equations(noeqns) peval_append {σ} (t1 t2 : Term Σ (ty.list σ)) : Term Σ (ty.list σ) := *)
    (* | term_val _ v1                 | term_val _ v2 := term_val (ty.list σ) (app v1 v2); *)
    (* (* TODO: recurse over the value instead *) *)
    (* | term_val _ nil                | t2 := t2; *)
    (* | term_val _ (cons v vs)        | t2 := term_binop bop.cons (term_val σ v) (term_binop bop.append (term_val (ty.list σ) vs) t2); *)
    (* | term_binop bop.cons t11 t12 | t2 := term_binop bop.cons t11 (term_binop bop.append t12 t2); *)
    (* | t1                            | t2 := term_binop bop.append t1 t2. *)

```

## theories/Symbolic/PartialEvaluation.v (orig L1581-L1584) A5 commented-out code

```coq
      (* | bop.bvand  => peval_bvand *)
      (* | bop.bvor   => peval_bvor *)
      (* | bop.bvapp  => peval_bvapp *)
      (* | bop.update_vector_subrange s l => peval_update_vector_subrange s l *)
```

## theories/Symbolic/PartialEvaluation.v (orig L1588-L1595) A5 commented-out code

```coq
    (* Lemma peval_append_sound {σ} (t1 t2 : Term Σ (ty.list σ)) : *)
    (*   peval_append t1 t2 ≡ term_binop bop.append t1 t2. *)
    (* Proof. *)
    (*   destruct t1 using Term_list_case; try constructor. *)
    (*   destruct t2 using Term_list_case; *)
    (*     first [constructor | destruct v; constructor]. *)
    (* Qed. *)

```

## theories/Symbolic/PartialEvaluation.v (orig L2310-L2312) A5 commented-out code

```coq
      (* | uop.unsigned                  => peval_unsigned *)
      (* | uop.vector_subrange start len => peval_vector_subrange start len *)
      (* | uop.bvdrop m                  => peval_bvdrop m *)
```

## theories/Symbolic/PartialEvaluation.v (orig L2318-L2332) A5 commented-out code

```coq
    (* Definition CanonTerm_to_Term {σ} : CanonTerm σ -> Term Σ σ := *)
    (*   match σ return CanonTerm σ -> Term Σ σ with *)
    (*   | ty.bvec n => fun ct => *)
    (*                    match ct nil 1%positive with *)
    (*                    | (pexpr , env) => *)
    (*                        evalPolTm (H := TermRing_bv) env (norm_aux 0%Z 1%Z Z.add Z.mul Z.sub Z.opp Zbool.Zeq_bool pexpr) *)
    (*                    end *)
    (*   | ty.int => fun ct => *)
    (*                 match ct nil 1%positive with *)
    (*                 | (pexpr , env) => *)
    (*                     evalPolTm env (norm_aux 0%Z 1%Z Z.add Z.mul Z.sub Z.opp Zbool.Zeq_bool pexpr) *)
    (*                 end *)
    (*   | _σ => fun t => t *)
    (*   end. *)

```

## theories/Symbolic/PartialEvaluation.v (orig L2337-L2342) A5 commented-out code

```coq
    (* Lemma peval_unsigned_bvapp_sound [m1 m2] (t1 : Term Σ (ty.bvec m1)) *)
    (*   (t2 : Term Σ (ty.bvec m2)) : *)
    (*   peval_unsigned_bvapp t1 t2 ≡ term_unsigned (term_bvapp t1 t2). *)
    (* Proof. intros ι; cbn. now rewrite bv.unsigned_app. Qed. *)
    (* #[local] Hint Resolve peval_unsigned_bvapp_sound : core. *)

```

## theories/Symbolic/PartialEvaluation.v (orig L2343-L2346) A5 commented-out code

```coq
    (* Lemma peval_unsigned_sound {m} (t : Term Σ (ty.bvec m)) : *)
    (*   peval_unsigned t ≡ term_unop uop.unsigned t. *)
    (* Proof. funelim (peval_unsigned t); lsolve. Qed. *)

```

## theories/Symbolic/PartialEvaluation.v (orig L2351-L2359) A5 commented-out code

```coq
    (* Lemma peval_vector_subrange_sound' {n} start len {p : IsTrue (start + len <=? n)} *)
    (*   (t : Term Σ (ty.bvec n)) : *)
    (*   peval_vector_subrange start len t ≡ *)
    (*   term_vector_subrange start len t. *)
    (* Proof. *)
    (*   unfold peval_vector_subrange, term_vector_subrange. destruct bv.leview. *)
    (*   now rewrite peval_bvdrop_sound, peval_bvtake_sound. *)
    (* Qed. *)

```

## theories/Symbolic/PartialEvaluation.v (orig L2360-L2369) A5 commented-out code

```coq
    (* Lemma peval_vector_subrange_sound {n} start len {p : IsTrue (start + len <=? n)} *)
    (*   (t : Term Σ (ty.bvec n)) : *)
    (*   peval_vector_subrange start len t ≡ *)
    (*   term_unop (uop.vector_subrange start len) t. *)
    (* Proof. *)
    (*   rewrite peval_vector_subrange_sound'. intros ι; cbn. *)
    (*   unfold term_vector_subrange, bv.vector_subrange. *)
    (*   now destruct bv.leview. *)
    (* Qed. *)

```

## theories/Symbolic/PartialEvaluation.v (orig L2708-L2722) A5 commented-out code

```coq
    (* Lemma peval_sound [σ] (t : Term Σ σ) : *)
    (*   peval t ≡ t. *)
    (* Proof. *)
    (*   induction t; try reflexivity. *)
    (*   - destruct op; try (eapply CanonTermRep_adeq; eapply peval2_sound); *)
    (*     cbn. *)
    (*     all: auto. *)
    (*     now rewrite peval_binop'_sound, IHt1, IHt2. *)
    (*   (* - eapply CanonTermRep_adeq; eapply peval2_sound. *) *)
    (* (*   - eapply CanonTermRep_adeq; eapply peval2_sound. *) *)
    (* (*   - eapply CanonTermRep_adeq; eapply peval2_sound. *) *)
    (* (*   - eapply CanonTermRep_adeq; eapply peval2_sound. *) *)
    (* Qed. *)
    (* #[global] Arguments peval [σ] t : simpl never. *)

```

## theories/Symbolic/Propositions.v (orig L2641-L2641) A6 psafe_safe: stale TODO and commented-out older proof (upstream-era, commit 3280b064; Emiel Q1 2026-11-20)

```coq
    (* TODO: Two false goals admitted, this can be solved either by making safe output True instead of false for failed pattern matching or by somehow leveraging the secLeak check in wmatch *)
```

## theories/Symbolic/Propositions.v (orig L2651-L2658) A6 psafe_safe: stale TODO and commented-out older proof (upstream-era, commit 3280b064; Emiel Q1 2026-11-20)

```coq
      (* 11: constructor; intros ι; *)
      (*   destruct (pattern_match_relval pat (inst s ι)) as [m|] eqn:Hpmv. *)
      (* 11: destruct m as [c ι__pat]; *)
      (*   specialize (H c (wmatch w s pat c) eq_refl); cbn in H. *)
      (* 13: constructor; intros ι; *)
      (*   destruct (pattern_match_relval pat ι.[? x∷σ]) as [m|] eqn:Hpmv. *)
      (* 13: destruct m as [c ι__pat]; *)
      (*   specialize (H c (wmatchvar w xIn pat c) eq_refl); cbn in H. *)
```

## theories/Symbolic/Propositions.v (orig L2734-L2854) A6 psafe_safe: stale TODO and commented-out older proof (upstream-era, commit 3280b064; Emiel Q1 2026-11-20)

```coq
      (* - assert (instprop (wco (wmatch w s pat c)) (ι ►► ι__pat)). *)
      (*   { cbn. split. *)
      (*     + change (instprop_ctx ?z ?ι) with (instprop z ι). *)
      (*       rewrite instprop_subst inst_sub_cat_left. *)
      (*       intuition. *)
      (*       rewrite inst_subst inst_sub_cat_left. *)
      (*       destruct inst; cbn in *; auto. *)
      (*       congruence. *)
      (*     + rewrite inst_subst inst_sub_cat_left. *)
      (*       rewrite inst_pattern_match_term_reverse inst_sub_cat_right. *)
      (*       apply (f_equal (option.map (pattern_match_relval_reverse' pat))) in Hpmv. *)
      (*       rewrite pattern_match_relval_inverse_left in Hpmv. *)
      (*       change (option.map (pattern_match_relval_reverse' pat) (Some (existT c ι__pat))) with (Some (pattern_match_relval_reverse pat c ι__pat)) in Hpmv. *)
      (*       destruct inst; cbn in *; inversion Hpmv. *)
      (*       cbn. auto. *)
      (*   } *)
      (*   apply H; first done. *)
      (*   apply H1; try done. *)
      (*   * unfold sub_acc. rewrite sub_comp_id_left. apply inst_sub_cat_left. *)
      (* - unfold assuming; crushPredEntails3. *)
      (*   env.destroy ιpast. *)
      (*   rewrite sub_comp_id_left inst_sub_cat_left in H2; subst. *)
      (*   rewrite inst_subst in H4. *)
      (*   rewrite instprop_subst in H3. *)
      (*   rewrite inst_sub_cat_left in H3,H4. *)
      (*   rewrite inst_pattern_match_term_reverse in H4. *)
      (*   rewrite inst_sub_cat_right in H4. *)
      (*   apply (f_equal (pattern_match_relval pat)) in H4. *)
      (*   rewrite pattern_match_relval_inverse_right in H4. *)
      (*   rewrite Hpmv in H4. destruct ty.unliftNamedEnv; try congruence. *)
      (*   dependent elimination H4; subst. *)
      (*   apply H; last done. *)
      (*   cbn. split. *)
      (*   + now rewrite instprop_subst inst_sub_cat_left. *)
      (*   + rewrite inst_subst inst_sub_cat_left. *)
      (*     rewrite inst_pattern_match_term_reverse inst_sub_cat_right. *)
      (*     apply (f_equal (option.map (pattern_match_relval_reverse' pat))) in Hpmv. *)
      (*     rewrite pattern_match_relval_inverse_left in Hpmv. *)
      (*     rewrite inst_subst inst_sub_cat_left in H5. *)
      (*     destruct inst. *)
      (*     * cbn in *. inversion Hpmv. auto. *)
      (*     * inversion Hpmv. *)
      (* -  admit. *)
      (* - rewrite <-inst_sub_shift. *)
      (*   assert (inst (pattern_match_term_reverse pat c (eq_rect (w - x∷σ ▻▻ PatternCaseCtx c) (fun w => NamedEnv (Term w) (PatternCaseCtx c)) (sub_cat_right (PatternCaseCtx c)) ((w ▻▻ PatternCaseCtx c) - x∷σ)%ctx (eq_sym (ctx.remove_in_cat_left xIn)))) (inst (sub_shift (ctx.in_cat_left (PatternCaseCtx c) xIn)) (ι ►► ι__pat)) = env.lookup (ι ►► ι__pat) (ctx.in_cat_left _ xIn)). *)
      (*   { rewrite inst_pattern_match_term_reverse. *)
      (*     rewrite inst_eq_rect. *)
      (*     rewrite eq_sym_involutive. *)
      (*     rewrite inst_sub_shift. *)
      (*     change (wcat w (PatternCaseCtx c) : LCtx) with (ctx.cat w (PatternCaseCtx c)). *)
      (*     change (fun Σ => Env (fun xt => RelVal (type xt)) Σ) with (@Env (Binding LVar Ty) (fun xt => RelVal (type xt))). *)
      (*     rewrite <-(env.cat_remove_left xIn ι ι__pat). *)
      (*     rewrite inst_sub_cat_right. *)
      (*     rewrite env.lookup_cat_left. *)
      (*     apply (f_equal (option.map (pattern_match_relval_reverse' pat))) in Hpmv. *)
      (*     rewrite pattern_match_relval_inverse_left in Hpmv. *)
      (*     destruct ι.[? x∷σ]; by inversion Hpmv. *)
      (*   } *)
      (*   assert (instprop (wco (wmatchvar w xIn pat c)) (inst (sub_shift (ctx.in_cat_left (PatternCaseCtx c) xIn)) (ι ►► ι__pat))). *)
      (*   { rewrite !instprop_subst. *)
      (*     rewrite inst_sub_single_shift; last done. *)
      (*     now rewrite inst_sub_cat_left. *)
      (*   } *)
      (*   apply H; first done. *)
      (*   apply H1; last done. *)
      (*   cbn. *)
      (*   rewrite inst_subst. *)
      (*   rewrite inst_sub_single_shift; last done. *)
      (*   now rewrite inst_sub_cat_left. *)
      (* - unfold assuming. crushPredEntails3. *)
      (*   rewrite inst_subst in H2. *)
      (*   pose proof (f_equal (fun ι => env.lookup ι xIn) H2) as Hlkp. *)
      (*   rewrite inst_sub_single2 -inst_lookup env.lookup_tabulate in Hlkp. *)
      (*   cbn in Hlkp. *)
      (*   rewrite env.lookup_insert inst_pattern_match_term_reverse in Hlkp. *)
      (*   apply (f_equal (pattern_match_relval pat)) in Hlkp. *)
      (*   rewrite pattern_match_relval_inverse_right Hpmv in Hlkp. *)
      (*   destruct (ty.unliftNamedEnv (inst (wmatchvar_patternvars a) ιpast)) as [|] eqn:Hl; rewrite Hl in Hlkp; inversion Hlkp. *)
      (*   dependent elimination Hlkp. *)
      (*   set (ι__pat := inst (wmatchvar_patternvars a) ιpast). *)
      (*   assert (eq_rect ((w ▻▻ PatternCaseCtx a) - x∷σ)%ctx (λ Σ : LCtx, Valuation Σ) (env.remove (x∷σ) (ι ►► ι__pat) (ctx.in_cat_left (PatternCaseCtx a) xIn)) (w - x∷σ ▻▻ PatternCaseCtx a) (ctx.remove_in_cat_left xIn) = env.remove (x∷σ) ι xIn ►► ι__pat) as Hremcat. *)
      (*   { change (wcat w (PatternCaseCtx a) : LCtx) with (ctx.cat w (PatternCaseCtx a)). *)
      (*     change (fun Σ => Env (fun xt => RelVal (type xt)) Σ) with (@Env (Binding LVar Ty) (fun xt => RelVal (type xt))). *)
      (*     now rewrite <-(env.cat_remove_left xIn ι ι__pat). *)
      (*   } *)
      (*   assert (inst (sub_cat_right (PatternCaseCtx a)) (eq_rect ((w ▻▻ PatternCaseCtx a) - x∷σ)%ctx (λ Σ : LCtx, Valuation Σ) (inst (sub_shift (ctx.in_cat_left (PatternCaseCtx a) xIn)) (ι ►► ι__pat)) (w - x∷σ ▻▻ PatternCaseCtx a) (ctx.remove_in_cat_left xIn)) = ι__pat). *)
      (*   { rewrite inst_sub_shift. *)
      (*     rewrite Hremcat. *)
      (*     now rewrite inst_sub_cat_right. *)
      (*   } *)
      (*   apply (f_equal (option.map (pattern_match_relval_reverse' pat))) in Hpmv. *)
      (*   rewrite pattern_match_relval_inverse_left in Hpmv. *)
      (*   assert (inst (pattern_match_term_reverse pat a (eq_rect (w - x∷σ ▻▻ PatternCaseCtx a) (fun w => NamedEnv (Term w) (PatternCaseCtx a)) (sub_cat_right (PatternCaseCtx a)) ((w ▻▻ PatternCaseCtx a) - x∷σ)%ctx (eq_sym (ctx.remove_in_cat_left xIn)))) (inst (sub_shift (ctx.in_cat_left (PatternCaseCtx a) xIn)) (ι ►► ι__pat)) = ι.[? x∷σ]). *)
      (*   { rewrite inst_pattern_match_term_reverse. *)
      (*     rewrite inst_eq_rect. *)
      (*     rewrite eq_sym_involutive. *)
      (*     rewrite H4. *)
      (*     destruct ι.[? x∷σ]; by inversion Hpmv. *)
      (*   } *)
      (*   assert (instprop (wco (wmatchvar w xIn pat a)) (inst (sub_shift (ctx.in_cat_left (PatternCaseCtx a) xIn)) (ι ►► ι__pat))). *)
      (*   { rewrite !instprop_subst. *)
      (*     rewrite inst_sub_single_shift. *)
      (*     + now rewrite inst_sub_cat_left. *)
      (*     + now rewrite env.lookup_cat_left. *)
      (*   } *)
      (*   apply H; first done. *)
      (*   replace ιpast with (env.remove (x∷σ) (ι ►► ι__pat) (ctx.in_cat_left (PatternCaseCtx a) xIn)); first done. *)
      (*   rewrite env.remove_cat_left. *)
      (*   rewrite <-H2. *)
      (*   rewrite inst_sub_cat_left_drop. *)
      (*   rewrite env.remove_drop. *)
      (*   rewrite inst_sub_single2. *)
      (*   rewrite env.remove_insert. *)
      (*   unfold ι__pat. *)
      (*   unfold wmatchvar_patternvars. *)
      (*   rewrite inst_eq_rect. *)
      (*   rewrite eq_sym_involutive. *)
      (*   rewrite inst_sub_cat_right_take. *)
      (*   rewrite env.drop_take. *)
      (*   now rewrite eq_rect_sym1. *)
      (* - admit. *)
```

## case_study/RiscvPmp/CFGVer/Verifier.v A7: AnnotLemmaInvocation spike comment (stale: 'heavy branch does not build') (original)

```coq
(* PHASE 4 SPIKE (branch issue/annot-havoc-spike): this case is now
             REAL on the symbolic side only.  It was an `error` stub whose
             comment recorded the exact body to write, which is what is
             written here — LEnv QUALIFIED, because MakeExecutor does not
             re-export its Specification argument (Spec.v:720/723) and a bare
             `LEnv` fails under `make` while rocq_compile_file's dune fallback
             accepts it.  `es` lives at the empty program context, so the
             store passed to seval_exps is `[env]`.

             *** THE TWO SIDES ARE DELIBERATELY OUT OF SYNC ON THIS BRANCH. ***
             VerifierRel.v's cexec_ghost still returns `pure tt` and
             Adequacy.v still rewrites with cexec_ghosts_pure, so the HEAVY
             branch (SpecIris → … → Results) does NOT build here.  That is
             intentional and bounded: the spike measures whether a havoc at a
             loop head resets br_divrem's 10.5x/trip term growth, and a dump
             needs no VC proof, no refinement and no adequacy — only the light
             branch (Spec → Verifier → Tables → Contracts → GenSegment →
             Example files).  Making the concrete side real without the soundness
             work is the mistake that produced the 2026-08-21 Adequacy blocker
             (a symbolic `error` refines anything; `pure tt` does not).  If
             this spike pays off, Phase 4 proper resyncs both sides:
             cexec_ghost calls CHeapSpec.call_lemma, rexec_ghost uses the
             ready-made refine_compat_call_lemma (Refinement/Monads.v:1875),
             and cexec_ghosts_pure is DELETED in favour of an inductive
             sound_cexec_ghosts built from call_lemma_sound
             (MicroSail/ShallowSoundness.v:91) + lemSemCFGVerif
             (SpecIris.v:364), following iris_rule_stm_lemmak's three-line
             discharge (BinaryInstance.v:196). *)
```

## case_study/RiscvPmp/CFGVer/Verifier.v A7: deleted-entry-points history (original)

```coq
(* THE STANDALONE BLOCK ENTRY POINTS USED TO LIVE HERE AND ARE DELETED --
       sexec_triple_addr_bt / scfg_verification_condition_bt, and (2026-09-23,
       PLAN-contract-ast Phase 5) sexec_blocks, sexec_triple_addr_blk / _blks
       and scfg_verification_condition_blk / _blks.  They existed only to
       thread blocks into the executor separately -- first as their own table,
       then as arguments to a parallel triple.  With the contract in the
       AnnotInstr payload the ORDINARY sexec_triple_addr already carries
       blocks: they ride in `tbl` like any other part of an instruction.  So
       no second VC entry point, and no second triple-level refinement, is
       needed at all.  Their three spikes (ZZBlkSpike / ZZBlkChain / ZZBlkMid)
       went with them; the falsification arm worth keeping was ported to
       Example/ZZBlkReject.v, which runs it through `cfg_vc`. *)
```

## case_study/RiscvPmp/CFGVer/Verifier.v A7: BlkAnnot header (SBlk/sblk_place/blk_off history) (original)

```coq
(* A BLOCK ANNOTATION: a contract, plus where execution resumes.

   This replaced `SBlk` on 2026-09-22 (PLAN-contract-ast Phase 4).  SBlk was
   CFGVerifierContract's data minus cfg_instrs and cfg_init_addr, cloned here
   ONLY because the record could not be referenced from this file -- it carried
   `list AnnotInstr`, so contract and annotation were mutually recursive.  With
   cfg_instrs a `list AST` the record is well-founded and now lives just above,
   so the clone is gone and a block carries the real thing.

   `sblk_place` is NOT carried over: it was dead (its only occurrences were its
   own declaration and three comment lines in Adequacy.v).  `cfg_placement` of
   the contract does that job.

   There is no resume offset any more (`blk_off`, removed 2026-09-25 by
   PLAN-exit-targets.md): a contract has exactly ONE exit, `cfg_exit`, and a
   block resumes there -- at the exit term instantiated by the valuation chosen
   when the block's precondition was consumed (sexec_block).  This is
   PLAN-contract-ast §2b. *)
```

## case_study/RiscvPmp/CFGVer/Verifier.v A7: exec_instruction_prologue np rationale (dates, measurements) (original)

```coq
       WHY np is a PARAMETER and not `asn.exist "an" ...` (which is what this
       was until 2026-07-31): the prologue is PRODUCED (sexec_instruction
       below), so an existential here becomes a fresh DEMONIC variable in wctx
       on EVERY step, and demonic variables are never unified away, so |wctx|
       grows linearly in steps.  Keeping it flat is worth doing on its own
       merits, but do NOT read this as the cost driver of loop examples: with
       both this and `encoded_instr` fixed at source, |wctx| is measured flat
       (a constant 20.6 live variables per node at every trip count) and
       `vm_compute` is STILL an exact quadratic.  The measured law is
       `work ~ (heap size) x (steps + steps^2)`; see PLAN-encoded-instr.md §9.

```

## case_study/RiscvPmp/CFGVer/Adequacy.v A8: duplicate ALIASES comment (second copy) (original)

```coq
        (* the ALIASES, never a spelled-out tuple.  This is now the SIXTH
           signature caught with a literal `list (Term _ ty_xlenbits * AST)` in
           it (five in VerifierRel.v), and every one of them silently failed to
           track BOTH table columns added since — the word column and then
           AnnotInstr.  The type error always surfaces far from the cause. *)

```

## case_study/RiscvPmp/CFGVer/Adequacy.v A8: retraction sentence (original)

```coq
 across it.  §2c nominated a myWP2_loop frame rule as the design's
       load-bearing risk; it is not needed here, and that claim is retracted in
       the plan. *)
```

## case_study/RiscvPmp/CFGVer/Adequacy.v A8: annotsValid history (original)

```coq
   (Until PLAN-loop-rule.md it also banned top-level re-entry blocks; a loop
   is now a contract of its own, proved by the loop rule, so there is nothing
   left to ban.)  A pure Prop
```

## case_study/RiscvPmp/CFGVer/Validity.v A8: history parenthetical (original)

```coq
     list: the VC runs over its erasure `map eraseV LV`.  (Until 2026-09-29
     the witness was an erased `list AnnotInstr` plus a hand-proved
     `annotsValid`; that predicate now only appears on the way OUT, as
     annotsValid_of_V.  Until PLAN-loop-rule.md a third conjunct banned
     top-level re-entry annotations, which no longer exist.) *)
```

## case_study/RiscvPmp/CFGVer/Contracts.v (orig L813-L819) A10 commented with_regidx

```coq
    (* Definition with_regidx {Σ} (r : RegIdx) (P : Reg ty_xlenbits -> Assertion Σ) : Assertion Σ := *)
    (*   match reg_convert r with *)
    (*   | None     => ⊤ *)
    (*   | Some reg => P reg *)
    (*   end. *)

    (* Notation "r '↦ᵣ' v" := (with_regidx r (fun reg => asn.chunk (chunk_ptsreg reg v))) (at level 70) : asn_scope. *)
```
