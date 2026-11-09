# Removed from theories/Symbolic/Solver.v, 2026-11-09 (PLAN-bv-arith-solver O6)

Emiel: "remove the old rules, remove as much bloat as we can". The pattern rules that S1 (lin_decide), S3 (rng_decide) and S2 (lin_isolate + pick_pref) replace: try_bvadd_cancel (relop eq/neq), try_bvadd_cancel_propeq, try_isolate_inner (S2's fallback, which isolated a PUBLIC variable pick_pref had declined), with every helper only they used. Verbatim, line numbers as of a5ff7295. Also removed: the try_lin_isolate wrapper (the propeq arm calls lin_isolate directly) and the fallthroughs in try_lin_cancel / try_lin_propeq (see the git diff).

## Solver.v lines 2946,3026

```coq
    (* ---- eq/neq cancellation of a common summand -------------------------
       peval_bvadd canonicalises a symbolic sum to CONSTANT-HEADED form
       `c ⊕ t` (PartialEvaluation.v:549-552).  So a loop whose exit test is a
       pointer compare over a symbolic base -- `bne a0, a1` with both operands
       base-relative, which is what clang emits for a byte-array walk -- yields
       `formula_relop neq (c1 ⊕ p) (c2 ⊕ p)` at every taken iteration.  Nothing
       decides those, so they accumulate in the path condition and every later
       step pays for them.  Measured on BearSSL check_scalar loop 1: ~3x the
       total VC cost at 32 iterations, and it makes the growth EXPONENT itself
       climb rather than stay fixed.  See CFGVer/PLAN-byte-memory.md §10.

       bv.add is injective in each argument (bv.add_cancel_r), so at the Val
       level `c1 + a = c2 + a  <->  c1 = c2` holds UNCONDITIONALLY -- no no-wrap
       side condition, unlike most bitvector rules.  Both constants are values,
       so the cancelled comparison decides outright and no formula survives.

       TWO RESTRICTIONS, both load-bearing:

       - EQ/NEQ ONLY.  Ordering relops do NOT cancel, because bv addition
         wraps: 0 <=u 0xFFFFFFFF, yet 0+1 >u 0xFFFFFFFF+1.  Hence the explicit
         bop.neq arm below rather than folding this into the catch-all.

       - THE SHARED OPERAND MUST BE KNOWN PUBLIC.  instpred_formula_relop sends
         a NonSyncVal operand to False (Formulas.v:147), so over a SECRET base
         the original formula is False while the cancelled one is decidable and
         may be True; cancelling unguarded would be unsound in a goal position.
         `secLeakT` discharges this from the path condition, and the base of any
         verifiable program is public.  Same reasoning and same guard as the
         `0 <= unsigned rv` note at simplify_relopb above. *)
    (* No [(noeqns)]: the inversion proof below (`bvadd_cancel_pair_spec`)
       goes through `funelim`, which needs the generated `FunctionalElimination`
       instance -- `noeqns` suppresses exactly that, and `funelim` then fails
       with "Could not find an instance for FunctionalElimination t2 ...".
       Manually destructing t1/t2 down to shape instead was tried and works,
       but blows up into an unreadable term (the compiled Equations match
       exposes every other BinOp/Term constructor's impossibility proof
       inline); funelim discharges all of those automatically. *)
    Equations bvadd_cancel_pair {Σ n} (t1 t2 : Term Σ (ty.bvec n))
      : option (Val (ty.bvec n) * Val (ty.bvec n) * Term Σ (ty.bvec n)) :=
      bvadd_cancel_pair (term_binop bop.bvadd (term_val _ v1) s1)
                        (term_binop bop.bvadd (term_val _ v2) s2) :=
        if Term_eqb s1 s2 then Some (v1, v2, s1) else None;
      bvadd_cancel_pair _ _ := None.

    Lemma bvadd_cancel_pair_spec {Σ n} (t1 t2 : Term Σ (ty.bvec n)) v1 v2 s :
      bvadd_cancel_pair t1 t2 = Some (v1, v2, s) ->
      t1 = term_binop bop.bvadd (term_val _ v1) s /\
      t2 = term_binop bop.bvadd (term_val _ v2) s.
    Proof.
      funelim (bvadd_cancel_pair t1 t2); intros Heq; try discriminate.
      destruct (Term_eqb s1 s2) eqn:Heqb; cbn in Heq; try discriminate.
      pose proof (Term_eqb_spec s1 s2) as Hr; rewrite Heqb in Hr; inversion Hr; subst.
      inversion Heq; subst; auto.
    Qed.

    (* [op] is NOT restricted to eq/neq by [σ] alone -- [RelOp (ty.bvec n)]
       also contains the four ordering relops, for which cancellation is
       UNSOUND (bv addition wraps: 0 <=u 0xFFFFFFFF but 0+1 >u 0xFFFFFFFF+1,
       see the comment above).  Pattern-matching on [op] itself, not just on
       [σ], is what makes `try_bvadd_cancel_spec` below actually true for
       every [op] -- without it the statement is provably false at, e.g.,
       [op := bvult]. *)
    Definition try_bvadd_cancel {w : World} {σ} (op : RelOp σ)
      (t1 t2 : STerm σ w) : option (DList w) :=
      match σ return RelOp σ -> STerm σ w -> STerm σ w -> option (DList w) with
      | ty.bvec n =>
          fun op t1 t2 =>
            match op with
            | bop.eq | bop.neq =>
                match bvadd_cancel_pair t1 t2 with
                | Some (v1, v2, s) =>
                    if secLeakT s
                    then Some (if bop.eval_relop_val op v1 v2 then empty else error)
                    else None
                | None => None
                end
            | _ => None
            end
      | _ => fun _ _ _ => None
      end op t1 t2.

```

## Solver.v lines 3820,3912

```coq
    Lemma try_bvadd_cancel_spec {w : World} {σ} (op : RelOp σ)
      (t1 t2 : STerm σ w) (d : DList w) :
      try_bvadd_cancel op t1 t2 = Some d ->
      instpred d ⊣⊢ instpred (formula_relop op t1 t2).
    Proof.
      unfold try_bvadd_cancel.
      destruct σ; cbn; try discriminate.
      (* [op : RelOp (ty.bvec n)] with [n] already fixed -- a genuinely
         dependent case split, unlike `simplify_relop_spec`'s plain
         [destruct op] on a still-generic [σ].  [depelim] (Equations,
         already `Require Import`ed above) handles it; a bare [destruct]
         fails trying to re-generalize [σ] because [bvadd_cancel_pair]
         elsewhere in the goal pins it down. *)
      depelim op; cbn; try discriminate;
        destruct (bvadd_cancel_pair t1 t2) as [[[v1 v2] s]|] eqn:Hpair; cbn; try discriminate;
        destruct (secLeakT s) eqn:Hleak; cbn; try discriminate;
        intros [= <-];
        apply bvadd_cancel_pair_spec in Hpair as [-> ->];
        (* [Hleak : secLeakT s = true] is a bool equation, not the
           coerced-to-Prop [secLeakT s] that `secLeakT_spec` expects --
           `apply secLeakT_spec in Hleak` fails on the mismatch, hence the
           detour through an intermediate [Is_true] proof. *)
        assert (Hpub : secLeakT s) by (rewrite Hleak; exact I);
        apply secLeakT_spec in Hpub; destruct Hpub as [fromEntails0];
        (* [secLeakT_spec]'s conclusion is [instpred (formula_secLeak s)],
           one [instpred]-on-[Formula] dispatch layer above
           [instpred_formula_secLeak s].  That layer is DEFINITIONALLY
           transparent here (`reflexivity` proves the two equal) but a bare
           [cbn]/[unfold instpred_formula_secLeak] does not fire through it
           -- `change ... with ...` (full conversion, not cbn's heuristics)
           does. *)
        change (instpred (formula_secLeak s)) with (instpred_formula_secLeak s) in fromEntails0;
        match goal with |- instpred (if ?b then _ else _) ⊣⊢ _ => destruct b eqn:Hev end;
        (* NOT a bracket: a bracket's slots count the FULL flat goal list at
           that point (here 4 = 2 depelim branches x 2 from this destruct),
           not "2 alternatives for this one destruct" -- that miscount is
           exactly what cost the "expected 8 tactics" error two attempts
           ago. [first] picks whichever alternative applies, per goal,
           independent of how many goals are in flight. *)
        first [rewrite instpred_dlist_empty | rewrite instpred_dlist_error];
        constructor; intros ι Hwco; cbn; unfold instpred_formula_relop;
        specialize (fromEntails0 ι Hwco I);
        (* Peel the SECOND fold: [instpred_formula_secLeak s ι] is still
           folded (specializing substitutes ι but does not itself unfold
           anything) -- until [inst s ι] appears LITERALLY in fromEntails0's
           type, destructing [inst s ι] below has nothing of fromEntails0's
           to substitute into, no matter how the destruct's own goal
           reduces. *)
        change (instpred_formula_secLeak s ι) with (secLeak (inst s ι)) in fromEntails0;
        unfold bop.evalRel; cbn;
        (* [s] is public (secLeakT), so it denotes the SAME value [c] in
           both worlds -- [inst s ι] is [SyncVal c], never [NonSyncVal],
           which is what lets the cancellation go through without any
           NonSyncVal/[secLeak] case split on [v1]/[v2] themselves (see
           `secret-data-walls`: they are already plain [term_val]s, hence
           trivially public).  Again NOT a bracket, for the same reason as
           above (8 goals here, not 2) -- [match goal] reads [l]/[r] off
           whichever hypothesis is actually in front of it, so it works
           uniformly regardless of how many goals are in flight. *)
        (* Under the pair model [s] need not even be public: [bv.add] cancels
           a shared summand on EACH projection separately. *)
        destruct (inst s ι) as [l r] eqn:Hs;
        unfold bop.evalRel, ty.liftBinOp; cbn;
        assert (HcancelL : v1 = v2 <-> bv.add v1 l = bv.add v2 l) by
          (split; [intro; subst; reflexivity | eapply bv.add_cancel_r]);
        assert (HcancelR : v1 = v2 <-> bv.add v1 r = bv.add v2 r) by
          (split; [intro; subst; reflexivity | eapply bv.add_cancel_r]);
        match type of Hev with (if ?E then _ else _) = _ => destruct E as [Heqv|Hne] end;
        cbn in Hev; try discriminate;
        subst; try rewrite <- HcancelL; try rewrite <- HcancelR;
        (* The outer [True]/[False] here (from `instpred_dlist_empty`/
           `_error` above) is [Pred w]'s own `bi_pure`-style embedding, not
           literally Coq's `True`/`False` -- opaque to `cbn`'s unfolding
           heuristics AND to [intuition]'s syntactic atom-matching, even
           though it is fully convertible to plain `True`/`False`
           (confirmed: an isolated opaque-wrapper replica reproduces
           [intuition] getting stuck needing to produce the wrapped [True]
           positively, or to eliminate the wrapped [False], exactly like
           here). [exact I] / [destruct] / [exfalso] all check up to full
           conversion rather than syntax, so they see through it where
           [intuition] alone cannot; [tauto] finishes whatever is left once
           the wrapper is gone. *)
        split; intro HH;
        first
          [ solve [exact I]
          | solve [destruct HH]
          | solve [exfalso; tauto]
          | solve [tauto]
          | solve [exact HH]
          | solve [split; reflexivity]
          | solve [intuition congruence] ].
    Qed.

```

## Solver.v lines 3913,4021

```coq
    (* ---- bvadd cancellation for formula_propeq --------------------------
       The SAME cancellation as `try_bvadd_cancel` above, for the
       PROPOSITIONAL equality constructor -- and, unlike that one, with NO
       [secLeakT] guard, in either direction.

       Why the guard is needed there and not here: [formula_relop]'s
       interpretation (Formulas.v:138) goes through
       [bop.eval_relop_relprop] and maps a [NonSyncVal] result to [False],
       so for a secret shared operand the formula is False no matter what
       the constants are -- which makes the "it holds" direction unsound
       without [secLeakT].  [formula_propeq]'s interpretation is
       [inst t1 ι = inst t2 ι], a STRUCTURAL equality on [RelVal] with no
       such wall, so both directions are unconditional:

         inst s ι = SyncVal c        -> SyncVal (add v1 c) = SyncVal (add v2 c)
                                        <-> v1 = v2                (bv.add_cancel_r)
         inst s ι = NonSyncVal l r   -> NonSyncVal (add v1 l) (add v1 r)
                                      = NonSyncVal (add v2 l) (add v2 r)
                                        <-> v1 = v2   (injectivity, then cancel
                                                       in each component)

       WHY THIS EXISTS AT ALL.  A loop whose exit compares two base-relative
       pointers emits `formula_propeq (bvadd c1 p) (bvadd c2 p)` -- NOT
       [formula_relop bop.eq], which is what `try_bvadd_cancel` is wired
       into (`simplify_relop`, below).  With c1 <> c2 that is impossible, but
       unrefuted it leaves one live dead path per trip and the whole rest of
       the program is re-verified under each: residual goals grow as
       `A_first + A_second * T_first`.  Measured on check_scalar's two-loop
       rig: 92 goals where 29 addresses are touched
       (case_study/RiscvPmp/CFGVer/diagnostics/
        check-scalar-combined-cost-drivers.md, §5.5).

       Note [formula_eq] is NOTATION for [formula_relop bop.eq]
       (Formulas.v:409) -- do not confuse it with [formula_propeq]. *)
    Definition try_bvadd_cancel_propeq {w : World} {σ} (t1 t2 : STerm σ w)
      : option (DList w) :=
      match σ return STerm σ w -> STerm σ w -> option (DList w) with
      | ty.bvec n =>
          fun t1 t2 =>
            match bvadd_cancel_pair t1 t2 with
            | Some (v1, v2, _) =>
                Some (if bop.eval_relop_val bop.eq v1 v2 then empty else error)
            | None => None
            end
      | _ => fun _ _ => None
      end t1 t2.

    Lemma try_bvadd_cancel_propeq_spec {w : World} {σ} (t1 t2 : STerm σ w)
      (d : DList w) :
      try_bvadd_cancel_propeq t1 t2 = Some d ->
      instpred d ⊣⊢ instpred (formula_propeq t1 t2).
    Proof.
      (* [cbn] only in the HYPOTHESIS: cbn on the goal unfolds
         [instpred (formula_propeq _ _)] into [instpred_formula_propeq _ _],
         after which [instpred_formula_propeqₚ] no longer matches (its
         primed twin does -- but keeping the goal folded is simpler). *)
      unfold try_bvadd_cancel_propeq. intros Hc.
      destruct σ; cbn in Hc; try discriminate.
      destruct (bvadd_cancel_pair t1 t2) as [[[v1 v2] s]|] eqn:Hpair;
        try discriminate.
      injection Hc as <-.
      apply bvadd_cancel_pair_spec in Hpair as [-> ->].
      rewrite instpred_formula_propeqₚ.
      (* Read [v1 = v2] / [v1 <> v2] off the boolean test via its reflect
         lemma rather than by syntactically destructing the underlying
         decidable -- the [if] shape that `try_bvadd_cancel_spec` matches on
         is only exposed there by an earlier [depelim op; cbn]. *)
      match goal with |- instpred (if ?b then _ else _) ⊣⊢ _ => destruct b eqn:Hev end;
        pose proof (bop.eval_relop_val_spec bop.eq v1 v2) as Hrefl;
        (* [cbn in Hrefl] FIRST: destructing the goal's boolean already
           exposed it in reduced form ([eq_dec v1 v2 ||| false]), so [Hev]
           and [Hrefl] must be brought to the same normal form before the
           rewrite can see a match. *)
        cbn in Hrefl; rewrite Hev in Hrefl;
        [ rewrite instpred_dlist_empty | rewrite instpred_dlist_error ];
        constructor; intros ι Hwco; cbn;
        unfold bop.evalRel, ty.liftBinOp, ty.liftBinOpRV; cbn;
        (* the ONE case split: sync vs non-sync shared operand.  Both give
           the same answer -- that is the whole point of doing this on
           [formula_propeq], which has no NonSyncVal-to-False wall, rather
           than on [formula_relop]. *)
        destruct (inst s ι) as [l r] eqn:Hs; cbn;
        inversion Hrefl as [Heqv|Hne]; subst;
        split; intro HH;
        first
          [ solve [exact I]
          | solve [destruct HH]
          | solve [reflexivity]
          (* NEITHER [injection] NOR [inversion] here: both dig THROUGH
             [bv.add] into its [bv.truncn (bv.bin _ + bv.bin _)]
             representation, so the equation they hand back is not in
             [bv.add_cancel_r]'s shape and [exact] fails.  [congruence] on
             the constructor arguments -- grabbed from the hypothesis by
             pattern, since the shared operand is bound by the [destruct]
             above and is named differently per branch -- keeps [bv.add]
             folded.  (Verified in preamble mode before touching this file;
             see the rocq-implementation skill.) *)
          | solve [exfalso; apply Hne;
                   match goal with
                   | H : SyncVal ?a = SyncVal ?b |- _ =>
                       assert (Hc : a = b) by congruence;
                       exact (bv.add_cancel_r Hc)
                   | H : NonSyncVal ?a _ = NonSyncVal ?b _ |- _ =>
                       assert (Hc : a = b) by congruence;
                       exact (bv.add_cancel_r Hc)
                   end]
          | solve [assumption] ].
    Qed.

```

## Solver.v lines 4111,4217

```coq
    Lemma secLeakT_inst {w : World} {σ} (a : Term w σ) (ι : Valuation w) :
      Is_true (secLeakT a) -> instprop (wco w) ι -> secLeak (inst a ι).
    Proof.
      intros H Hw. apply secLeakT_spec in H. destruct H as [H].
      specialize (H ι Hw I). cbn in H. exact H.
    Qed.

    (* ---- ISOLATE THE INNERMOST VARIABLE: `x + s = y` ⟶ `x = y + (-1)·s` -----
       (PLAN-rsa.md Phase 1, 2026-10-22.)  try_unify_eq solves only a BARE
       `var = term`, so on `x + s = y` it can only eliminate y.  In an ASSERT
       that is the wrong variable whenever x is an angelic one introduced by a
       consume -- a contract's or a block's logic variables are bound AFTER the
       state they are matched against -- and y a variable of that state: the
       obligation becomes `assert_vareq y (x + s)` on a universally bound y,
       which postprocess cannot discharge (it would have to invert the term),
       while `assert_vareq x (y − s)` is just a witness.  Worked case: a LoopN
       block entered from a callee precondition, `4 + (eX − 4·mw) = 4 + xa`,
       which try_bvadd_cancel_val_propeq weakens to `eX − 4·mw = xa`.

       The solver has no quantifier information, so the INNERMOST variable
       (smallest ctx.in_at) is the proxy for "the existential", which is
       faithful exactly where these equations arise (a consume's evars are
       innermost).  Where it is not (an inner universal against an outer
       existential), neither orientation is dischargeable, so nothing is lost.
       Either orientation states the same equation: this is a completeness
       rule, never a soundness one.

       GUARDED by secLeakT s.  The guard was load-bearing under the tagged
       RelVal (`y − s` with x = SyncVal a, s = NonSyncVal t1 t2 was
       NonSyncVal a a ≠ x); with RelVal a pair the inversion holds per
       projection for ANY s, so the guard is now only a cost filter -- a
       repair candidate, logged in relval-pair-baseline/AUDIT.md.  Fires only when the other side is a bare variable
       y OUTER to x: if y is inner, try_unify_eq already eliminates it. *)
    Equations bvadd_split_var {Σ n} (t : Term Σ (ty.bvec n))
      : option (Term Σ (ty.bvec n) * nat * Term Σ (ty.bvec n)) :=
      bvadd_split_var (term_binop bop.bvadd (@term_var _ x _ xIn) s) :=
        Some (@term_var _ x _ xIn, ctx.in_at xIn, s);
      bvadd_split_var (term_binop bop.bvadd s (@term_var _ x _ xIn)) :=
        Some (@term_var _ x _ xIn, ctx.in_at xIn, s);
      bvadd_split_var _ := None.

    Lemma relval_bvadd_comm {n} (a b : RelVal (ty.bvec n)) :
      bop.evalRel bop.bvadd a b = bop.evalRel bop.bvadd b a.
    Proof.
      unfold bop.evalRel, ty.liftBinOp, ty.liftBinOpRV; cbn.
      destruct a as [a1 a2]; destruct b as [b1 b2]; cbn; f_equal; apply bv.add_comm.
    Qed.

    Lemma bvadd_split_var_inst {Σ n} (t : Term Σ (ty.bvec n)) x i s :
      bvadd_split_var t = Some (x, i, s) ->
      forall ι : Valuation Σ,
        inst t ι = bop.evalRel bop.bvadd (inst x ι) (inst s ι).
    Proof.
      funelim (bvadd_split_var t); intros Heq; try discriminate;
        injection Heq as <- <- <-; intros ι; [reflexivity|..];
        apply relval_bvadd_comm.
    Qed.

    Lemma bv_add_sub_cancel {n} (a c : bv n) : bv.sub (bv.add a c) c = a.
    Proof. unfold bv.sub. rewrite <- bv.add_assoc. rewrite bv.add_negate2. apply bv.add_zero_r. Qed.
    Lemma bv_sub_add_cancel {n} (a c : bv n) : bv.add (bv.sub a c) c = a.
    Proof. unfold bv.sub. rewrite <- bv.add_assoc. rewrite bv.add_negate. apply bv.add_zero_r. Qed.
    (* multiplication by the literal -1 is negation; via the stdlib's almost-ring
       lemmas, since bv has no generically declared `ring` *)
    Lemma bv_mul_m1 {n} (c : bv n) : bv.mul (bv.of_Z (-1)) c = bv.negate c.
    Proof.
      pose proof (Coq.setoid_ring.Ring_theory.Rth_ARth
                    (Coq.setoid_ring.Ring_theory.Eqsth (bv n))
                    (Coq.setoid_ring.Ring_theory.Eq_ext bv.add bv.mul bv.negate)
                    (bv.ring_theory n)) as AR.
      (* `-1` is the numeral Z.neg 1, not syntactically `Z.opp 1` *)
      replace (@bv.of_Z n (-1)) with (bv.negate (@bv.of_Z n 1))
        by (rewrite bv.of_Z_negate; reflexivity).
      rewrite bv.of_Z_one.
      rewrite <- (Coq.setoid_ring.Ring_theory.ARopp_mul_l AR).
      now rewrite bv.mul_one_l.
    Qed.

    (* `x + c = y ⇔ x = y − c` over RelVals, for a SYNCHRONISED c *)
    Lemma relval_isolate {n} (x y : RelVal (ty.bvec n)) (c : bv n) :
      bop.evalRel bop.bvadd x (SyncVal c) = y <->
      x = bop.evalRel bop.bvsub y (SyncVal c).
    Proof.
      unfold bop.evalRel, ty.liftBinOp, ty.liftBinOpRV; cbn.
      destruct x as [a1 a2]; destruct y as [b1 b2]; cbn; split; intro H.
      (* projections, not injection: injection digs through bv.add into its
         bv.truncn representation (see try_bvadd_cancel_val_propeq_spec) *)
      all: pose proof (f_equal ty.projLeftRV H) as HL;
           pose proof (f_equal ty.projRightRV H) as HR;
           cbn in HL, HR; subst; f_equal;
           first [ symmetry; apply bv_add_sub_cancel | apply bv_sub_add_cancel ].
    Qed.

    (* ...in the form the rule EMITS, `y + (-1)·c`: peval's ring normal form
       folds it (`xa + (-1)·(-4·m)` is `xa + 4·m`), whereas `bvsub` is left
       alone by peval and by the closers, so `y − c` survived as a residual
       (measured, 2026-10-22) *)
    Lemma relval_isolate_mul {n} (x y : RelVal (ty.bvec n)) (c : bv n) :
      bop.evalRel bop.bvadd x (SyncVal c) = y <->
      x = bop.evalRel bop.bvadd y
            (bop.evalRel bop.bvmul (SyncVal (bv.of_Z (-1))) (SyncVal c)).
    Proof.
      rewrite (relval_isolate x y c).
      unfold bop.evalRel, ty.liftBinOp, ty.liftBinOpRV; cbn.
      rewrite bv_mul_m1. now destruct y.
    Qed.

```

## Solver.v lines 4221,4331

```coq
    (* one orientation: l = x + s, r a bare variable outer to x *)
    Definition try_isolate_aux {w : World} {n} (l r : Term w (ty.bvec n))
      : option (Term w (ty.bvec n) * Term w (ty.bvec n)) :=
      match bvadd_split_var l, term_var_at r with
      | Some (x, i, s), Some j =>
          if andb (Nat.ltb i j) (secLeakT s)
          then Some (x, term_binop bop.bvadd r
                          (term_binop bop.bvmul (term_val (ty.bvec n) (bv.of_Z (-1))) s))
          else None
      | _, _ => None
      end.

    (* both orientations *)
    Definition try_isolate_pair {w : World} {n} (l r : Term w (ty.bvec n))
      : option (DList w) :=
      match try_isolate_aux l r with
      | Some (x, e) => Some (dlist_propeq x e)
      | None =>
          match try_isolate_aux r l with
          | Some (x, e) => Some (dlist_propeq x e)
          | None => None
          end
      end.

    (* ...also under a SHARED LITERAL, `c + l = c + r`.  That case is the one
       that matters, and it is why this runs BEFORE try_bvadd_cancel_val_propeq
       rather than on its output: solver_generic simplifies and then UNIFIES in
       the same pass, so the weakened `l = r` that rule emits reaches
       try_unify_eq before any later simplify pass could isolate it -- placed
       after it, this rule never fired (measured, 2026-10-22). *)
    Definition try_isolate_inner {w : World} {σ} (t1 t2 : STerm σ w)
      : option (DList w) :=
      match σ return STerm σ w -> STerm σ w -> option (DList w) with
      | ty.bvec n =>
          fun t1 t2 =>
            match try_isolate_pair t1 t2 with
            | Some d => Some d
            | None =>
                match bvadd_split_val t1, bvadd_split_val t2 with
                | Some (v1, s1), Some (v2, s2) =>
                    if bv.eqb v1 v2 then try_isolate_pair s1 s2 else None
                | _, _ => None
                end
            end
      | _ => fun _ _ => None
      end t1 t2.

    Lemma relval_bvadd_cancel_val {n} (v : bv n) (a b : RelVal (ty.bvec n)) :
      bop.evalRel bop.bvadd (SyncVal v) a = bop.evalRel bop.bvadd (SyncVal v) b <->
      a = b.
    Proof.
      split; [|now intros ->].
      unfold bop.evalRel, ty.liftBinOp, ty.liftBinOpRV; cbn.
      destruct a as [a1 a2]; destruct b as [b1 b2]; cbn; intro H;
        pose proof (f_equal ty.projLeftRV H) as HL;
        pose proof (f_equal ty.projRightRV H) as HR;
        cbn in HL, HR; f_equal; eapply bv.add_cancel_l; eassumption.
    Qed.

    Lemma try_isolate_aux_inst {w : World} {n} (l r : Term w (ty.bvec n)) x e
      (ι : Valuation w) :
      try_isolate_aux l r = Some (x, e) -> instprop (wco w) ι ->
      (inst l ι = inst r ι <-> inst x ι = inst e ι).
    Proof.
      unfold try_isolate_aux. intros H Hw.
      destruct (bvadd_split_var l) as [[[x' i] s]|] eqn:Hl; try discriminate.
      destruct (term_var_at r) as [j|]; try discriminate.
      destruct (andb (Nat.ltb i j) (secLeakT s)) eqn:Hg; try discriminate.
      injection H as <- <-.
      apply andb_prop in Hg as [_ Hs].
      pose proof (secLeakT_inst s ι (Is_true_eq_left _ Hs) Hw) as Hsl.
      rewrite (bvadd_split_var_inst _ Hl ι). cbn.
      destruct (inst s ι) as [c c2]; hnf in Hsl; cbn in Hsl; subst c2.
      apply (relval_isolate_mul _ _ c).
    Qed.

    Lemma try_isolate_pair_spec {w : World} {n} (l r : Term w (ty.bvec n)) (d : DList w) :
      try_isolate_pair l r = Some d ->
      instpred d ⊣⊢ instpred (formula_propeq l r).
    Proof.
      unfold try_isolate_pair. intros Hc.
      destruct (try_isolate_aux l r) as [[x e]|] eqn:H1.
      - injection Hc as <-.
        rewrite instpred_dlist_singleton. rewrite !instpred_formula_propeqₚ.
        constructor; intros ι Hwco; cbn.
        symmetry. apply (try_isolate_aux_inst l r ι H1 Hwco).
      - destruct (try_isolate_aux r l) as [[x e]|] eqn:H2; try discriminate.
        injection Hc as <-.
        rewrite instpred_dlist_singleton. rewrite !instpred_formula_propeqₚ.
        constructor; intros ι Hwco; cbn.
        rewrite <- (try_isolate_aux_inst r l ι H2 Hwco).
        split; intros; symmetry; assumption.
    Qed.

    Lemma try_isolate_inner_spec {w : World} {σ} (t1 t2 : STerm σ w) (d : DList w) :
      try_isolate_inner t1 t2 = Some d ->
      instpred d ⊣⊢ instpred (formula_propeq t1 t2).
    Proof.
      unfold try_isolate_inner. intros Hc.
      destruct σ; cbn in Hc; try discriminate.
      destruct (try_isolate_pair t1 t2) as [d'|] eqn:H1.
      - injection Hc as <-. now apply try_isolate_pair_spec.
      - destruct (bvadd_split_val t1) as [[v1 s1]|] eqn:E1; try discriminate.
        destruct (bvadd_split_val t2) as [[v2 s2]|] eqn:E2; try discriminate.
        destruct (bv.eqb_spec v1 v2) as [<-|]; try discriminate.
        apply try_isolate_pair_spec in Hc. rewrite Hc. rewrite !instpred_formula_propeqₚ.
        constructor; intros ι Hwco; cbn.
        rewrite (bvadd_split_val_inst _ E1 ι) (bvadd_split_val_inst _ E2 ι).
        symmetry. apply relval_bvadd_cancel_val.
    Qed.

```


---

## Skill text removed from core-executor-internals/SKILL.md (lines 360-387 and 426-440 as of a5ff7295), verbatim

### Added 2026-10-22: ISOLATE THE INNERMOST VARIABLE (`try_isolate_inner`)

`try_unify_eq` solves only a BARE `var = term`, so on `x + s = y` it can only
eliminate y. In an ASSERT that is the wrong variable when x is an angelic one
a consume introduced (a contract's/block's logic variables are bound AFTER
the state they are matched against) and y a universally bound variable of
that state: `assert_vareq y (x + s)` survives `cfg_postprocess` undischarged
(postprocess would have to invert the term), while `assert_vareq x …` is a
witness. Rule (`formula_propeq` arm): `x + s = y`, also under a shared
literal `c + l = c + r`, x and y variables, x INNERMOST (smaller
`ctx.in_at`), `secLeakT s` ⟶ `x = y + (−1)·s`. A completeness rule (both
orientations state the same equation). The `secLeakT` guard is load-bearing:
RelVal lifting never normalises `NonSyncVal v v` to `SyncVal v`, so
`x + s = y ⇔ x = y − s` is FALSE for a secret s (`relval_isolate`). Two
lessons, each measured by a rule that compiled green and did nothing:
- **It must run BEFORE `try_bvadd_cancel_val_propeq`, not on its output.**
  `solver_generic` simplifies and UNIFIES in the same pass, so the weakened
  equation reaches `try_unify_eq` before any later simplify pass could
  rewrite it.
- **Emit peval's normal form.** `bvsub` survives peval AND the closers
  (`bv_lin` has no case for it) as a residual; `y + (−1)·s` folds
  (`xa + (−1)·(−4·m)` is `xa + 4·m`). `bv_mul_m1` proves `(−1)·c = −c` via the
  stdlib almost-ring lemmas (`Ring_theory.Rth_ARth`/`ARopp_mul_l`) — `bv`
  has no `ring` declared at a generic width.
Diagnosis recipe that found it in seconds: rebuild the world + heap in a
`Prelude` preamble and `Eval vm_compute` `SPureSpec.consume_chunk_angelic`
and `cfg_postprocess` on hand-built `SymProp`s (`demonicv`/`angelicv`/
`@SymProp.assert_vareq Σ x σ _ t amsg.empty k`).

[...]

Four rules exist to copy from: `try_bvadd_cancel` (relop eq/neq, guarded),
`try_bvadd_cancel_propeq` (propeq, unguarded), `try_bvadd_cancel_val_propeq`
(propeq, unguarded, WEAKENS rather than decides), `try_fetch_bound` (relop le,
discharges against `wco`). Ordered by what costs time if you get it wrong.

**`try_bvadd_cancel_val_propeq` is the DUAL of `bvadd_cancel_pair`, and the
distinction is the point.** `bvadd_cancel_pair` recognises a shared TERM
summand with differing LITERALS (`c1 + p` vs `c2 + p`) and DECIDES via
`bop.eval_relop_val`. The mirror — a shared LITERAL with differing TERMS
(`c + x` vs `c + y`, via `bvadd_split_val`, which matches EITHER argument
order) — cannot be decided, but weakening it to `x = y` is what lets
`unify_pathcondition` act: it substitutes a VARIABLE equation, and no such
substitution exists for a `bvadd` of one. Guarded by `Term_eqb s1 s2` so that
syntactically-equal stripped terms fall through to `simplify_propeq`, which
closes them to `empty` outright.
