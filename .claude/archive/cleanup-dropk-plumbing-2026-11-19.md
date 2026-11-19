# Archive: SymProp.dropk + its plumbing + PExt/CExt/SExt (PLAN-cleanup Phase 5 step 2, 2026-11-19)

Removed verbatim from `theories/` on branch issue/cleanup. Origin: PLAN-dropk
(3cdaf029 and follow-ups d39d372e, f34ead2f), the continuation-extensionality
lemmas PExt/CExt/SExt that served the drop. Nothing live used them (checked with
`command grep -rw` before removal). Line numbers are those just before the cut
(after step 1, f50038c7). Single-line bullets are the dropk case of an
induction over `SymProp` (positional).

### theories/Symbolic/Propositions.v L157-172

```coq
    (* dropk: drop a DEAD logical variable.  Unlike assume_vareq it carries NO
       witness term, and `safe` does not guard on one — it simply projects the
       valuation:

         safe (dropk x k) ι  :=  safe k (env.remove (x∷σ) ι xIn)

       Soundness comes for free from the TYPE: `k` lives at `Σ - x∷σ`, so the
       typing performs the occurs-check.  Keeping the witness out of the trusted
       semantics is the whole point — with a witness in the tree the per-step
       refinement obligation is FALSE (the node is vacuous off the fibre); with
       none, the witness lives only in the accessibility, a proof-time object a
       proof may choose per-valuation.  See PLAN-dropk.md §2 and, for the
       refuted alternative, PLAN-lvar-drop-build.md §2bis. *)
    | dropk
        x σ (xIn : x∷σ ∈ Σ)
        (k : SymProp (Σ - x∷σ))
```

### theories/Symbolic/Propositions.v L205-205

```coq
    Global Arguments dropk {_} x {_ _} k.
```

### theories/Symbolic/Propositions.v L381-384

```coq
        (* No guard: the drop simply projects the valuation.  Sound because k's
           TYPE already puts it at Σ - x∷σ. *)
        | @dropk _ x σ xIn k =>
          safe k (env.remove (x∷σ) ι xIn)
```

### theories/Symbolic/Propositions.v L427-428

```coq
        | @dropk _ x σ xIn k =>
          safe_debug k (env.remove (x∷σ) ι xIn)
```

### theories/Symbolic/Propositions.v L470-471

```coq
        | @dropk _ x σ xIn k =>
          @wsafe (wdrop w x) k (env.remove (x∷σ) ι xIn)
```

### theories/Symbolic/Propositions.v L535-535

```coq
      - eauto.
```

### theories/Symbolic/Propositions.v L562-562

```coq
      - eauto.
```

### theories/Symbolic/Propositions.v L822-829

```coq
    #[export] Instance proper_dropk {Σ x σ} (xIn : x∷σ ∈ Σ) :
      Proper (sequiv (Σ - x∷σ) ==> sequiv Σ) (dropk x (xIn := xIn)).
    Proof. unfold sequiv. intros p q pq ι. cbn. apply pq. Qed.

    #[export] Instance proper_dropk_impl {Σ x σ} (xIn : x∷σ ∈ Σ) :
      Proper (simpl (Σ - x∷σ) ==> simpl Σ) (dropk x (xIn := xIn)).
    Proof. unfold simpl. intros p q pq ι. cbn. apply pq. Qed.

```

### theories/Symbolic/Propositions.v L1109-1109

```coq
        | @SymProp.dropk _ x σ xIn k => 1 + size k
```

### theories/Symbolic/Propositions.v L1160-1160

```coq
        | SymProp.dropk _ s            => count_nodes s c
```

### theories/Symbolic/Propositions.v L1284-1290

```coq
    Definition dropk_prune {Σ} {x σ} {xIn : x∷σ ∈ Σ} (k : 𝕊 (Σ - x∷σ)) : 𝕊 Σ :=
      match k with
      | block => block
      | _     => dropk x k
      end.
    Global Arguments dropk_prune {Σ} x {σ xIn} k.

```

### theories/Symbolic/Propositions.v L1319-1320

```coq
      | dropk x k =>
        dropk_prune x (prune k)
```

### theories/Symbolic/Propositions.v L1351-1351

```coq
      - destruct p2; cbn; auto; intuition.
```

### theories/Symbolic/Propositions.v L1375-1375

```coq
      - destruct p2; cbn; auto; intuition.
```

### theories/Symbolic/Propositions.v L1420-1424

```coq
    Lemma prune_dropk_sound {Σ x σ} {xIn : x∷σ ∈ Σ}
      (p : 𝕊 (Σ - x∷σ)) (ι : Valuation Σ) :
      safe (dropk_prune x p) ι <-> safe (dropk x p) ι.
    Proof. destruct p; cbn; auto; intuition. Qed.

```

### theories/Symbolic/Propositions.v L1449-1450

```coq
      - rewrite prune_dropk_sound; cbn.
        now rewrite IHp.
```

### theories/Symbolic/Propositions.v L1533-1533

```coq
        | dropk x p              => plug ec (dropk x (push ectx_refl p))
```

### theories/Symbolic/Propositions.v L1651-1651

```coq
        - apply proper_plug, proper_dropk, IHp.
```

### theories/Symbolic/Propositions.v L1744-1744

```coq
        | dropk x p              => plug ec (dropk x (push uctx_refl p))
```

### theories/Symbolic/Propositions.v L1868-1868

```coq
        - apply proper_plug_impl, proper_dropk_impl, IHp.
```

### theories/Symbolic/Propositions.v L2007-2011

```coq
    (* No term, and no `σ` either — the erased form never uses it. *)
    | edropk
        (x : LVar)
        (n : nat)
        (k : ESymProp)
```

### theories/Symbolic/Propositions.v L2062-2062

```coq
      | edropk x n k => edropk x n (erase_EErrors k)
```

### theories/Symbolic/Propositions.v L2086-2086

```coq
      | @dropk _ x σ xIn k => edropk x (ctx.in_at xIn) (erase_symprop' k)
```

### theories/Symbolic/Propositions.v L2289-2289

```coq
      | @dropk _ x σ xIn k => @dropk _ x σ xIn (fuse_pub k)
```

### theories/Symbolic/Propositions.v L2315-2315

```coq
      - apply IHp.
```

### theories/Symbolic/Propositions.v L2463-2464

```coq
      | edropk x n k =>
          inst_symprop (list_remove ι n) k
```

### theories/Symbolic/Propositions.v L2577-2577

```coq
      - rewrite erase_valuation_remove. apply IHp.
```

### theories/Symbolic/Propositions.v L2693-2699

```coq
       (* `forgetting`, not `assuming`.  The accessibility runs BACKWARDS
          (`wdrop w x ⊒ w`), so this is a pullback along `sub_shift` — total, no
          fibre, hence never vacuous.  That is the entire difference from
          `assume_vareq` above, and it is what makes the per-step refinement
          obligation provable rather than false. *)
       | @dropk _ x σ xIn k =>
           forgetting (w1 := wdrop w x) (@acc_forget w x σ xIn) (psafe (w := wdrop w x) k)
```

### theories/Symbolic/Propositions.v L2727-2738

```coq
      11:    specialize (H (wdrop w x) eq_refl); cbn in H.
      (* dropk is discharged HERE, in its own block, so the goal count for the
         bullets below is unchanged.  `forgetting` is a pullback, so both
         directions are the IH transported along `sub_shift`; the only content
         is that ι∖x satisfies the projected path condition, which is
         `acc_pathcond` on `acc_forget`. *)
      11: { unfold W.forgetting. destruct H as [H].
            pose proof (fun ι (Hpc : instprop (wco w) ι) =>
                          acc_pathcond (@acc_forget w x σ xIn) ι Hpc) as Hfwd.
            cbn in Hfwd. setoid_rewrite inst_sub_shift in Hfwd.
            crushPredEntails3.
            all: rewrite ?inst_sub_shift in H1 |- *; apply H; assumption. }
```

### theories/Symbolic/Worlds.v L115-133

```coq
    (* Change the world by FORGETTING variable [x] rather than unifying it with
       a term.  The path condition is PROJECTED: every conjunct that does not
       mention [x] survives, and `occurs_check` computes exactly that.

       The `None` fallback keeps this TOTAL, which is what lets `safe`/`psafe`
       have a `dropk` case at all — no proof term has to be threaded through the
       SymProp.  Falling back to the empty path condition is CONSERVATIVE: it
       carries fewer assumptions into the continuation, so the continuation's
       proposition is harder to prove, never easier.  In practice the executor
       only emits `dropk` when the occurs-check succeeds, so the fallback is
       dead weight that exists purely for totality. *)
    Definition wdrop (w : World) x {σ} {xIn : (x∷σ ∈ w)%katamaran} : World :=
      {| wctx := (wctx w - x∷σ);
         wco  := match occurs_check xIn (wco w) with
                 | Some pc' => pc'
                 | None     => ctx.nil
                 end |}.
    Global Arguments wdrop w x {σ xIn}.

```

### theories/Symbolic/Worlds.v L407-459

```coq
    (* The BACKWARD accessibility of the variable drop: the smaller world is the
       PAST.  Note the direction — `wdrop w x ⊒ w`, not `w ⊒ wdrop w x` — which
       is what makes `forgetting` along it TOTAL (no fibre, hence no vacuity).
       `Acc` has only two constructors and both named `acc_*` are Definitions
       over `acc_sub`, so this adds no framework shape.

       It needs NO side condition: when the occurs-check succeeds the obligation
       is `occurs_check_sound` then reflexivity, and when it fails `wdrop`'s path
       condition is empty and everything entails it.  (PLAN-dropk.md §2 sketched
       this with an `occurs_check … = Some pc'` argument; making `wdrop` total
       removes it.) *)
    Program Definition acc_forget {w : World} x {σ} {xIn : (x∷σ ∈ w)%katamaran} :
      wdrop w x ⊒ w := @acc_sub (wdrop w x) w (sub_shift xIn) _.
    Next Obligation.
    Proof.
      intros w x σ xIn ι Hι. cbn.
      destruct (occurs_check xIn (wco w)) as [pc'|] eqn:Hoc; cbn.
      - pose proof (occurs_check_sound xIn (wco w)) as HH.
        unfold OccursCheckSoundPoint in HH. rewrite Hoc in HH.
        inversion HH as [? Heq|]. now rewrite <- Heq.
      - exact I.
    Qed.
    Arguments acc_forget {w} x {σ xIn}.

    (* The FORWARD accessibility of the drop, `w ⊒ wdrop w x`.  Unlike
       `acc_forget` it CANNOT be total: the backward direction wants a WEAK path
       condition at the smaller world (empty works) while the forward direction
       wants a STRONG one, and the two coincide only where the occurs-check
       succeeds.  So the occurs-check equation is an explicit argument — the
       executor has it from the dependent match it already performs.  (Do not
       try to fix this by changing `wdrop`'s None fallback; the two directions
       want opposite fallbacks.  See PLAN-dropk.md.)

       Targeting `wdrop w x` rather than `wsubst w x t` is the point: the two
       are only PROPOSITIONALLY equal, and `psafe (dropk …)` is defined at
       `wdrop`, so using `acc_subst_right` here would force a dependent rewrite
       of a World inside `psafe`. *)
    Program Definition acc_drop {w : World} x {σ} {xIn : (x∷σ ∈ w)%katamaran}
        (pc' : PathCondition (wctx w - x∷σ))
        (H : occurs_check xIn (wco w) = Some pc')
        (t : Term (wctx w - x∷σ) σ) : w ⊒ wdrop w x :=
      @acc_sub w (wdrop w x) (sub_single xIn t) _.
    Next Obligation.
    Proof.
      intros w x σ xIn pc' H t ι Hι. cbn in *.
      rewrite H in Hι. cbn in Hι.
      pose proof (occurs_check_sound xIn (wco w)) as HH.
      unfold OccursCheckSoundPoint in HH. rewrite H in HH.
      inversion HH as [? Heq|].
      rewrite Heq. rewrite subst_shift_single. exact Hι.
    Qed.
    Arguments acc_drop {w} x {σ xIn} pc' H t.

```

### theories/Symbolic/Monads.v L799-801

```coq
        (* No formula: the drop imposes no constraint, it only projects δ. *)
        | SymProp.dropk x k =>
            replay k (env.remove (x∷_) δ _)
```

### theories/Symbolic/Monads.v L924-1212

```coq
    (* ================================================================== *)
    (* CONTINUATION EXTENSIONALITY (2026-08-28).                           *)
    (*                                                                    *)
    (* `PExt m` says: m produces the same tree from pointwise-equal        *)
    (* continuations.  With functional extensionality this would be free;  *)
    (* it is proved combinator-by-combinator instead because this project  *)
    (* admits exactly two axioms (Machine.pure_decode, Base.mmioenv), both *)
    (* DOMAIN axioms, and funext is a logical one that could not be        *)
    (* confined -- it would surface in all fourteen end theorems.          *)
    (*                                                                    *)
    (* WHY IT IS NEEDED: the dead-logical-variable drop (PLAN-dropk.md).   *)
    (* A dropk node's forward accessibility carries a WITNESS term, and the *)
    (* soundness proof must move between the witness read off the          *)
    (* valuation (which makes the fibre inhabited, so `assuming` does not   *)
    (* go vacuous) and the fixed witness baked into the tree.  Those two    *)
    (* give pointwise-equal continuations, never syntactically equal ones,  *)
    (* and the executor consumes its continuation as a FUNCTION argument.   *)
    (* See PLAN-dropk.md §16.                                              *)
    (* ================================================================== *)
    Definition PExt {A} {w : World} (m : SPureSpec A w) : Prop :=
      forall (P1 P2 : (□(A -> 𝕊))%modal w),
        (forall w' (th : Acc w w') (a : A w'), P1 w' th a = P2 w' th a) ->
        m P1 = m P2.

    Lemma pext_bind {A B} {w : World} (m : SPureSpec A w)
        (f : (□(A -> SPureSpec B))%modal w) :
      PExt m -> (forall w' (th : Acc w w') (a : A w'), PExt (f w' th a)) ->
      PExt (bind m f).
    Proof.
      intros Hm Hf P1 P2 HP. unfold bind.
      apply Hm. intros w' th a. apply Hf. intros w'' th'' a''. unfold four. apply HP.
    Qed.

    Lemma pext_angelic {w : World} (x : option LVar) (σ : Ty) :
      PExt (angelic x σ (w := w)).
    Proof. intros P1 P2 HP. unfold angelic. cbn. now rewrite HP. Qed.

    Lemma pext_demonic {w : World} (x : option LVar) (σ : Ty) :
      PExt (demonic x σ (w := w)).
    Proof. intros P1 P2 HP. unfold demonic. cbn. now rewrite HP. Qed.

    (* The solver-backed case, and the one that looked hardest.  It is five
       lines: the residual `fun msg' => ...` binder does NOT capture the
       continuation's occurrence, so a plain `rewrite HP` still fires under it. *)
    Lemma pext_assert_pathcondition {w : World} msg (C : PathCondition w) :
      PExt (assert_pathcondition msg C).
    Proof.
      intros P1 P2 HP. unfold assert_pathcondition.
      destruct (combined_solver w C) as [[w1 [ζ C1]]|]; [|reflexivity].
      cbn. f_equal. f_equal. now rewrite HP.
    Qed.

    Lemma pext_assume_pathcondition {w : World} (C : PathCondition w) :
      PExt (assume_pathcondition C).
    Proof.
      intros P1 P2 HP. unfold assume_pathcondition.
      destruct (combined_solver w C) as [[w1 [ζ C1]]|]; cbn; now rewrite ?HP.
    Qed.

    Lemma pext_pure {A} {w : World} (a : A w) : PExt (pure a).
    Proof. intros P1 P2 HP. unfold pure, T. apply HP. Qed.

    Lemma pext_block {A} {w : World} : PExt (block (A := A) (w := w)).
    Proof. intros P1 P2 HP. reflexivity. Qed.

    Lemma pext_error {A} {w : World} (msg : AMessage w) : PExt (error (A := A) msg).
    Proof. intros P1 P2 HP. reflexivity. Qed.

    Lemma pext_angelic_binary {A} {w : World} (m1 m2 : SPureSpec A w) :
      PExt m1 -> PExt m2 -> PExt (angelic_binary m1 m2).
    Proof.
      intros H1 H2 P1 P2 HP. unfold angelic_binary.
      f_equal; [apply H1|apply H2]; exact HP.
    Qed.

    Lemma pext_demonic_binary {A} {w : World} (m1 m2 : SPureSpec A w) :
      PExt m1 -> PExt m2 -> PExt (demonic_binary m1 m2).
    Proof.
      intros H1 H2 P1 P2 HP. unfold demonic_binary.
      f_equal; [apply H1|apply H2]; exact HP.
    Qed.

    Lemma pext_debug {A} {w : World} msg (m : SPureSpec A w) :
      PExt m -> PExt (debug msg m).
    Proof. intros Hm P1 P2 HP. unfold debug. f_equal. now apply Hm. Qed.

    Lemma pext_assert_formula {w : World} msg (fml : Formula w) :
      PExt (assert_formula msg fml).
    Proof. intros P1 P2 HP. unfold assert_formula. now apply pext_assert_pathcondition. Qed.

    Lemma pext_assume_formula {w : World} (fml : Formula w) :
      PExt (assume_formula fml).
    Proof. intros P1 P2 HP. unfold assume_formula. now apply pext_assume_pathcondition. Qed.

    Lemma pext_angelic_list' {A} {w : World} (d : A w) (xs : list (A w)) :
      PExt (angelic_list' d xs).
    Proof.
      revert d. induction xs as [|x xs IH]; intros d; cbn.
      - intros P1 P2 HP. apply HP.
      - apply pext_angelic_binary; [apply pext_pure | apply IH].
    Qed.

    Lemma pext_angelic_list {A} {w : World} msg (xs : list (A w)) :
      PExt (angelic_list msg xs).
    Proof.
      destruct xs as [|x xs]; cbn; [apply pext_error | apply pext_angelic_list'].
    Qed.

    Lemma pext_demonic_list' {A} {w : World} (d : A w) (xs : list (A w)) :
      PExt (demonic_list' d xs).
    Proof.
      revert d. induction xs as [|x xs IH]; intros d; cbn.
      - intros P1 P2 HP. apply HP.
      - apply pext_demonic_binary; [apply pext_pure | apply IH].
    Qed.

    Lemma pext_demonic_list {A} {w : World} (xs : list (A w)) :
      PExt (demonic_list xs).
    Proof.
      destruct xs as [|x xs]; cbn; [apply pext_block | apply pext_demonic_list'].
    Qed.

    Lemma pext_angelic_finite {w : World} F `{finite.Finite F} msg :
      PExt (angelic_finite (w := w) F msg).
    Proof. unfold angelic_finite. apply pext_angelic_list. Qed.

    Lemma pext_demonic_finite {w : World} F `{finite.Finite F} :
      PExt (demonic_finite (w := w) F).
    Proof. unfold demonic_finite. apply pext_demonic_list. Qed.

    Lemma pext_angelic_ctx {N : Set} (nf : N -> LVar) {w : World} (Δ : NCtx N Ty) :
      PExt (angelic_ctx nf (w := w) Δ).
    Proof.
      revert w. induction Δ as [|Δ IH [x σ]]; intros w; cbn.
      - apply pext_pure.
      - apply pext_bind; [apply IH|]. intros w1 th1 tD.
        apply pext_bind; [apply pext_angelic|]. intros w2 th2 ts. apply pext_pure.
    Qed.

    Lemma pext_demonic_ctx {N : Set} (nf : N -> LVar) {w : World} (Δ : NCtx N Ty) :
      PExt (demonic_ctx nf (w := w) Δ).
    Proof.
      revert w. induction Δ as [|Δ IH [x σ]]; intros w; cbn.
      - apply pext_pure.
      - apply pext_bind; [apply IH|]. intros w1 th1 tD.
        apply pext_bind; [apply pext_demonic|]. intros w2 th2 ts. apply pext_pure.
    Qed.

    Lemma pext_assertSecLeak {σ} {w : World} msg (t : WTerm σ w) :
      PExt (assertSecLeak msg t).
    Proof. unfold assertSecLeak. apply pext_assert_formula. Qed.

    Lemma pext_assumeSecLeak {σ} {w : World} (t : WTerm σ w) :
      PExt (assumeSecLeak t).
    Proof. unfold assumeSecLeak. apply pext_assume_formula. Qed.

    Section PExtPatternMatching.
      Context {N : Set} (nf : N -> LVar).

      Lemma pext_demonic_pattern_match' {σ} (pat : Pattern (N:=N) σ)
          {w : World} (t : WTerm σ w) :
        PExt (demonic_pattern_match' nf pat t).
      Proof.
        unfold demonic_pattern_match'.
        apply pext_bind; [apply pext_assertSecLeak|]. intros w1 th1 _.
        apply pext_bind; [apply pext_demonic_finite|]. intros w2 th2 pc.
        apply pext_bind; [apply pext_demonic_ctx|]. intros w3 th3 ts.
        apply pext_bind; [apply pext_assume_formula|]. intros w4 th4 _.
        apply pext_pure.
      Qed.

      Lemma pext_angelic_pattern_match' {σ} (pat : Pattern (N:=N) σ)
          {w : World} msg (t : WTerm σ w) :
        PExt (angelic_pattern_match' nf pat msg t).
      Proof.
        unfold angelic_pattern_match'.
        apply pext_bind; [apply pext_assertSecLeak|]. intros w1 th1 _.
        apply pext_bind; [apply pext_angelic_finite|]. intros w2 th2 pc.
        apply pext_bind; [apply pext_angelic_ctx|]. intros w3 th3 ts.
        apply pext_bind; [apply pext_assert_formula|]. intros w4 th4 _.
        apply pext_pure.
      Qed.

      Lemma pext_demonic_pattern_match {σ} (pat : Pattern (N:=N) σ) :
        forall {w : World} (t : WTerm σ w), PExt (demonic_pattern_match nf pat t).
      Proof.
        induction pat; intros w t; cbn.
        all: try apply pext_demonic_pattern_match'.
        all: try apply pext_pure.
        destruct (term_get_union t) as [[K t']|]; [|apply pext_demonic_pattern_match'].
        apply pext_bind; [apply H|]. intros w1 th1 [pc dpc]. apply pext_pure.
      Qed.

      Lemma pext_angelic_pattern_match {σ} (pat : Pattern (N:=N) σ) :
        forall {w : World} msg (t : WTerm σ w),
          PExt (angelic_pattern_match nf pat msg t).
      Proof.
        induction pat; intros w msg t; cbn.
        all: try apply pext_angelic_pattern_match'.
        all: try apply pext_pure.
        destruct (term_get_union t) as [[K t']|]; [|apply pext_angelic_pattern_match'].
        apply pext_bind; [apply H|]. intros w1 th1 [pc dpc]. apply pext_pure.
      Qed.
    End PExtPatternMatching.

    (* `destruct (env.view E2)` per BRANCH, not as one combined intro pattern:
       once Delta is fixed by the induction the view type has a single
       constructor, so `as [|E2 t2]` is rejected for wrong arity. *)
    Lemma pext_assert_eq_env {w : World} (Δ : Ctx Ty) msg (E1 E2 : Env (Term w) Δ) :
      PExt (assert_eq_env msg E1 E2).
    Proof.
      induction E1 as [|Δ E1 IH σ t].
      - destruct (env.view E2). cbn. apply pext_pure.
      - destruct (env.view E2) as [E2 t2]. cbn.
        apply pext_bind; [apply IH|]. intros w1 th1 _. apply pext_assert_formula.
    Qed.

    Lemma pext_assert_eq_nenv {N} {w : World} (Δ : NCtx N Ty) msg
        (E1 E2 : NamedEnv (Term w) Δ) :
      PExt (assert_eq_nenv msg E1 E2).
    Proof.
      induction E1 as [|Δ E1 IH σ t].
      - destruct (env.view E2). cbn. apply pext_pure.
      - destruct (env.view E2) as [E2 t2]. cbn.
        apply pext_bind; [apply IH|]. intros w1 th1 _. apply pext_assert_formula.
    Qed.

    (* assert_eq_chunk is □-valued, and its target world is IMPLICIT -- write
       `assert_eq_chunk msg c1 c2 th1`, not `... c2 w1 th1`. *)
    Lemma pext_assert_eq_chunk {w0 : World} msg (c1 : Chunk w0) :
      forall (c2 : Chunk w0) {w1 : World} (th1 : Acc w0 w1),
        PExt (assert_eq_chunk msg c1 c2 th1).
    Proof.
      induction c1; intros c2 w1 th1; destruct c2; cbn.
      all: try apply pext_error.
      - destruct (eq_dec p p0); [apply pext_assert_eq_env | apply pext_error].
      - destruct (eq_dec_het r r0); [apply pext_assert_formula | apply pext_error].
      - apply pext_bind; [apply IHc1_1|]. intros w2 th2 _. apply IHc1_2.
      - apply pext_bind; [apply IHc1_1|]. intros w2 th2 _. apply IHc1_2.
    Qed.

    Lemma pext_produce_chunk {w : World} (c : Chunk w) (h : SHeap w) :
      PExt (produce_chunk c h).
    Proof. unfold produce_chunk. apply pext_pure. Qed.

    Lemma pext_consume_chunk {w : World} (c : Chunk w) (h : SHeap w) :
      PExt (consume_chunk c h).
    Proof.
      unfold consume_chunk.
      destruct (try_consume_chunk_exact h (peval_chunk c)) as [h'|]; [apply pext_pure|].
      destruct (try_consume_chunk_precise h (peval_chunk c)) as [[h' Fs]|];
        [|apply pext_error].
      apply pext_bind; [apply pext_assert_pathcondition|].
      intros w1 th1 _. apply pext_pure.
    Qed.

    Lemma pext_consume_chunk_angelic {w : World} (c : Chunk w) (h : SHeap w) :
      PExt (consume_chunk_angelic c h).
    Proof.
      unfold consume_chunk_angelic.
      destruct (try_consume_chunk_exact h (peval_chunk c)) as [h'|]; [apply pext_pure|].
      destruct (try_consume_chunk_precise h (peval_chunk c)) as [[h' Fs]|].
      - apply pext_bind; [apply pext_assert_pathcondition|].
        intros w1 th1 _. apply pext_pure.
      - apply pext_bind; [apply pext_angelic_list|]. intros w1 th1 [c' h''].
        apply pext_bind; [apply pext_assert_eq_chunk|]. intros w2 th2 _. apply pext_pure.
    Qed.

    Lemma pext_read_register {τ} (reg : 𝑹𝑬𝑮 τ) {w : World} (h : SHeap w) :
      PExt (read_register reg h).
    Proof.
      unfold read_register.
      destruct (find_chunk_ptsreg_precise reg h) as [[t' h']|];
        [apply pext_pure|apply pext_error].
    Qed.

    Lemma pext_write_register {τ} (reg : 𝑹𝑬𝑮 τ) {w : World} (t : STerm τ w)
        (h : SHeap w) :
      PExt (write_register reg t h).
    Proof.
      unfold write_register.
      destruct (find_chunk_ptsreg_precise reg h) as [[t' h']|];
        [apply pext_pure|apply pext_error].
    Qed.

    (* NOT covered, deliberately: replay_aux / replay / run.  They sit at the
       top of the VC pipeline, not inside the executor's continuation flow, so
       the drop never needs them.  Add them only if that changes. *)

```

### theories/Symbolic/Monads.v L1715-1978

```coq
    (* ================================================================== *)
    (* CONTINUATION EXTENSIONALITY at heap level -- see SPureSpec.PExt      *)
    (* above for what this is and why it is not just funext.               *)
    (* ================================================================== *)
    Definition CExt {A} {w : World} (m : SHeapSpec A w) : Prop :=
      forall (P1 P2 : (□(A -> SHeap -> 𝕊))%modal w),
        (forall w' (th : Acc w w') (a : A w') (h : SHeap w'),
           P1 w' th a h = P2 w' th a h) ->
        forall h, m P1 h = m P2 h.

    Lemma cext_pure {A} {w : World} (a : A w) : CExt (pure a).
    Proof. intros P1 P2 HP h. unfold pure, T. apply HP. Qed.

    Lemma cext_error {A} {w : World} (msg : (SHeap -> AMessage)%modal w) :
      CExt (A := A) (error msg).
    Proof. intros P1 P2 HP h. reflexivity. Qed.

    Lemma cext_bind {A B} {w : World} (m : SHeapSpec A w)
        (f : (□(A -> SHeapSpec B))%modal w) :
      CExt m -> (forall w' (th : Acc w w') (a : A w'), CExt (f w' th a)) ->
      CExt (bind m f).
    Proof.
      intros Hm Hf P1 P2 HP h. unfold bind.
      apply Hm. intros w' th a h'. apply Hf.
      intros w'' th'' a'' h''. unfold four. apply HP.
    Qed.

    Lemma cext_angelic_binary {A} {w : World} (m1 m2 : SHeapSpec A w) :
      CExt m1 -> CExt m2 -> CExt (angelic_binary m1 m2).
    Proof.
      intros H1 H2 P1 P2 HP h. unfold angelic_binary.
      f_equal; [apply H1|apply H2]; exact HP.
    Qed.

    Lemma cext_demonic_binary {A} {w : World} (m1 m2 : SHeapSpec A w) :
      CExt m1 -> CExt m2 -> CExt (demonic_binary m1 m2).
    Proof.
      intros H1 H2 P1 P2 HP h. unfold demonic_binary.
      f_equal; [apply H1|apply H2]; exact HP.
    Qed.

    Lemma cext_debug {A} {w : World} msg (m : SHeapSpec A w) :
      CExt m -> CExt (debug msg m).
    Proof. intros Hm P1 P2 HP h. unfold debug. f_equal. now apply Hm. Qed.

    Lemma cext_lift_purespec {A} {w : World} (m : SPureSpec A w) :
      SPureSpec.PExt m -> CExt (lift_purespec m).
    Proof.
      intros Hm P1 P2 HP h. unfold lift_purespec.
      apply Hm. intros w' th a. apply HP.
    Qed.

    Lemma cext_angelic {w : World} (x : option LVar) (σ : Ty) :
      CExt (angelic x (w := w) σ).
    Proof. apply cext_lift_purespec, SPureSpec.pext_angelic. Qed.

    Lemma cext_demonic {w : World} (x : option LVar) (σ : Ty) :
      CExt (demonic x (w := w) σ).
    Proof. apply cext_lift_purespec, SPureSpec.pext_demonic. Qed.

    Lemma cext_angelic_ctx {N : Set} (nf : N -> LVar) {w : World} (Δ : NCtx N Ty) :
      CExt (angelic_ctx nf (w := w) Δ).
    Proof. apply cext_lift_purespec, SPureSpec.pext_angelic_ctx. Qed.

    Lemma cext_demonic_ctx {N : Set} (nf : N -> LVar) {w : World} (Δ : NCtx N Ty) :
      CExt (demonic_ctx nf (w := w) Δ).
    Proof. apply cext_lift_purespec, SPureSpec.pext_demonic_ctx. Qed.

    Lemma cext_assume_formula {w : World} (fml : Formula w) :
      CExt (assume_formula fml).
    Proof. apply cext_lift_purespec, SPureSpec.pext_assume_formula. Qed.

    (* assert_formula is NOT a lift_purespec -- it threads the heap into the
       message -- so it goes through pext_assert_formula by hand. *)
    Lemma cext_assert_formula {w : World} msg (C : Formula w) :
      CExt (assert_formula msg C).
    Proof.
      intros P1 P2 HP h. unfold assert_formula.
      apply SPureSpec.pext_assert_formula. intros w1 th1 a. apply HP.
    Qed.

    Lemma cext_produce_chunk {w : World} (c : Chunk w) : CExt (produce_chunk c).
    Proof.
      intros P1 P2 HP h. unfold produce_chunk.
      apply SPureSpec.pext_produce_chunk. intros w1 th1 h'. apply HP.
    Qed.

    Lemma cext_consume_chunk {w : World} (c : Chunk w) : CExt (consume_chunk c).
    Proof.
      intros P1 P2 HP h. unfold consume_chunk.
      apply SPureSpec.pext_consume_chunk. intros w1 th1 h'. apply HP.
    Qed.

    Lemma cext_consume_chunk_angelic {w : World} (c : Chunk w) :
      CExt (consume_chunk_angelic c).
    Proof.
      intros P1 P2 HP h. unfold consume_chunk_angelic.
      apply SPureSpec.pext_consume_chunk_angelic. intros w1 th1 h'. apply HP.
    Qed.

    Lemma cext_read_register {τ} (reg : 𝑹𝑬𝑮 τ) {w : World} :
      CExt (read_register reg (w := w)).
    Proof.
      intros P1 P2 HP h. unfold read_register.
      apply SPureSpec.pext_read_register. intros w1 th1 [t h']. apply HP.
    Qed.

    Lemma cext_write_register {τ} (reg : 𝑹𝑬𝑮 τ) {w : World} (t : WTerm τ w) :
      CExt (write_register reg t).
    Proof.
      intros P1 P2 HP h. unfold write_register.
      apply SPureSpec.pext_write_register. intros w1 th1 [t' h']. apply HP.
    Qed.

    Lemma cext_produce_raw {Sg : LCtx} (asn : Assertion Sg) :
      forall {w : World} (sub : Sub Sg w), CExt (produce_raw asn sub).
    Proof.
      induction asn; intros w sub; cbn.
      - apply cext_assume_formula.
      - apply cext_produce_chunk.
      - apply cext_produce_chunk.
      - apply cext_bind;
          [apply cext_lift_purespec, SPureSpec.pext_demonic_pattern_match|].
        intros w1 th1 [pc dpc]. apply H.
      - apply cext_bind; [apply IHasn1|]. intros w1 th1 _. apply IHasn2.
      - apply cext_demonic_binary; [apply IHasn1|apply IHasn2].
      - apply cext_bind; [apply cext_demonic|]. intros w1 th1 t. apply IHasn.
      - apply cext_debug, cext_pure.
    Qed.

    Lemma cext_produce {Sg : LCtx} (asn : Assertion Sg) :
      forall {w : World} (sub : Sub Sg w), CExt (produce asn sub).
    Proof. intros w sub. apply cext_produce_raw. Qed.

    Lemma cext_assert_ag {w : World} (F : Formula w) : CExt (assert_ag F).
    Proof. apply cext_assert_formula. Qed.

    Lemma cext_rescan_pass {w : World} (evs : EvList w)
        (ag : PathCondition w) :
      CExt (rescan_pass evs ag).
    Proof.
      revert evs. induction ag as [|ag IH F]; intros evs; cbn.
      - apply cext_pure.
      - apply cext_bind; [apply IH|]. intros w1 th1 [p [evs1 ag1]].
        destruct ready.
        + apply cext_bind; [apply cext_assert_ag|]. intros w2 th2 _.
          apply cext_pure.
        + apply cext_pure.
    Qed.

    Lemma cext_rescan_fuel (n : nat) :
      forall {w : World} (evs : EvList w) (ag : PathCondition w),
        CExt (rescan_fuel n evs ag).
    Proof.
      induction n as [|n IH]; intros w evs ag; cbn.
      - apply cext_pure.
      - apply cext_bind; [apply cext_rescan_pass|]. intros w1 th1 [p [evs1 ag1]].
        destruct p; [apply IH|apply cext_pure].
    Qed.

    Lemma cext_rescan {w : World} (evs : EvList w) (ag : PathCondition w) :
      CExt (rescan evs ag).
    Proof. apply cext_rescan_fuel. Qed.

    Lemma cext_assert_all {w : World} (ag : PathCondition w) :
      CExt (assert_all ag).
    Proof.
      induction ag as [|ag IH F]; cbn.
      - apply cext_pure.
      - apply cext_bind; [apply IH|]. intros w1 th1 _. apply cext_assert_ag.
    Qed.

    Lemma cext_flush {w : World} (evs : EvList w) (ag : PathCondition w) :
      CExt (flush evs ag).
    Proof.
      unfold flush. apply cext_bind; [apply cext_rescan|].
      intros w1 th1 [evs1 ag1]. apply cext_assert_all.
    Qed.

    Lemma cext_pin_pass {Sg : LCtx} (Fs : list (Formula Sg)) :
      forall {w : World} (sub : Sub Sg w) (evs : EvList w) (ag : PathCondition w) (p : bool),
        CExt (pin_pass Fs sub evs ag p).
    Proof.
      induction Fs as [|F Fs IH]; intros w sub evs ag p; cbn.
      - apply cext_pure.
      - destruct is_pin; [|apply IH].
        apply cext_bind; [apply cext_assert_ag|]. intros w1 th1 _. apply IH.
    Qed.

    Lemma cext_pins_first {Sg : LCtx} (asn : Assertion Sg) {w : World}
        (sub : Sub Sg w) (evs : EvList w) (ag : PathCondition w) (p : bool) :
      CExt (pins_first asn sub evs ag p).
    Proof.
      unfold pins_first. apply cext_bind; [apply cext_pin_pass|].
      intros w1 th1 [p1 [evs1 ag1]]. destruct p1; [apply cext_rescan|apply cext_pure].
    Qed.

    Lemma cext_consume' {Sg : LCtx} (asn : Assertion Sg) :
      forall {w : World} (sub : Sub Sg w) (evs : EvList w) (ag : PathCondition w),
        CExt (consume' asn sub evs ag).
    Proof.
      induction asn; intros w sub evs ag; cbn.
      - destruct ready; [|apply cext_pure].
        apply cext_bind; [apply cext_assert_ag|]. intros w1 th1 _.
        destruct is_pin; [apply cext_rescan|apply cext_pure].
      - apply cext_bind; [apply cext_consume_chunk_angelic|]. intros w1 th1 _.
        apply cext_rescan.
      - apply cext_bind; [apply cext_consume_chunk_angelic|]. intros w1 th1 _.
        apply cext_rescan.
      - apply cext_bind;
          [apply cext_lift_purespec, SPureSpec.pext_angelic_pattern_match|].
        intros w1 th1 [pc dpc].
        apply cext_bind; [apply cext_pins_first|]. intros w2 th2 [evs2 ag2].
        apply H.
      - apply cext_bind; [apply IHasn1|]. intros w1 th1 [evs1 ag1]. apply IHasn2.
      - apply cext_angelic_binary.
        + apply cext_bind; [apply cext_pins_first|]. intros w1 th1 [evs1 ag1]. apply IHasn1.
        + apply cext_bind; [apply cext_pins_first|]. intros w1 th1 [evs1 ag1]. apply IHasn2.
      - apply cext_bind; [apply cext_angelic|]. intros w1 th1 t.
        apply cext_bind; [apply cext_pins_first|]. intros w2 th2 [evs2 ag2]. apply IHasn.
      - apply cext_debug, cext_pure.
    Qed.

    Lemma cext_consume_ev {Sg : LCtx} (asn : Assertion Sg) {w : World}
        (evs : EvList w) (sub : Sub Sg w) :
      CExt (consume_ev asn evs sub).
    Proof.
      unfold consume_ev. apply cext_bind; [apply cext_pins_first|].
      intros w0 th0 [evs0 ag0].
      apply cext_bind; [apply cext_consume'|].
      intros w1 th1 [evs1 ag1]. apply cext_flush.
    Qed.

    Lemma cext_consume {Sg : LCtx} (asn : Assertion Sg) :
      forall {w : World} (sub : Sub Sg w), CExt (consume asn sub).
    Proof. intros w sub. apply cext_consume_ev. Qed.

    Lemma cext_call_contract {Δ τ} (c : SepContract Δ τ) {w : World}
        (args : SStore Δ w) :
      CExt (call_contract c args).
    Proof.
      destruct c; cbn.
      apply cext_bind; [apply cext_lift_purespec, SPureSpec.pext_angelic_ctx|].
      intros w1 th1 evars.
      apply cext_bind; [apply cext_lift_purespec, SPureSpec.pext_assert_eq_nenv|].
      intros w2 th2 _.
      apply cext_bind; [apply cext_consume_ev|]. intros w3 th3 _.
      apply cext_bind; [apply cext_demonic|]. intros w4 th4 res.
      apply cext_bind; [apply cext_produce|]. intros w5 th5 _.
      apply cext_pure.
    Qed.

    Lemma cext_call_lemma {Δ} (lem : Lemma Δ) {w : World} (args : SStore Δ w) :
      CExt (call_lemma lem args).
    Proof.
      destruct lem; cbn.
      apply cext_bind; [apply cext_lift_purespec, SPureSpec.pext_angelic_ctx|].
      intros w1 th1 evars.
      apply cext_bind; [apply cext_lift_purespec, SPureSpec.pext_assert_eq_nenv|].
      intros w2 th2 _.
      apply cext_bind; [apply cext_consume_ev|]. intros w3 th3 _.
      apply cext_produce.
    Qed.

```

### theories/Shallow/Monads.v L496-498

```coq
        (* No formula: the drop imposes no constraint, it only projects. *)
        | @SymProp.dropk _ x σ xIn k =>
            replay k (env.remove (x ∷ σ) ι xIn)
```

### theories/Shallow/Monads.v L1043-1043

```coq
      - apply IHs.
```

### theories/Refinement/Monads.v L1274-1279

```coq
      (* dropk: unlike assume_vareq there is no assume_formula, hence no bind
         and no world hop, so Hι is usable directly (no forgetting_repₚ) and
         there is only the continuation to discharge. *)
      - iApply "IH".
        iApply (repₚ_cong (T1 := Sub Σ) (T2 := Sub (Σ - (x∷σ))) (fun vs => env.remove (x∷σ) vs xIn) (fun vs => env.remove (x∷σ) vs xIn) with "Hι").
        intros. now rewrite <- inst_sub_shift, <- inst_subst, sub_comp_shift.
```

### theories/MicroSail/SymbolicExecutor.v L521-683

```coq
    (* ================================================================== *)
    (* CONTINUATION EXTENSIONALITY at store level.                         *)
    (* See SPureSpec.PExt (theories/Symbolic/Monads.v) for what this is and *)
    (* why it is proved rather than taken from funext.  PLAN-dropk.md §16.  *)
    (* ================================================================== *)
    Definition SExt {Γ1 Γ2 A} {w : World} (m : SStoreSpec Γ1 Γ2 A w) : Prop :=
      forall (P1 P2 : (□(A -> SStore Γ2 -> SHeap -> 𝕊))%modal w),
        (forall w' (th : Acc w w') (a : A w') (d : SStore Γ2 w') (h : SHeap w'),
           P1 w' th a d h = P2 w' th a d h) ->
        forall d h, m P1 d h = m P2 d h.

    Lemma sext_pure {Γ A} {w : World} (a : A w) : SExt (pure (Γ := Γ) a).
    Proof. intros P1 P2 HP d h. unfold pure, T. apply HP. Qed.

    (* `msg` needs its world ANNOTATED or SExt's implicit w cannot be inferred. *)
    Lemma sext_error {Γ1 Γ2 A} {w : World}
        (msg : (SStore Γ1 -> SHeap -> AMessage)%modal w) :
      SExt (error (Γ1:=Γ1) (Γ2:=Γ2) (A:=A) msg).
    Proof. intros P1 P2 HP d h. reflexivity. Qed.

    Lemma sext_block {Γ1 Γ2 A} {w : World} :
      SExt (block (Γ1:=Γ1) (Γ2:=Γ2) (A:=A) (w:=w)).
    Proof. intros P1 P2 HP d h. reflexivity. Qed.

    Lemma sext_bind {Γ1 Γ2 Γ3 A B} {w : World} (m : SStoreSpec Γ1 Γ2 A w)
        (f : (□(A -> SStoreSpec Γ2 Γ3 B))%modal w) :
      SExt m -> (forall w' (th : Acc w w') (a : A w'), SExt (f w' th a)) ->
      SExt (bind m f).
    Proof.
      intros Hm Hf P1 P2 HP d h. unfold bind.
      apply Hm. intros w' th a d' h'.
      apply Hf. intros w'' th'' a'' d'' h''. unfold four. apply HP.
    Qed.

    Lemma sext_angelic_binary {Γ1 Γ2 A} {w : World} (m1 m2 : SStoreSpec Γ1 Γ2 A w) :
      SExt m1 -> SExt m2 -> SExt (angelic_binary m1 m2).
    Proof.
      intros H1 H2 P1 P2 HP d h. unfold angelic_binary.
      f_equal; [apply H1|apply H2]; exact HP.
    Qed.

    Lemma sext_demonic_binary {Γ1 Γ2 A} {w : World} (m1 m2 : SStoreSpec Γ1 Γ2 A w) :
      SExt m1 -> SExt m2 -> SExt (demonic_binary m1 m2).
    Proof.
      intros H1 H2 P1 P2 HP d h. unfold demonic_binary.
      f_equal; [apply H1|apply H2]; exact HP.
    Qed.

    Lemma sext_debug {Γ1 Γ2 A} {w : World} msg (m : SStoreSpec Γ1 Γ2 A w) :
      SExt m -> SExt (debug msg m).
    Proof. intros Hm P1 P2 HP d h. unfold debug. f_equal. now apply Hm. Qed.

    Lemma sext_lift_purespec {Γ A} {w : World} (m : SPureSpec A w) :
      SPureSpec.PExt m -> SExt (lift_purespec (Γ := Γ) m).
    Proof.
      intros Hm P1 P2 HP d h. unfold lift_purespec.
      apply Hm. intros w' th a. apply HP.
    Qed.

    Lemma sext_lift_heapspec {Γ A} {w : World} (m : SHeapSpec A w) :
      SHeapSpec.CExt m -> SExt (lift_heapspec (Γ := Γ) m).
    Proof.
      intros Hm P1 P2 HP d h. unfold lift_heapspec.
      apply Hm. intros w' th a h'. apply HP.
    Qed.

    (* The bridge BACK to heap level: this is how sexec_instruction's
       `evalStoreSpec (sexec ...)` gets its CExt. *)
    Lemma cext_evalStoreSpec {Γ1 Γ2 A} {w : World} (m : SStoreSpec Γ1 Γ2 A w)
        (d : SStore Γ1 w) :
      SExt m -> SHeapSpec.CExt (evalStoreSpec m d).
    Proof.
      intros Hm P1 P2 HP h. unfold evalStoreSpec.
      apply Hm. intros w' th a d' h'. apply HP.
    Qed.

    Lemma sext_angelic {Γ} {w : World} (x : option LVar) (σ : Ty) :
      SExt (angelic (Γ := Γ) x (w := w) σ).
    Proof. apply sext_lift_purespec, SPureSpec.pext_angelic. Qed.

    Lemma sext_demonic {Γ} {w : World} (x : option LVar) (σ : Ty) :
      SExt (demonic (Γ := Γ) x (w := w) σ).
    Proof. apply sext_lift_purespec, SPureSpec.pext_demonic. Qed.

    Lemma sext_angelic_ctx {N : Set} (nf : N -> LVar) {Γ} {w : World} (Δ : NCtx N Ty) :
      SExt (angelic_ctx nf (Γ := Γ) (w := w) Δ).
    Proof. apply sext_lift_purespec, SPureSpec.pext_angelic_ctx. Qed.

    Lemma sext_demonic_ctx {N : Set} (nf : N -> LVar) {Γ} {w : World} (Δ : NCtx N Ty) :
      SExt (demonic_ctx nf (Γ := Γ) (w := w) Δ).
    Proof. apply sext_lift_purespec, SPureSpec.pext_demonic_ctx. Qed.

    Lemma sext_pushpop {A Γ1 Γ2 x σ} {w : World} (t : STerm σ w)
        (m : SStoreSpec (Γ1 ▻ x∷σ) (Γ2 ▻ x∷σ) A w) :
      SExt m -> SExt (pushpop t m).
    Proof.
      intros Hm P1 P2 HP d h. unfold pushpop.
      apply Hm. intros w' th a d' h'. apply HP.
    Qed.

    Lemma sext_pushspops {A Γ1 Γ2 Δ} {w : World} (dD : SStore Δ w)
        (m : SStoreSpec (Γ1 ▻▻ Δ) (Γ2 ▻▻ Δ) A w) :
      SExt m -> SExt (pushspops dD m).
    Proof.
      intros Hm P1 P2 HP d h. unfold pushspops.
      apply Hm. intros w' th a d' h'. apply HP.
    Qed.

    Lemma sext_get_local {Γ} {w : World} : SExt (get_local (Γ := Γ) (w := w)).
    Proof. intros P1 P2 HP d h. unfold get_local, T. apply HP. Qed.

    Lemma sext_put_local {Γ1 Γ2} {w : World} (d : SStore Γ2 w) :
      SExt (put_local (Γ1 := Γ1) d).
    Proof. intros P1 P2 HP d' h. unfold put_local, T. apply HP. Qed.

    Lemma sext_eval_exp {Γ σ} (e : Exp Γ σ) {w : World} : SExt (eval_exp e (w := w)).
    Proof. intros P1 P2 HP d h. unfold eval_exp, T. apply HP. Qed.

    Lemma sext_eval_exps {Γ σs} (es : NamedEnv (Exp Γ) σs) {w : World} :
      SExt (eval_exps es (w := w)).
    Proof. intros P1 P2 HP d h. unfold eval_exps, T. apply HP. Qed.

    Lemma sext_assign {Γ} x {σ} {xIn : x∷σ ∈ Γ} {w : World} (t : STerm σ w) :
      SExt (assign x t).
    Proof. intros P1 P2 HP d h. unfold assign, T. apply HP. Qed.

    Lemma sext_demonic_pattern_match {N : Set} (nf : N -> LVar) {Γ σ}
        (pat : Pattern (N:=N) σ) {w : World} (t : STerm σ w) :
      SExt (demonic_pattern_match nf (Γ := Γ) pat t).
    Proof.
      intros P1 P2 HP d h. unfold demonic_pattern_match.
      apply SPureSpec.pext_demonic_pattern_match. intros w' th mr. apply HP.
    Qed.

    (* The hint DB is what makes exec_aux cheap: `auto 12 with sext` closes
       SEVENTEEN of its eighteen cases outright.  Only stm_pattern_match needs
       hand-work, and only because its `'(existT pc vs)` continuation pattern
       has to be destructed before the IH applies. *)
    Create HintDb sext.
    #[export] Hint Resolve sext_pure sext_error sext_block sext_bind
      sext_angelic_binary sext_demonic_binary sext_debug
      sext_lift_purespec sext_lift_heapspec
      sext_angelic sext_demonic sext_angelic_ctx sext_demonic_ctx
      sext_pushpop sext_pushspops sext_get_local sext_put_local
      sext_eval_exp sext_eval_exps sext_assign sext_demonic_pattern_match : sext.
    #[export] Hint Resolve SHeapSpec.cext_read_register
      SHeapSpec.cext_write_register SHeapSpec.cext_assume_formula : sext.
    #[export] Hint Resolve SPureSpec.pext_assertSecLeak : sext.

    Lemma sext_exec_aux (ecf : ExecCallForeign) (el : ExecLemma) (ec : ExecCall)
        (Hecf : forall Δ τ f w args, SHeapSpec.CExt (ecf Δ τ f w args))
        (Hel  : forall Δ l w args, SHeapSpec.CExt (el Δ l w args))
        (Hec  : forall Δ τ f w args, SHeapSpec.CExt (ec Δ τ f w args))
        {Γ τ} (s : Stm Γ τ) :
      forall {w : World}, SExt (exec_aux ecf el ec s (w := w)).
    Proof.
      induction s; intros w; cbn.
      all: try (now auto 12 with sext).
      apply sext_bind; [apply IHs|]. intros w1 th1 v.
      apply sext_bind; [apply sext_demonic_pattern_match|]. intros w2 th2 [pc vs].
      apply sext_pushspops. apply H.
    Qed.

```

### theories/MicroSail/SymbolicExecutor.v L792-854

```coq
    (* ================================================================== *)
    (* CONTINUATION EXTENSIONALITY for the CORE symbolic executor.         *)
    (* This is what makes the dead-lvar drop's premise propagate through an *)
    (* executor step without functional extensionality.  PLAN-dropk.md §16. *)
    (* ================================================================== *)
    Lemma cext_exec_call_error_no_fuel Δ τ f (w : World) (args : SStore Δ w) :
      SHeapSpec.CExt (@exec_call_error_no_fuel Δ τ f w args).
    Proof. intros P1 P2 HP h. reflexivity. Qed.

    Lemma cext_sexec_call_foreign Δ τ f (w : World) (args : SStore Δ w) :
      SHeapSpec.CExt (@sexec_call_foreign Δ τ f w args).
    Proof. unfold sexec_call_foreign. apply SHeapSpec.cext_call_contract. Qed.

    Lemma cext_debug_lemma Δ (l : 𝑳 Δ) (w : World) (args : SStore Δ w) :
      SHeapSpec.CExt (@debug_lemma Δ l w args).
    Proof.
      unfold debug_lemma. destruct (config_debug_lemma cfg l).
      - apply SHeapSpec.cext_debug, SHeapSpec.cext_pure.
      - apply SHeapSpec.cext_pure.
    Qed.

    Lemma cext_sexec_lemma Δ (l : 𝑳 Δ) (w : World) (args : SStore Δ w) :
      SHeapSpec.CExt (@sexec_lemma Δ l w args).
    Proof.
      unfold sexec_lemma.
      apply SHeapSpec.cext_bind; [apply cext_debug_lemma|].
      intros w1 th1 _. apply SHeapSpec.cext_call_lemma.
    Qed.

    Lemma cext_debug_call Δ τ (f : 𝑭 Δ τ) (w : World) (args : SStore Δ w) :
      SHeapSpec.CExt (@debug_call Δ τ f w args).
    Proof.
      unfold debug_call. destruct (config_debug_function cfg f).
      - apply SHeapSpec.cext_debug, SHeapSpec.cext_pure.
      - apply SHeapSpec.cext_pure.
    Qed.

    Lemma cext_sexec_call (fuel : nat) :
      forall Δ τ (f : 𝑭 Δ τ) (w : World) (args : SStore Δ w),
        SHeapSpec.CExt (@sexec_call fuel Δ τ f w args).
    Proof.
      induction fuel as [|n IH]; intros Δ τ f w args; cbn.
      - apply SHeapSpec.cext_bind; [apply cext_debug_call|]. intros w1 th1 _.
        destruct (CEnv f) as [c|];
          [apply SHeapSpec.cext_call_contract | apply cext_exec_call_error_no_fuel].
      - apply SHeapSpec.cext_bind; [apply cext_debug_call|]. intros w1 th1 _.
        destruct (CEnv f) as [c|]; [apply SHeapSpec.cext_call_contract|].
        apply SStoreSpec.cext_evalStoreSpec.
        apply SStoreSpec.sext_exec_aux;
          [apply cext_sexec_call_foreign | apply cext_sexec_lemma | apply IH].
    Qed.

    (* `sexec` has an Arguments line that makes its world POSITIONAL, so write
       `@sexec fuel Γ τ s w` -- `sexec fuel s (w := w)` is rejected with
       "Wrong argument name w (possible names: Γ τ)". *)
    Lemma sext_sexec (fuel : nat) {Γ τ} (s : Stm Γ τ) (w : World) :
      SStoreSpec.SExt (@sexec fuel Γ τ s w).
    Proof.
      unfold sexec. apply SStoreSpec.sext_exec_aux;
        [apply cext_sexec_call_foreign | apply cext_sexec_lemma
        | apply cext_sexec_call].
    Qed.

```

