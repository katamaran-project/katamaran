# Old S3 per-term seeds (removed 2026-11-12)

Removed from `theories/Symbolic/Solver.v` by PLAN-bv-arith-solver REVISION
2026-11-12 (M1-M4): the per-TERM seeds (`rng_seed_core` keyed on `Term_eqb a t`
against a literal) and the per-term `rng_iv` were replaced by the linear-form
seed table (`rng_table`, `rng_iv tab f`).  `rng_eqb`/`rng_ultb`/`rng_uleb` keep
their statements.  Verbatim:

```coq
      Definition rng_qval (t : T) : option (bv n) := match q_view t with QVal v => Some v | _ => None end.
      Lemma rng_qval_spec t v : rng_qval t = Some v -> t = term_val (ty.bvec n) v.
      Proof. unfold rng_qval. pose proof (q_view_spec t) as H. destruct (q_view t); try discriminate. now intros [= <-]. Qed.
      Lemma rng_prj_val p v ι : rng_prj p (inst (term_val (ty.bvec n) v : T) ι) = v.
      Proof. now destruct p. Qed.

      Definition rng_seed_core (k : rng_rk) (a b t : T) : option (Z * Z) :=
        if Term_eqb a t then
          match rng_qval b with
          | Some v => let u := bv.unsigned v in
              match k with RngRkUlt => Some (0, u - 1)%Z | RngRkUle => Some (0, u)%Z | RngRkEq => Some (u, u)
                         | RngRkNeq => if (u =? 0)%Z then Some (1, m - 1)%Z else None end
          | None => None end
        else if Term_eqb b t then
          match rng_qval a with
          | Some v => let u := bv.unsigned v in
              match k with RngRkUlt => Some (u + 1, m - 1)%Z | RngRkUle => Some (u, m - 1)%Z | RngRkEq => Some (u, u)
                         | RngRkNeq => if (u =? 0)%Z then Some (1, m - 1)%Z else None end
          | None => None end
        else None.

      Lemma rng_ne0_ge1 (x v : bv n) : x <> v -> bv.unsigned v = 0%Z -> (1 <= bv.unsigned x)%Z.
      Proof.
        intros Hne Hv. pose proof (bv.unsigned_bounds x).
        destruct (Z.eq_dec (bv.unsigned x) 0) as [Hx|]; [|lia].
        exfalso. apply Hne, bv.unsigned_inj. now rewrite Hx Hv.
      Qed.

      Lemma rng_seed_core_sound k a b t r p ι : rng_seed_core k a b t = Some r ->
        rng_rk_holds k (rng_prj p (inst a ι)) (rng_prj p (inst b ι)) -> rng_inr r (rng_uprj p t ι).
      Proof.
        unfold rng_seed_core. pose proof (rng_uprj_bounds p t ι) as Hb. unfold rng_uprj in Hb |- *.
        destruct (Term_eqb_spec a t) as [<-|_].
        - destruct (rng_qval b) as [v|] eqn:Hq; [|discriminate]. apply rng_qval_spec in Hq as ->.
          rewrite rng_prj_val. pose proof (bv.unsigned_bounds v).
          destruct k; cbn [rng_rk_holds]; [| | |destruct (Z.eqb_spec (bv.unsigned v) 0)]; intros [= <-]; unfold rng_inr; cbn [fst snd];
            rewrite ?bv.ult_iff_unsigned_lt ?bv.ule_iff_unsigned_le; intros HH;
            [lia|lia|rewrite HH; lia|eapply rng_ne0_ge1 in HH; [lia|eassumption]].
        - destruct (Term_eqb_spec b t) as [<-|_]; [|discriminate].
          destruct (rng_qval a) as [v|] eqn:Hq; [|discriminate]. apply rng_qval_spec in Hq as ->.
          rewrite rng_prj_val. pose proof (bv.unsigned_bounds v).
          destruct k; cbn [rng_rk_holds]; [| | |destruct (Z.eqb_spec (bv.unsigned v) 0)]; intros [= <-]; unfold rng_inr; cbn [fst snd];
            rewrite ?bv.ult_iff_unsigned_lt ?bv.ule_iff_unsigned_le; intros HH;
            [lia|lia|rewrite -HH; lia|].
          assert (HH' : rng_prj p (inst b ι) <> v) by (intros E; now apply HH).
          eapply rng_ne0_ge1 in HH'; [lia|eassumption].
      Qed.
```

```coq
      Lemma rng_inr_full p t ι : rng_inr rng_full (rng_uprj p t ι).
      Proof. pose proof (rng_uprj_bounds p t ι). unfold rng_inr, rng_full; cbn; lia. Qed.
```

```coq
      Definition rng_seed_rel {σ} (k : rng_rk) (a b : Term Σ σ) (t : T) : option (Z * Z) :=
        match σ return Term Σ σ -> Term Σ σ -> option (Z * Z) with
        | ty.bvec j => fun a b =>
            match Nat.eq_dec j n with
            | left e => rng_seed_core k (eq_rect j (fun j => Term Σ (ty.bvec j)) a n e)
                                    (eq_rect j (fun j => Term Σ (ty.bvec j)) b n e) t
            | right _ => None end
        | _ => fun _ _ => None end a b.

      Lemma rng_seed_rel_sound {j} k (a b : Term Σ (ty.bvec j)) t r p ι : rng_seed_rel k a b t = Some r ->
        rng_rk_holds k (rng_prj p (inst a ι)) (rng_prj p (inst b ι)) -> rng_inr r (rng_uprj p t ι).
      Proof.
        cbn. destruct (Nat.eq_dec j n) as [e|]; [subst j|discriminate]. cbn.
        apply rng_seed_core_sound.
      Qed.

      Definition rng_formula_seed (f : Formula Σ) (t : T) : option (Z * Z) :=
        match f with
        | formula_relop op a b =>
            match op in bop.RelOp σ return Term Σ σ -> Term Σ σ -> option (Z * Z) with
            | bop.bvult => fun a b => rng_seed_rel RngRkUlt a b t
            | bop.bvule => fun a b => rng_seed_rel RngRkUle a b t
            | bop.eq => fun a b => rng_seed_rel RngRkEq a b t
            | bop.neq => fun a b => rng_seed_rel RngRkNeq a b t
            | _ => fun _ _ => None end a b
        | formula_propeq a b => rng_seed_rel RngRkEq a b t
        | _ => None
        end.

      Lemma rng_formula_seed_sound f t r p ι : rng_formula_seed f t = Some r -> instprop f ι -> rng_inr r (rng_uprj p t ι).
      Proof.
        destruct f as [| | | σ op a b | | | | | σ a b |]; cbn [rng_formula_seed]; try discriminate.
        - destruct op as [τ|τ| | |j|j|j|j]; try discriminate;
            [destruct τ; try discriminate|destruct τ; try discriminate| |];
            intros Hs Hf; (eapply rng_seed_rel_sound; [exact Hs|]);
            apply (rng_relop_prj p) in Hf; exact Hf.
        - destruct σ; try discriminate. intros Hs Hf.
          eapply rng_seed_rel_sound; [exact Hs|]. cbn in Hf |- *. now rewrite Hf.
      Qed.

      Fixpoint rng_pc_seed (C : PathCondition Σ) (t : T) : Z * Z :=
        match C with
        | ctx.nil => rng_full (n := n)
        | ctx.snoc C f => match rng_formula_seed f t with
                          | Some r => rng_meet r (rng_pc_seed C t)
                          | None => rng_pc_seed C t end
        end.
      Lemma rng_pc_seed_sound C t p ι : instprop C ι -> rng_inr (rng_pc_seed C t) (rng_uprj p t ι).
      Proof.
        induction C as [|C IHC f]; cbn [rng_pc_seed].
        - intros _. apply rng_inr_full.
        - intros [HC Hf]. destruct (rng_formula_seed f t) as [r|] eqn:Hs; [|now apply IHC].
          apply rng_inr_meet; [|now apply IHC]. eapply rng_formula_seed_sound; eassumption.
      Qed.
```

```coq
      Definition rng_is_self (ms : list (Z * T)) (t : T) : bool :=
        match ms with cons (_, a) nil => Term_eqb a t | _ => false end.
      Fixpoint rng_iv (fuel : nat) (C : PathCondition Σ) (t : T) {struct fuel} : Z * Z :=
        rng_meet (rng_pc_seed C t)
          match fuel with
          | O => rng_full (n := n)
          | S f => match rng_qval t with
                   | Some v => (bv.unsigned v, bv.unsigned v)
                   | None => let '(c, ms) := lin_view f t in
                             if rng_is_self ms t then rng_full (n := n)
                             else rng_wrapf (rng_lin_int (rng_iv f C) (rng_sr (n := n) c) (rng_sr_ms ms))
                   end
          end.
      Lemma rng_sound fuel C t p ι : instprop C ι -> rng_inr (rng_iv fuel C t) (rng_uprj p t ι).
      Proof.
        revert t; induction fuel as [|f IH]; intros t HC; cbn [rng_iv];
          (apply rng_inr_meet; [now apply rng_pc_seed_sound|]).
        - apply rng_inr_full.
        - destruct (rng_qval t) as [v|] eqn:Hq.
          + apply rng_qval_spec in Hq as ->. rewrite rng_uprj_val. unfold rng_inr; cbn [fst snd]; lia.
          + pose proof (lin_view_sound f t) as Hl. destruct (lin_view f t) as [c ms].
            destruct (rng_is_self ms t); [apply rng_inr_full|].
            assert (E : rng_uprj p t ι = rng_uprj p (lin_eval c ms) ι) by (apply rng_uprj_equiv; now symmetry).
            rewrite E rng_uprj_lin_eval -rng_lin_sum_sr. apply rng_wrapf_sound, rng_lin_int_sound.
            intros a. now apply IH.
      Qed.
```

```coq
      Definition rng_eqb (C : PathCondition Σ) (t1 t2 : T) : option bool :=
        let r := rng_iv rng_fuel C (lin_diff t1 t2) in
        if (1 <=? fst r)%Z then Some false else if (snd r <=? 0)%Z then Some true else None.
      Lemma rng_eqb_sound C t1 t2 b ι p : rng_eqb C t1 t2 = Some b -> instprop C ι ->
        (rng_prj p (inst t1 ι) = rng_prj p (inst t2 ι) <-> b = true).
      Proof.
        unfold rng_eqb. intros Hb HC.
        pose proof (rng_sound rng_fuel C (lin_diff t1 t2) p ι HC) as Hr.
        pose proof (rng_uprj_bounds p (lin_diff t1 t2) ι) as Hu.
        transitivity (@eq Z (rng_uprj p (lin_diff t1 t2) ι) 0%Z); [symmetry; apply rng_uprj_diff_zero|].
        destruct (rng_iv rng_fuel C (lin_diff t1 t2)) as [lo hi]. unfold rng_inr in Hr; cbn [fst snd] in Hb, Hr.
        destruct (Z.leb_spec 1 lo); [injection Hb as <-; split; [lia|discriminate]|].
        destruct (Z.leb_spec hi 0); [injection Hb as <-; split; [reflexivity|intros _; lia]|discriminate].
      Qed.
      Definition rng_ultb (C : PathCondition Σ) (t1 t2 : T) : option bool :=
        let r1 := rng_iv rng_fuel C t1 in let r2 := rng_iv rng_fuel C t2 in
        if (snd r1 <? fst r2)%Z then Some true else if (snd r2 <=? fst r1)%Z then Some false else None.
      Lemma rng_ultb_sound C t1 t2 b ι p : rng_ultb C t1 t2 = Some b -> instprop C ι ->
        (bv.ult (rng_prj p (inst t1 ι)) (rng_prj p (inst t2 ι)) <-> b = true).
      Proof.
        unfold rng_ultb. intros Hb HC. rewrite bv.ult_iff_unsigned_lt.
        change (bv.unsigned (rng_prj p (inst t1 ι))) with (rng_uprj p t1 ι).
        change (bv.unsigned (rng_prj p (inst t2 ι))) with (rng_uprj p t2 ι).
        pose proof (rng_sound rng_fuel C t1 p ι HC) as H1. pose proof (rng_sound rng_fuel C t2 p ι HC) as H2.
        destruct (rng_iv rng_fuel C t1) as [l1 h1], (rng_iv rng_fuel C t2) as [l2 h2]. unfold rng_inr in H1, H2; cbn [fst snd] in Hb, H1, H2.
        destruct (Z.ltb_spec h1 l2); [injection Hb as <-; split; [reflexivity|intros _; lia]|].
        destruct (Z.leb_spec h2 l1); [injection Hb as <-; split; [lia|discriminate]|discriminate].
      Qed.
      Definition rng_uleb (C : PathCondition Σ) (t1 t2 : T) : option bool :=
        let r1 := rng_iv rng_fuel C t1 in let r2 := rng_iv rng_fuel C t2 in
        if (snd r1 <=? fst r2)%Z then Some true else if (snd r2 <? fst r1)%Z then Some false else None.
      Lemma rng_uleb_sound C t1 t2 b ι p : rng_uleb C t1 t2 = Some b -> instprop C ι ->
        (bv.ule (rng_prj p (inst t1 ι)) (rng_prj p (inst t2 ι)) <-> b = true).
      Proof.
        unfold rng_uleb. intros Hb HC. rewrite bv.ule_iff_unsigned_le.
        change (bv.unsigned (rng_prj p (inst t1 ι))) with (rng_uprj p t1 ι).
        change (bv.unsigned (rng_prj p (inst t2 ι))) with (rng_uprj p t2 ι).
        pose proof (rng_sound rng_fuel C t1 p ι HC) as H1. pose proof (rng_sound rng_fuel C t2 p ι HC) as H2.
        destruct (rng_iv rng_fuel C t1) as [l1 h1], (rng_iv rng_fuel C t2) as [l2 h2]. unfold rng_inr in H1, H2; cbn [fst snd] in Hb, H1, H2.
        destruct (Z.leb_spec h1 l2); [injection Hb as <-; split; [reflexivity|intros _; lia]|].
        destruct (Z.ltb_spec h2 l1); [injection Hb as <-; split; [lia|discriminate]|discriminate].
      Qed.
```

