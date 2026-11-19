# Archive: unused Bitvector.v lemmas (PLAN-cleanup Phase 5 step 5, 2026-11-19)

No user anywhere (`command grep -rnw` over theories/ and case_study/). Line numbers before the cut.

### theories/Bitvector.v L2048-2057

```coq
    Lemma lxor_app {m n} (x1 x2 : bv m) (y1 y2 : bv n) :
      lxor (app x1 y1) (app x2 y2) =
      app (lxor x1 x2) (lxor y1 y2).
    Proof.
      induction m.
      - destruct (view x1), (view x2). now rewrite !app_nil.
      - destruct (view x1) as [b1 x1], (view x2) as [b2 x2].
        now rewrite lxor_cons, !app_cons, <- IHm, <- lxor_cons.
    Qed.

```

### theories/Bitvector.v L2079-2085

```coq
    Lemma lxor_ones_r {m} (x : bv m) :
      lxor x (ones m) = not x.
    Proof.
      induction x using bv_rect; cbn; [easy|].
      rewrite ones_S, lxor_cons, not_cons, IHx. now destruct b.
    Qed.

```

### theories/Bitvector.v L2339-2348

```coq
    Lemma mulx_raw_sound_gen_landswap {n} (h r : bv n) :
      lxor (shiftr h (of_N (n := n) (N.of_nat 1)))
        (land r (negate (land h (of_N (n := n) (N.of_nat 1)))))
      = if eqb (land h (of_N (N.of_nat 1))) zero
        then shiftr h (of_N (n := n) (N.of_nat 1))
        else lxor (shiftr h (of_N (n := n) (N.of_nat 1))) r.
    Proof.
      rewrite (land_comm r (negate (land h (of_N (n:=n) (N.of_nat 1))))).
      apply mulx_raw_sound_gen.
    Qed.
```

