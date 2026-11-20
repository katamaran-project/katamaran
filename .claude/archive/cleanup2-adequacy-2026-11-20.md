# PLAN-cleanup-2 — Adequacy.v removed text (2026-11-20)

## B1: span_to_run / run_to_span (replaced by blk_span_eq, a Leibniz equality used via iEval rewrite)

```coq
    (* A block's span, and the same memory as its own run sees it. *)
    Lemma span_to_run (words : bv xlenbits -> bv word) (v : bv xlenbits)
        (b : BlkAnnot) (ab : list AnnotInstr)
        (Hstrip : strip ab = cfg_instrs (blk_contract b)) :
      ptsto_instrs_w words (blk_span v b) ⊢
      ptsto_instrs_w words
        (ai_instr <$> instrs_of_list v ab).
    Proof.
      unfold blk_span. rewrite <- Hstrip. unfold strip.
      now rewrite <- fmap_instrs_of_list.
    Qed.

    Lemma run_to_span (words : bv xlenbits -> bv word) (v : bv xlenbits)
        (b : BlkAnnot) (ab : list AnnotInstr)
        (Hstrip : strip ab = cfg_instrs (blk_contract b)) :
      ptsto_instrs_w words
        (ai_instr <$> instrs_of_list v ab) ⊢
      ptsto_instrs_w words (blk_span v b).
    Proof.
      unfold blk_span. rewrite <- Hstrip. unfold strip.
      now rewrite <- fmap_instrs_of_list.
    Qed.

```

Also inlined at the self-call pin in blockSound_of_loop_vc:
```coq
        unfold blk_span. rewrite <- Hstrip. unfold strip.
        rewrite <- fmap_instrs_of_list. reflexivity. }
```

