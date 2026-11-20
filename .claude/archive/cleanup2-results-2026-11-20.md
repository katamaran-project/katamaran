# PLAN-cleanup-2 Phase C, Result files — removed proof text (verbatim)

## C2 pilot — CheckScalarParamResult.v: cs_blockV, hand-written cs_annotV, cs_erase/cs_code scripts (replaced by withBlksV + reflexivity)

```coq
Definition cs_blockV (i : nat) : option (BlkAnnotV blkValid) :=
  if Nat.eqb i 9 then Some (MkBlkAnnotV l1Blk l1_valid)
  else if Nat.eqb i 20 then Some (MkBlkAnnotV l2Blk l2_valid)
  else None.

Definition cs_annotV : list (AnnotInstrV blkValid) :=
  List.map (fun '(i, ins) => MkAnnotInstrV (cs_before i) ins (cs_after i) (cs_blockV i))
    (List.combine (List.seq 0 (length cs_instrs)) cs_instrs).

Lemma cs_erase : List.map eraseV cs_annotV = cs_annot.
Proof.
  unfold cs_annotV, cs_annot. rewrite List.map_map. apply List.map_ext.
  intros [i ins]. unfold eraseV, cs_blockV, cs_block. cbn.
  repeat (destruct (Nat.eqb i _)); reflexivity.
Qed.

Lemma cs_code : List.map aiv_instr cs_annotV = cs_instrs.
Proof.
  unfold cs_annotV. rewrite List.map_map.
  transitivity (List.map snd (List.combine (List.seq 0 (length cs_instrs)) cs_instrs)).
  - apply List.map_ext. intros [i ins]. reflexivity.
  - apply map_snd_combine_seq.
Qed.
```

## C2 — CheckScalarPtrResult.v: csp_erase (a duplicate of cs_erase)

```coq
Lemma csp_erase : List.map eraseV cs_annotV = cs_annot.
Proof.
  unfold cs_annotV, cs_annot. rewrite List.map_map. apply List.map_ext.
  intros [i ins]. unfold eraseV, cs_blockV, cs_block. cbn.
  repeat (destruct (Nat.eqb i _)); reflexivity.
Qed.

```

## C5 — the ni_of_cells + gen_prog_noninterferent pairs in 17 end theorems

Each was `apply (ni_of_cells (regs' := map (concretize_reg_q ι) X_regs) (cs := …)); [four side goals |].` followed by `apply (gen_prog_noninterferent ARGS).`; now `apply (gen_prog_ni ARGS); [the same four side goals | idtac ..].` (or bullets). Exact old text: `git show 07f278cb:<file>`.
