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

## C2 — Rsa/RsaSpikeSub2Result.v: hand-written typed annotation lists and their _erase/_code scripts

```coq
(* sub2_annot, typed: br_i31_sub at index 20 carries S1a's validity *)
Definition sub2_annotV : list (AnnotInstrV blkValid) :=
  List.map (fun '(i, ins) =>
              MkAnnotInstrV nil ins nil
                (if Nat.eqb i 20 then Some (MkBlkAnnotV (subBlk "va" "vb") sub_valid) else None))
    (List.combine (List.seq 0 (length sub2_instrs)) sub2_instrs).

Lemma sub2_erase : List.map eraseV sub2_annotV = sub2_annot.
Proof.
  unfold sub2_annotV, sub2_annot. rewrite List.map_map. apply List.map_ext.
  intros [i ins]. unfold eraseV. cbn.
  repeat (destruct (Nat.eqb i _)); reflexivity.
Qed.

Lemma sub2_code : List.map aiv_instr sub2_annotV = sub2_instrs.
Proof.
  unfold sub2_annotV. rewrite List.map_map.
  transitivity (List.map snd (List.combine (List.seq 0 (length sub2_instrs)) sub2_instrs)).
  - apply List.map_ext. intros [i ins]. reflexivity.
  - apply map_snd_combine_seq.
Qed.

Lemma sub2_valid : blkValid sub2Blk.
Proof.
  exact (blkValid_of_spec sub2Spec sub2_annotV _
           sub2_code sub2_erase valid_sub2).
Qed.

(* ---- 2. THE WHOLE PROGRAM'S CONTRACT IS VALID ---------------------------- *)

Definition s1b_annotV : list (AnnotInstrV blkValid) :=
  List.map (fun '(i, ins) =>
              MkAnnotInstrV nil ins nil
                (if Nat.eqb i 2 then Some (MkBlkAnnotV sub2Blk sub2_valid) else None))
    (List.combine (List.seq 0 (length s1b_instrs)) s1b_instrs).

Lemma s1b_erase : List.map eraseV s1b_annotV = s1b_annot.
Proof.
  unfold s1b_annotV, s1b_annot. rewrite List.map_map. apply List.map_ext.
  intros [i ins]. unfold eraseV. cbn.
  repeat (destruct (Nat.eqb i _)); reflexivity.
Qed.

Lemma s1b_code : List.map aiv_instr s1b_annotV = s1b_instrs.
Proof.
  unfold s1b_annotV. rewrite List.map_map.
  transitivity (List.map snd (List.combine (List.seq 0 (length s1b_instrs)) s1b_instrs)).
  - apply List.map_ext. intros [i ins]. reflexivity.
  - apply map_snd_combine_seq.
Qed.

```

## C2 — Rsa/RsaSpikeSubResult.v: hand-written typed annotation lists and their _erase/_code scripts

```coq
(* sub_annot, typed: the loop block at index 11 carries its validity *)
Definition sub_annotV_g ta tb (Hl : blkValid (lnBlk (lnSub ta tb) (@sub_scratch)))
  : list (AnnotInstrV blkValid) :=
  List.map (fun '(i, ins) =>
              MkAnnotInstrV nil ins nil
                (if Nat.eqb i 11 then Some (MkBlkAnnotV _ Hl) else None))
    (List.combine (List.seq 0 (length sub_instrs)) sub_instrs).

Lemma sub_erase_g ta tb Hl : List.map eraseV (sub_annotV_g ta tb Hl) = sub_annot ta tb.
Proof.
  unfold sub_annotV_g, sub_annot. rewrite List.map_map. apply List.map_ext.
  intros [i ins]. unfold eraseV. cbn.
  repeat (destruct (Nat.eqb i _)); reflexivity.
Qed.

Lemma sub_code_g ta tb Hl : List.map aiv_instr (sub_annotV_g ta tb Hl) = sub_instrs.
Proof.
  unfold sub_annotV_g. rewrite List.map_map.
  transitivity (List.map snd (List.combine (List.seq 0 (length sub_instrs)) sub_instrs)).
  - apply List.map_ext. intros [i ins]. reflexivity.
  - apply map_snd_combine_seq.
Qed.


(* sub_valid_g passed: *)
           (sub_code_g ta tb Hl) (sub_erase_g ta tb Hl) Hsub).

Definition s1a_annotV : list (AnnotInstrV blkValid) :=
  List.map (fun '(i, ins) =>
              MkAnnotInstrV nil ins nil
                (if Nat.eqb i 2 then Some (MkBlkAnnotV (subBlk "va" "vb") sub_valid) else None))
    (List.combine (List.seq 0 (length s1a_instrs)) s1a_instrs).

Lemma s1a_erase : List.map eraseV s1a_annotV = s1a_annot.
Proof.
  unfold s1a_annotV, s1a_annot. rewrite List.map_map. apply List.map_ext.
  intros [i ins]. unfold eraseV. cbn.
  repeat (destruct (Nat.eqb i _)); reflexivity.
Qed.

Lemma s1a_code : List.map aiv_instr s1a_annotV = s1a_instrs.
Proof.
  unfold s1a_annotV. rewrite List.map_map.
  transitivity (List.map snd (List.combine (List.seq 0 (length s1a_instrs)) s1a_instrs)).
  - apply List.map_ext. intros [i ins]. reflexivity.
  - apply map_snd_combine_seq.
Qed.

```

## C2 — Rsa/RsaCcopyGateResult.v: hand-written typed annotation lists and their _erase/_code scripts

```coq
Definition ccf_annotV : list (AnnotInstrV blkValid) :=
  List.map (fun '(i, ins) =>
              MkAnnotInstrV nil ins nil
                (if Nat.eqb i 3 then Some (MkBlkAnnotV _ ccl_loop_valid) else None))
    (List.combine (List.seq 0 (length ccopy_instrs)) ccopy_instrs).

Lemma ccf_erase : List.map eraseV ccf_annotV = ccf_annot "vs" "dv".
Proof.
  unfold ccf_annotV, ccf_annot. rewrite List.map_map. apply List.map_ext.
  intros [i ins]. unfold eraseV. cbn.
  repeat (destruct (Nat.eqb i _)); reflexivity.
Qed.

Lemma ccf_code : List.map aiv_instr ccf_annotV = ccopy_instrs.
Proof.
  unfold ccf_annotV. rewrite List.map_map.
  transitivity (List.map snd (List.combine (List.seq 0 (length ccopy_instrs)) ccopy_instrs)).
  - apply List.map_ext. intros [i ins]. reflexivity.
  - apply map_snd_combine_seq.
Qed.


(* ccf_valid passed: *)
           ccf_code ccf_erase valid_ccf).

Definition cg_annotV : list (AnnotInstrV blkValid) :=
  List.map (fun '(i, ins) =>
              MkAnnotInstrV
                (if Nat.eqb i 0 then List.app (way_in "dv") (way_in "vs")
                 else if Nat.eqb i 1 then List.app (way_back "dv" "hx" (clem_arrv_of_bytes_any "dv"))
                                                   (way_back "vs" "hy" (clem_arrv_of_bytes "vs"))
                 else nil) ins nil
                (if Nat.eqb i 2 then Some (MkBlkAnnotV (ccfBlk "vs" "dv") ccf_valid) else None))
    (List.combine (List.seq 0 (length ccf_instrs)) ccf_instrs).

Lemma cg_erase : List.map eraseV cg_annotV = cg_annot.
Proof.
  unfold cg_annotV, cg_annot. rewrite List.map_map. apply List.map_ext.
  intros [i ins]. unfold eraseV. cbn.
  repeat (destruct (Nat.eqb i _)); reflexivity.
Qed.

Lemma cg_code : List.map aiv_instr cg_annotV = ccf_instrs.
Proof.
  unfold cg_annotV. rewrite List.map_map.
  transitivity (List.map snd (List.combine (List.seq 0 (length ccf_instrs)) ccf_instrs)).
  - apply List.map_ext. intros [i ins]. reflexivity.
  - apply map_snd_combine_seq.
Qed.

```

## C2 — Muladd/MuladdParamResult.v: hand-written typed annotation lists and their _erase/_code scripts

```coq
Definition tail_blockV (i : nat) : option (BlkAnnotV blkValid) :=
  if Nat.eqb i 12 then Some (MkBlkAnnotV MuladdParamLoopG.gRecBlk g_valid)
  else if Nat.eqb i 67 then Some (MkBlkAnnotV _ in_valid)
  else if Nat.eqb i 114 then Some (MkBlkAnnotV _ kn_valid)
  else if Nat.eqb i 141 then Some (MkBlkAnnotV _ mt_valid)
  else None.

Definition tail_annotV : list (AnnotInstrV blkValid) :=
  List.map (fun '(i, ins) => MkAnnotInstrV (MuladdParamTail.tail_before i) ins
                               (MuladdParamTail.tail_after i) (tail_blockV i))
    (List.combine (List.seq 0 (length MuladdParamTail.tail_instrs)) MuladdParamTail.tail_instrs).

Lemma tail_erase : List.map eraseV tail_annotV = MuladdParamTail.tail_annot.
Proof.
  unfold tail_annotV, MuladdParamTail.tail_annot. rewrite List.map_map. apply List.map_ext.
  intros [i ins]. unfold eraseV, tail_blockV, MuladdParamTail.tail_block. cbn.
  repeat (destruct (Nat.eqb i _)); reflexivity.
Qed.

Lemma tail_code : List.map aiv_instr tail_annotV = MuladdParamTail.tail_instrs.
Proof.
  unfold tail_annotV. rewrite List.map_map.
  transitivity (List.map snd (List.combine (List.seq 0 (length MuladdParamTail.tail_instrs)) MuladdParamTail.tail_instrs)).
  - apply List.map_ext. intros [i ins]. reflexivity.
  - apply map_snd_combine_seq.
Qed.


(* tail_valid passed: *)
           tail_code tail_erase MuladdParamTailVC.valid_tail).

Definition sym6_blockV (i : nat) : option (BlkAnnotV blkValid) :=
  if Nat.eqb i 84 then Some (MkBlkAnnotV MuladdParamLoopDAng.dAngBlk dAng_valid)
  else if Nat.eqb i 113 then Some (MkBlkAnnotV MuladdParamLoopD0.d0Blk d0_valid)
  else if Nat.eqb i 123 then Some (MkBlkAnnotV MuladdParamTail.tailBlk tail_valid)
  else None.

Definition sym6_annotV : list (AnnotInstrV blkValid) :=
  List.map (fun '(i, ins) => MkAnnotInstrV (sym6_before i) ins (sym6_after i) (sym6_blockV i))
    (List.combine (List.seq 0 (length sym6_instrs)) sym6_instrs).

Lemma sym6_erase : List.map eraseV sym6_annotV = sym6_annot.
Proof.
  unfold sym6_annotV, sym6_annot. rewrite List.map_map. apply List.map_ext.
  intros [i ins]. unfold eraseV, sym6_blockV, sym6_block. cbn.
  repeat (destruct (Nat.eqb i _)); reflexivity.
Qed.

Lemma sym6_code : List.map aiv_instr sym6_annotV = sym6_instrs.
Proof.
  unfold sym6_annotV. rewrite List.map_map.
  transitivity (List.map snd (List.combine (List.seq 0 (length sym6_instrs)) sym6_instrs)).
  - apply List.map_ext. intros [i ins]. reflexivity.
  - apply map_snd_combine_seq.
Qed.

```
