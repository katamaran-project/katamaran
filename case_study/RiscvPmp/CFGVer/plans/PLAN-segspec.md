# PLAN-segspec: a `SegSpec` record for generated segment blocks

Status: PROPOSAL, for review. Nothing implemented. Branch `issue/arrv-auto`.
Written 2026-11-13. The Coq below is a SKETCH and has not been checked.

> **HANDOFF (2026-11-13, commit 24bba86f).**
> - Landed: this proposal, plus the corrected `REFACTORING_STATUS.md`.
> - No code was changed for SegSpec.
> - Decision waiting on Emiel: he is having a separate Opus session review
>   this file. Do NOT start Phase 0 until he reports back. §6 holds the
>   questions for that review.
> - BUILD STATE IS NOT GREEN, from the earlier refactor in this session:
>   - `EndToEnd.vo` is missing (only `.vos`).
>   - `GenSegment.vo` (Nov 12) is older than its source.
>   - `Example/CountdownRecResult.vo` was deleted.
>   - The other six Result `.vo`s predate `GenCompose.vo` (11-13 10:27).
>
>   Emiel approved rebuilding `EndToEnd.vo` plus the 7 Result files listed
>   in §1 (sequentially, `-j1`, with the 1.5× watchdog). Either restore that
>   first, or fold it into Phase 1/2's rebuild.
> - Next step after the review: Phase 0, the convertibility probes (§3).

## 1. Problem

Every generated block is built in two halves. The light half sits in
`Example/<Prog>.v`:

```coq
Definition xRec : @CFGVerifierContract xCtx :=
  gen_seg_contract(_at) (term_var "q") (term_var "q") [ex] code fuel regs pre post.
Definition xBlk := selfBlk xRec.                                        (* or *)
Definition xBlk := {| blk_fixed := xF; blk_entry := xE; blk_contract := xRec |}.
```

The heavy half sits in `Example/<Prog>Result.v`. It restates every argument
and discharges side premises that are the same at every site:

```coq
(* split block, offset exit: 7 lines (RsaSpikeNestValid.out_loop_valid) *)
apply (blkValid_of_loop_seg_blk (term_var "q") (term_var "q")
         outer_instrs 56 20 [] out_pre out_post out_annotV);
  [ | | exact out_code
  | exact (eq_ind_r (fun l => cfg_vc_loop outBlk l) valid_out_loop out_erase)].
- intros v iota. env.destroy iota. reflexivity.                         (* Hba  *)
- intros fx e1 e2. unfold outF, outE in *. env.destroy e1. env.destroy e2. reflexivity. (* Hfix *)

(* function block, return exit: 7 lines (RsaSpikeSubResult, line 114) *)
exact (blkValid_of_seg_at (term_var "q") (term_var "q") (term_var "r") sub_instrs 30 sub_regs
         _ sub_post sub_annotV (fun v iota => eq_refl)
         (fun Σ GS v iota =>                                             (* Hex  *)
            seg_exit_sync_pub (term_var "q") (term_var "q") (term_var "r") (term_var "r")
              sub_instrs 30 sub_regs sub_pre sub_post iota v eq_refl)
         sub_code
         (eq_ind_r (fun l => cfg_vc_loop (selfBlk subRec) l) valid_sub sub_erase)).
```

### Evidence (tracked files only, `git grep`, ZZ probes excluded)

| fact | count |
|---|---|
| light constructions `gen_seg_contract(_at) (term_var "q") (term_var "q")` | 52, in 21 files |
| ... where `base_a` is NOT the same variable as `base` | **0** |
| heavy call sites: `blkValid_of_loop_seg` / `_loop_seg_blk` / `_seg_at` | 7 / 5 / 4, in 7 files |
| sites proving `Hba` by `env.destroy` (split context) | 5 |
| sites proving `Hfix` by `unfold F E; env.destroy …` | 5 |
| sites writing the 4-line `seg_exit_sync_pub` `Hex` lambda | 4 (all of `_seg_at`) |
| sites with an `eq_ind_r (fun l => cfg_vc_loop … l)` motive for `Hv` | 6 |

Four lemmas in `GenCompose.v` (around lines 2324–2460) cover two
independent axes. Exit kind is offset vs term. Block shape is `selfBlk` vs
split:

|  | `selfBlk` | split `{F E}` |
|---|---|---|
| offset exit | `blkValid_of_loop_seg` | `blkValid_of_loop_seg_blk` |
| any exit term | `blkValid_of_seg_at` | `blkValid_of_seg_at_blk` |

The premises are redundant by construction, not by accident:

- **`base_a`** is always `base` at one more binder. `Hba` is that fact,
  re-proved per site.
- **`Hfix`** says the placement depends only on the FIXED half. In every split
  block the base is the fixed variable `"q"`, so `Hfix` is
  `env.lookup_cat_left` (`theories/Environment.v:490`), re-proved per site.
- **`Hex`**: a function's exit is a variable `r` with `secLeakvar "r"`
  prepended to the precondition by hand (`RsaSpikeSub.v:171`,
  `RsaSpikeSub2.v:148`, `RsaSpikeNest.v:218`). The proof of `Hex` is always
  `seg_exit_sync_pub` with every argument restated.
- **`selfBlk c`** is `{| blk_fixed := Σ; blk_entry := [ctx]; … |}`
  (`Verifier.v:621`), so it is the split case at `E := [ctx]`. The two
  columns of the table are one lemma.

### Precedent: `LoopSpec` C4 (`GenSegment.v` ~762–855)

`LoopSpec` had the same disease: `loop_base`, `loop_base_pre` and
`loop_base_post` were one variable written once per context. C4 replaced them
with a NAME plus an `In` proof and derived the terms:

> "`loop_base` and `loop_counter_pre` are DEFINITIONALLY the `term_var "q"` /
> `term_var "p1"` the LoopSpec literals used to spell out, so collapsing the
> fields changed no contract and re-proved no VC."

`inst_loop_base_pre` is then proved by `reflexivity`. This proposal applies
C4 to `gen_seg_contract_at`'s users.

## 2. Design

### 2a. Light side (`GenSegment.v`, Iris-free)

```coq
(* THE exit of a generated segment: an offset into its own code, or a
   FIXED variable the precondition makes public (a function's return
   address; the secLeak conjunct is added by ss_contract, not by the author) *)
Inductive SegExit (F : LCtx) : Type :=
| ExitOff (target : N)
| ExitRet (r : string) (r_in : (r∷ty_xlenbits ∈ F)%katamaran).

Record SegSpec (F E : LCtx) : Type := MkSegSpec
  { ss_base_var : string
  ; ss_base_in  : (ss_base_var∷ty_xlenbits ∈ F)%katamaran   (* FIXED, by type *)
  ; ss_exit     : SegExit F
  ; ss_code     : list AST
  ; ss_fuel     : nat
  ; ss_regs     : list reg_spec_rel
  ; ss_pre      : Assertion (F ▻▻ E ▻ "a"∷ty_xlenbits)
  ; ss_post     : Assertion (F ▻▻ E ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) }.

(* derived terms, C4-style: one variable, one In-proof, every context *)
Definition ss_base   s : Term (F ▻▻ E) _               := term_var _ (ctx.in_cat_left E (ss_base_in s)).
Definition ss_base_a s : Term (F ▻▻ E ▻ "a"∷_) _       := term_var _ (ctx.in_succ (ctx.in_cat_left E (ss_base_in s))).

Definition ss_contract {F E} (s : SegSpec F E) : @CFGVerifierContract (F ▻▻ E) :=
  match ss_exit s with
  | ExitOff t     => gen_seg_contract (ss_base s) (ss_base_a s) (ss_code s) t
                       (ss_fuel s) (ss_regs s) (ss_pre s) (ss_post s)
  | ExitRet r rin => gen_seg_contract_at (ss_base s) (ss_base_a s)
                       (term_var r (ctx.in_cat_left E rin)) (ss_code s) (ss_fuel s) (ss_regs s)
                       (secLeakvar r ∗ ss_pre s)%asn (ss_post s)
  end.

Definition ss_blk {F E} (s : SegSpec F E) : BlkAnnot :=
  {| blk_fixed := F; blk_entry := E; blk_contract := ss_contract s |}.

(* a selfBlk is the E := [ctx] instance *)
Notation SelfSpec R := (SegSpec R [ctx]).
```

A light example then reads:

```coq
Definition outSpec : SegSpec outF outE :=
  {| ss_base_var := "q"; ss_base_in := _; ss_exit := ExitOff 56;
     ss_code := outer_instrs; ss_fuel := 20; ss_regs := [];
     ss_pre := out_pre; ss_post := out_post |}.
Definition outRec := ss_contract outSpec.     (* kept: VC lemmas and negative controls name it *)
Definition outBlk := ss_blk outSpec.
```

### 2b. Heavy side (`GenCompose.v`): ONE lemma

```coq
Lemma blkValid_of_spec {F E} (s : SegSpec F E)
    (LV : list (AnnotInstrV blkValid)) (L : list AnnotInstr)
    (Hcode  : List.map aiv_instr LV = ss_code s)
    (Herase : List.map eraseV LV = L)          (* eq_refl when erasure is conversion *)
    (Hv     : cfg_vc_loop (ss_blk s) L) :
  blkValid (ss_blk s).
Proof.
  subst L. destruct s as [x xin [t | r rin] code fl regs pre post].
  - apply blkValid_of_loop_seg_blk; [ reflexivity            (* Hba: C4 *)
                                    | intros; rewrite !env.lookup_cat_left … (* Hfix *)
                                    | exact Hcode | exact Hv ].
  - apply blkValid_of_seg_at_blk; [ reflexivity | (* Hex *) seg_exit_sync_pub … eq_refl
                                    | (* Hfix *) … | exact Hcode | exact Hv ].
Qed.
```

`Hba` should go through by `reflexivity`, since `inst` of a `term_var` is
`env.lookup`, and a lookup at `in_succ` past `.["a" ↦ _]` reduces. The open
point is whether that still holds for an abstract `E` after `in_cat_left E`
(see Phase 0). If it does not, the fallback is `env.lookup_cat_left` plus
`env.lookup_snoc`.

All 16 call sites become one line:

```coq
Lemma out_loop_valid : blkValid outBlk.
Proof. exact (blkValid_of_spec outSpec out_annotV _ out_code out_erase valid_out_loop). Qed.

Lemma l1_valid : blkValid l1Blk.
Proof. exact (blkValid_of_spec l1Spec (List.map liftV l1_annot) _ eq_refl eq_refl valid_l1). Qed.
```

### 2c. What goes

- `blkValid_of_loop_seg`, `blkValid_of_seg_at` and `blkValid_of_loop_seg_blk`
  have zero users after the migration. Delete them.
- `blkValid_of_seg_at_blk` stays as the engine, for a block whose base is
  not a variable. No tracked block needs that today, so it could become
  `Local`.
- `hex_of_offset_exit` stays (`Local`).
- `blkValid_of_loop_blk` and `blkValid_of_loop_contract` stay. They are the
  general, non-generated interface.
- Docs that name the deleted lemmas: `CFGVer/CLAUDE.md` (GenCompose row),
  the `cfgver-loop-vc` skill ("Wrappers" list, "Worked example"),
  `cfgver-gen-contract-internals` ("Validity:" paragraph), and the comments in
  `CountdownRecResult.v:99,103`, `RsaSpikeNestValid.v:10` and
  `Verifier.v:619`.

## 3. Phases

**Phase 0: probes in a `ZZSegSpecProbe.v`, no edits to real files.**
Each probe should take milliseconds with `rocq_check`.
1. For a concrete split block (`outF`/`outE`): is `ss_base outSpec`
   convertible with the `term_var "q"` that `RsaSpikeNest.v` uses today?
   Test `Check eq_refl : ss_contract outSpec = outRec`. The `ctx.In` instance
   found by resolution and `ctx.in_cat_left E (MkIn …)` must reduce to the
   same `MkIn n p`. `In` is a primitive record (`theories/Context.v:194`).
2. The same for a `selfBlk` contract (`l1Rec`) and for an `ExitRet` contract
   (`subRec`, including the `secLeakvar "r" ∗ pre` conjunct).
3. Does `blkValid_of_spec`'s `Hba` close by `reflexivity` for an ABSTRACT
   `F E`?

If 1 or 2 fails, the record still works, but every VC lemma has to be
re-proved instead of re-checked by conversion. Stop and rethink in that case.

**Phase 1: the record and the lemma.** Add `SegExit`, `SegSpec`, `ss_*` to
`GenSegment.v` and `blkValid_of_spec` to `GenCompose.v`. Nothing uses them
yet. Rebuild `GenSegment.vo` and `GenCompose.vo`; `-vos` the rest.

**Phase 2: migrate the 16 blocks that have a heavy call site.** Edit 12
light files (CheckScalarParamLoop1/2, CountdownRec,
MuladdParamLoopDAng/D0/G/N/Tail, RsaCcopy, RsaSpikeNest, RsaSpikeSub,
RsaSpikeSub2) and their 7 heavy files.
- `LoopN` is a template (`ln_pre lnIN (@k_scratch)` …). Its record becomes
  a function `lnSpec : LoopNParams → … → SegSpec lnF lnE`.
- Negative controls (`in_blk_with`, `out_annot_with`, …) can keep calling
  the raw generator, or use record update.

**Phase 3 (optional): the other 9 light files.** These are Memcpy, Memmove,
Memset, Montymul(Outer), SpikeArrv, SpikeSb, PaddedLoop and LoopD. They
have no heavy call site, so the only gain is uniformity.

## 4. Cost and risk

- **Rebuild.** An edit to a light file recompiles it, which re-runs every
  `vm_compute` VC in it (`Qed ≈ vm_compute`, cfgver-executor). Phase 2
  rebuilds most of Muladd (MuladdParamVC ~10 GB, `-j1`) and the RSA spikes,
  several of which lie OUTSIDE `Results.vo`'s closure (phase-check). Expect
  hours of compile time, not minutes.
- **Soundness: none.** No trusted file changes (`Noninterference.v`,
  `Layout.v`, `*Result.v` statements, `*_instrs`). Blocks are proof-side, and
  `blkValid` is still proved by the same chain.
- **`cbn` lists.** 6 sites in `GenCompose.v` and 2 in `GenProg.v` name
  `gen_seg_contract(_at)` in a `cbn`/`unfold`. A block built by
  `ss_contract` needs `ss_contract` (and the `ss_base*`) in those lists, and
  the match on `ss_exit` must reduce first. Audit all 8 sites.
- **Payoff.** About 90 heavy lines become about 16, and 52 light
  constructions lose a duplicated argument and a hand-written `secLeak`. The
  four-lemma matrix becomes one public lemma. Whether that is worth the
  Phase 2 rebuild is the reviewer's main question.

## 5. Out of scope, but the same disease (a possible PLAN-annotv)

The typed-annotation plumbing around these calls is more duplicated than
the calls themselves:

| helper | copies |
|---|---|
| `liftV` (block-free `AnnotInstr → AnnotInstrV`), identical | 4 Result files |
| `map_snd_combine_seq`, identical | 4 Result files |
| `List.combine (List.seq 0 …)` "block at index i" builders | 19 sites |
| `*_erase` / `*_code` lemma pairs, either `reflexivity` or the same 4-line `map_ext` script | ~14 pairs |
| light `*_annot_with (ob : option BlkAnnot)` / heavy `withBlkV` | 2 + 1 |

A light `annot_with_blocks : (nat → option BlkAnnot) → list AnnotInstr → …`,
a heavy `annotV_with_blocks`, and two generic lemmas (`_erase`, `_code`)
would remove these. The work is independent of SegSpec and the rebuild
profile is similar. Propose separately if wanted.

## 6. Questions for the reviewer

1. Is `SegExit` (offset | fixed return variable) the right closed set, or
   should `ExitRet` take an arbitrary `Term F` plus a publicness proof? Every
   tracked function block uses `term_var "r"`.
2. Should `ss_base` be a variable by construction (C4), or a `Term F` with
   `Hba`/`Hfix` derived from the term's shape? The variable form makes
   `Hfix` structural. The term form is more general and supports no current
   block.
3. Should `xRec` and `xBlk` stay as named definitions (`:= ss_contract
   xSpec`)? Keeping them leaves every VC lemma statement textually unchanged.
4. Is the Phase 2 rebuild worth roughly 75 heavy lines? The alternative is a
   minimal premise-only change: an `Herase` split plus a
   `blkValid_of_fn_seg` corollary for `Hex`, with no light edits, saving
   about 35 lines.
