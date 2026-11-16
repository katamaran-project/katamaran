# PLAN-segspec: a `SegSpec` record for generated segment blocks

Status: REVIEWED 2026-11-13 (§7): GO with amendments. Phase 0 DONE (§8).
Phase 1 DONE (§9). Pilot DONE (§10). Phase 2 DONE, GREEN (§11).
Cleanup, doc sweep, Phase 3 DONE; restore GREEN (§12).
Branch `issue/arrv-auto`. Written 2026-11-13. The Coq below is a SKETCH and
has not been checked. Where §1–§4 and §7 disagree, §7 wins.

> **HANDOFF (2026-11-13, after review).**
> - The review is in §7: GO with amendments. Emiel asked to start Phase 0.
> - BUILD STATE IS NOT GREEN, from the earlier refactor:
>   - `EndToEnd.vo` is missing.
>   - `GenSegment.vo` and `GenCompose.vo` are older than their sources.
>   - `Example/CountdownRecResult.vo` was deleted.
>
>   Per §7 R1, do NOT restore it separately: the restore (`-j1`, 1.5×
>   watchdog, approved) is folded into the end of Phase 2.
> - Phase 0 DONE, all green (§8).
> - §7 Q1 settled by Emiel: `ExitRet`'s `r_in` is over `F ▻▻ E`.
> - Phase 1 DONE (§9): the record and `blkValid_of_spec` are in the files,
>   and `GenSegment.vo` + `GenCompose.vo` are rebuilt. Nothing uses them yet.
>   Uncommitted, per Emiel.
> - Pilot DONE (§10). `EndToEnd.vo` is rebuilt, and no VC script needed an
>   edit, so Phase 3 is allowed.
> - Phase 2 DONE, GREEN (§11). Haiku did the edits; the main session
>   reviewed them, converted DAng itself, and built every group. Still owed:
>   - deleting the 3 dead lemmas (§2c). They now have no `.v` callers.
>   - the doc sweep (§2c list).
>   - Phase 3. LoopD is already converted.
>   - the remaining restore. Run it ONCE, AFTER the deletion: editing
>     `GenCompose.v` re-stales every heavy Result file again.
> - §12: steps 1–3 DONE (deletion, doc sweep, Phase 3 minus Montymul,
>   which Emiel chose to skip). The restore is GREEN (§12). About 35
>   CFGVer files outside this plan are still stale (§12, end).
>   Uncommitted, per Emiel.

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
| heavy call sites: `blkValid_of_loop_seg` / `_loop_seg_blk` / `_seg_at` | 7 / 7 / 4 = 18, in 7 files (review-corrected; was 7/5/4) |
| sites proving `Hba` by `env.destroy` (split context) | 7 (review-corrected; was 5) |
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

## 7. Review (Opus, 2026-11-13): GO, with amendments

Read against the code at 7f0a21eb. Each finding names its evidence.

**R1. The rebuild is already owed, which settles Q4.** `GenSegment.v`
(11-13 10:57) is newer than every light `.vo`: `CountdownRec.vo` is from
11-11, `RsaSpikeNest.vo` and `MuladdParamLoopD.vo` from 11-12. So every file
downstream of `GenSegment` recompiles, and re-runs its `vm_compute` VCs,
whether or not SegSpec lands.
- Migrating BEFORE that rebuild costs almost no extra compile time.
- Restoring the build first and migrating afterwards pays the cascade twice.
- The premise-only alternative of Q4 saved compile time only by leaving the
  light files alone, so it saves nothing now.

Decision: do NOT restore the build first. The approved restore (`-j1`, 1.5×
watchdog) runs at the end of Phase 2.

**R2. Phase 0's stop rule is wrong.** A failure of probe 1 or 2 does NOT
mean re-proving every VC lemma. Those lemmas are stated against `xBlk`/`xRec`
and closed by `vm_compute` in files that recompile anyway. A non-convertible
`ss_contract xSpec` just means the VC is computed on the new term. The real
risk is a VC script that matches a literal shape (a `change`/`unfold` naming
`term_var "q"`). That is found by a PILOT, not a probe: migrate one light/heavy
pair end to end, with a full compile, before the other sites.

**R3. `Hba` holds by construction, for abstract `F E`.**
- `in_succ X` is `MkIn (S (in_at X)) (in_valid X)` (`theories/Context.v:203`).
- `lookup_at (snoc ι v) (S n) p` reduces to `lookup_at ι n p`
  (`theories/Environment.v:174`).
- So `eq_refl` closes it without unfolding `in_cat_left E`.

This is the strongest argument for the record. Today the 7 split sites need
`env.destroy` because `base` and `base_a` take their `In` proofs from two
separate instance searches. Derived from one `ss_base_in`, they cannot differ.
Probe 3 confirms it mechanically.

**R4. The `cbn`-list risk in §4 is nil.** Of the 8 sites:
- `GenCompose.v:2484/2498` are `solve_step_pre`/`solve_step_post`. They are the
  only two that `unfold c` and so would get stuck on `match ss_exit xSpec`.
  They have ZERO users in tracked files: dead code, removable separately.
- `GenCompose.v:342/386/430` act on `gen_seg_contract_at` directly.
  `blkValid_of_spec` exposes that by destructing `s` first.
- `GenCompose.v:821` is LoopSpec-internal (`gen_loop_contract`).
- The two `GenProg.v` sites (139, 162) act on `gen_prog_contract`, which this
  plan does not touch.

**R5. Count corrections (§1, already applied).** `_loop_seg_blk` has 7 call
sites, not 5: Muladd ×3, RsaCcopyGate, RsaSpikeNestValid ×2, RsaSpikeSub. That
makes 18 heavy sites. 7 sites prove `Hba` by `env.destroy`.

**Answers to §6.**
1. The closed set is right. Optional: type `r_in` over `F ▻▻ E` rather than
   `F`. Nothing requires the exit to be fixed: `blkValid_of_loop_blk` has no
   exit premise, and `Hfix` constrains only the placement. It also drops the
   `in_cat_left`. Either choice is sound.
2. A variable (C4). That is what makes R3 hold, and `Hfix` a rewrite by
   `env.lookup_cat_left` on both sides. A term form supports no current block.
3. Keep `xRec`/`xBlk` named: heavy files, `MkBlkAnnotV xBlk …` and the
   negative controls name them.
4. Yes, the full migration (R1).

**Revised phases (they replace §3's order).**
- **Phase 0:** probe 3 only (`ZZSegSpecProbe.v`, Katamaran core only). Probes
  1 and 2 are informational, not a gate (R2).
- **Phase 1:** the record and the lemma, unchanged.
- **Pilot:** `CountdownRec` + `CountdownRecResult` (the smallest pair; its
  Result `.vo` is missing anyway), compiled in full.
- **Phase 2:** the other 17 heavy sites.
- **Phase 3:** the 9 light-only files, in the same pass, ONLY if the pilot
  needed no VC-script edits.
- **Restore:** the build restore runs at the end of Phase 2 (R1).

## 8. Phase 0 results (2026-11-13, preamble mode, no files edited)

All checks passed in under 100 ms, on the 11-12 `.vo`s (stale against their
sources, but consistent with each other).

- **Probe 3 (the gate): PASS, for abstract `F E` and `x ∈ F`.**
  - `Hba`, i.e. `inst (term_var x (in_succ (in_cat_left E xin))) ι.["a"↦v]
    = inst (term_var x (in_cat_left E xin)) ι`, closes by `reflexivity` and
    as `fun v iota => eq_refl`.
  - `Hfix` closes by `eq_trans (env.lookup_cat_left xin fx e1)
    (eq_sym (env.lookup_cat_left xin fx e2))`.
  - `ExitRet`'s `Hea` has the same shape as `Hba`.
- **Probe 1 (informational): PASS.** With `qF : "q" ∈ outF := _`, the
  following holds by `eq_refl`:
  `outRec = gen_seg_contract (term_var "q" (in_cat_left outE qF))
  (term_var "q" (in_succ (in_cat_left outE qF))) outer_instrs 56 20 [] out_pre out_post`.
- **Probe 2 (informational): PASS.** `subRec` is `eq_refl`-equal to
  `gen_seg_contract_at` over derived `q`/`r` terms, with the precondition
  `asn.sep (asn.formula (formula_secLeak (term_var "r" (in_succ …)))) sub_pre`.
  So `secLeakvar "r"` is exactly the conjunct `ss_contract` would add, and
  `seg_exit_sync_pub` applies to it unchanged.

Consequence: the derived contracts are convertible with today's, so the VC
lemmas re-check by conversion. The remaining risk is only what the pilot
tests: a VC script matching a literal shape.

Not covered: these probes used the derived TERMS directly, not a `SegSpec`
literal through `ss_contract`'s `match`. On a closed record literal that
match reduces by ι-reduction; Phase 1's first check confirms it.

## 9. Phase 1 results (2026-11-13)

- **Added to `GenSegment.v`** (after `gen_seg_contract`):
  - `SegExit F E`, with constructors `ExitOff target` and
    `ExitRet r {r_in : r ∈ F ▻▻ E}`.
  - `SegSpec F E`, with fields `ss_base_var`, `ss_base_in : x ∈ F`,
    `ss_exit`, `ss_code`, `ss_fuel`, `ss_regs`, `ss_pre` and `ss_post`.
  - The derived `ss_base`, `ss_base_a`, `ss_contract` and `ss_blk`.
- **Added to `GenCompose.v`** (after `blkValid_of_loop_seg_blk`):
  `blkValid_of_spec s LV L Hcode Herase Hv : blkValid (ss_blk s)`.
  - Its premises are the same three as `blkValid_of_seg_at_blk`'s
    non-structural ones.
  - It discharges `Hba`/`Hfix`/`Hex` internally:
    - `Hba` by reflexivity.
    - `Hfix` by `env.lookup_cat_left`.
    - `Hex` by `hex_of_offset_exit` (`ExitOff`) or by `seg_exit_sync_pub`
      (`ExitRet`).
- **`MkSegSpec` needs the `&` bidirectionality hint** (`Arguments MkSegSpec
  {F E} & …`). Without it, a literal ascribed `: SegSpec subCtx [ctx]`
  fails to unify `Assertion (subCtx ▻ "a")` against
  `Assertion (?F ▻▻ ?E ▻ "a")`, because `▻▻` does not invert.
- **Checked interactively, all by `eq_refl`**, on literals rebuilt from
  `RsaSpikeNest` and `RsaSpikeSub`:
  - `ss_contract outSpec = outRec` and `ss_blk outSpec = outBlk`.
  - `ss_contract subSpec = subRec` and `ss_blk subSpec = subBlk`.

  This also confirms that §8's ι-reduction of the `match` goes through.
- **Build:**

  | file | user (s) | baseline (s) | max RSS (GB) |
  |---|---|---|---|
  | `GenSegment.vo` | 11.9 | 10.2 | 4.7 |
  | `GenCompose.vo` | 27.6 | 25.0 | 7.4 |

## 10. Pilot results (2026-11-13)

- **Light side:** `CountdownRec.v` gained `cdSpec : SegSpec cdRecCtx [ctx] :=
  MkSegSpec "q" (ExitOff 8) cd_instrs 4 [] cd_rec_inv cd_rec_post`, with
  `cdRec := ss_contract cdSpec` and `cdRecBlk := ss_blk cdSpec`.
  - The VC lemma and the negative controls are unchanged.
  - `solve_param_vc` goes through `ss_contract`'s `match` as is.
- **Heavy side:** `cdRecBlk_valid` is `exact (blkValid_of_spec cdSpec
  (List.map AST_AnnotInstrV cd_instrs) _ (map_aiv_instr_AST _) eq_refl
  valid_cd_rec)`. It was checked interactively first (9 ms).
- **Builds, user CPU:**

  | `.vo` | user (s) | baseline (s) |
  |---|---|---|
  | `CountdownComposed` + `CountdownRec` | 15.4 | 17.4 |
  | `EndToEnd` | 42.8 | 40.8 |
  | `CountdownRecResult` | 22.2 | 19.0 |

- **Watchdog for the rest:** a per-file watchdog limits each `coqc` to
  `max(1.5×b, b+10)` user seconds, with `b` taken from
  `per-file.tsv` / `rsa-final-per-file.tsv`.
  - `RsaSpikeNest` and `RsaSpikeNestValid` have no baseline in either table,
    so they get 120 s.

## 11. Phase 2 results (2026-11-13)

**Who did what.**
- A Haiku subagent did the edits: 17 files, 106 tool calls, 8 min.
- The main session then:
  - reviewed the whole diff;
  - converted the one site the brief had mislabelled (`dAng_valid`, light
    side `MuladdParamLoopDAng.v` → `dAngSpec`), plus a comment in
    `RsaSpikeNestValid.v`;
  - ran every build itself. Haiku ran none.

**The brief named the wrong file.** It listed `MuladdParamLoopD` where
§3 says DAng. Haiku therefore converted LoopD, which is a Phase 3 file and
harmless here. It also flagged that line 78 is `dAng_valid` and skipped it.

**The edits.**
- Light side: each block is now `xSpec := MkSegSpec "q" (ExitOff t | ExitRet
  "r") code fuel regs pre post`, with `xRec := ss_contract xSpec` and
  `xBlk := ss_blk xSpec`.
  - Split blocks: `lnSpec`, `inSpec`/`outSpec` and `cclSpec` are
    `SegSpec F E`.
  - ExitRet blocks (`subSpec`, `sub2Spec`, `fnSpec`, `ccfSpec_g`) dropped
    `secLeakvar "r" ∗` from their pre.
  - The negative controls and VC lemmas are unchanged. They still call the
    raw generator, or `g_contract_of`.
- Heavy side: every site is `exact (blkValid_of_spec xSpec LV _ Hcode Herase
  Hv)`. The `Hba`, `Hfix` and `Hex` premises are gone, and so are the
  `env.destroy` bullets.
  - `Herase` is `eq_refl` for `liftV`/`AST_AnnotInstrV` lists, and the
    file's `x_erase` lemma otherwise. The old `eq_ind_r` wrapping is gone.

**Builds.** All `make -j1`, under the per-file watchdog. There were no
kills, and every `.vo` is newer than its `.v`.

| group | files | user total (s) |
|---|---|---|
| CheckScalar | Loop1, Loop2, Param, GenProg, VC, Result | 91.6 |
| Muladd | D, DAng, D0, G, N, I, K, M, Tail, Param, TailVC, VC, Result | 570.1 |
| RSA | Sub(+Result), Sub2(+Result), Nest(+Valid), Ccopy, CcopyGate(+Result) | 222.7 |

**What remains.** A `git grep` finds no `.v` caller of
`blkValid_of_seg_at`, `blkValid_of_loop_seg` or `blkValid_of_loop_seg_blk`
outside `GenCompose.v`. `blkValid_of_spec` itself uses
`blkValid_of_seg_at_blk`, so that one stays.

Docs that still name the three:
- the `cfgver-loop-vc` skill (l.9, 111–112, 157, 166);
- the `cfgver-gen-contract-internals` skill (l.83–86);
- `CFGVer/CLAUDE.md`, the GenCompose row;
- `REFACTORING_STATUS.md` l.42–45.

The older plans (PLAN-rsa, PLAN-arrv-auto) are history and stay as they are.

## 12. Cleanup, Phase 3, restore (2026-11-13)

**Step 1, §2c deletion.** `blkValid_of_seg_at`, `blkValid_of_loop_seg`
and `blkValid_of_loop_seg_blk` are gone from `GenCompose.v`.
`blkValid_of_seg_at_blk` stays: `blkValid_of_spec` uses it. GenCompose.vo
GREEN, 27.09 s.

**Step 2, doc sweep.** Updated:
- the `cfgver-loop-vc` skill (description, the wrappers bullet, the worked
  example, the LoopN line). It is name-only, so no routing eval was needed;
- the `cfgver-gen-contract-internals` skill (the Validity paragraph);
- `CFGVer/CLAUDE.md` (GenSegment row: `SegSpec`; GenCompose row:
  `blkValid_of_spec`);
- `REFACTORING_STATUS.md` (a new Completed §3; the old Next item removed).

**Step 3, Phase 3.** Converted, each one checked `eq_refl` against its old
raw form (except `cpyRec`, which is left to the compile because the
`Fail` Goals in the file made pet run out of memory):

| file | specs |
|---|---|
| RsaMemcpy | `mlSpec` (Off 24, fuel 16), `mfSpec` (Ret) |
| RsaMemset | `mslSpec` (Off 16, fuel 12), `mfsSpec` (Ret) |
| RsaMemmove | `mvlSpec` (split), `mvfSpec` (Ret), `mwlSpec`, `mwfSpec` (Ret) |
| RsaSpikeArrv | `cpBlk` (inline `MkSegSpec`), `clSpec`, `mcSpec` |
| RsaSpikeSb | `sbSpec`, `cpySpec` |

Left raw, by decision:
- `RsaMontymul` and `RsaMontymulOuter`. Emiel: skip them, and leave them
  to montymul's own P3 migration. `RsaMontymul.vo` has been stale since
  ccae0b54, and `RsaMontymulOuter` is not in `_CoqProject`.
- `PaddedLoop`. `plLink` is a `cfg_vc` link, not a block.
- The negative controls (`*_blk_with`, `*_contract_of`, `Fail` Goals) and
  the top-level links (`cdLink`, `dLink`, `plLink`).

**Step 4, the restore.** `make -j1` under the per-file watchdog. The
targets are GenProg, the 7 heavy Results/Valid files (CheckScalarParam,
CountdownRec, MuladdParam, RsaCcopyGate, RsaSpikeNestValid, RsaSpikeSub,
RsaSpikeSub2) and the 5 Phase 3 files. RESULT: GREEN. All 13 compiled,
there were no watchdog kills, and every `.vo` is newer than its `.v`. Total:
user 226.8 s, wall 296.5 s, peak RSS 7.4 GB. `cpyRec`'s VC passes in the
compile.

**Stale but outside this plan.** A `make -n` over every CFGVer `.vo` also
lists about 35 files this plan never touched, staled by the Phase 1
`GenSegment.v` edit through `Prelude`/`GenProg`: Results.v, the BearSSL,
Aes and CheckScalarPtr examples, and the basic examples with their Results.
The restore did NOT rebuild them; that is near-full-build scope, which
needs Emiel's go-ahead.
