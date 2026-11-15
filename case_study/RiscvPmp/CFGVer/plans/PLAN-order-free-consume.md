# PLAN-order-free-consume: `∗` order must not decide whether a consume succeeds

Status: Phase 1 (T1) DONE GREEN e7d92517 (§8). Phase 2 (T2 + 2b + 2c) DONE GREEN be2feac3 (§9). Phase 3 DONE 6e072099 (§10), light-checked only.

**SUPERSEDED (2026-11-15): the next step is in plans/PLAN-consume-scheduler.md (drafted + decided, 884a5687). Resume from ITS handoff.**

**HANDOFF (2026-11-15, after 6e072099).**
- LANDED: Phase 3 (§10). The order rules are RESCOPED to hand-written contracts, not deleted (cfgver-contracts, core-solver, cfgver-solve-vc; archive `.claude/archive/consume-order-rules-2026-11-14.md`); the `asn_canon` class table is in cfgver-gen-contract-internals; `clem_arrv_angelic` is deleted and renamed to `clem_arrv` everywhere tracked. Probes ZZCanon/ZZCanonLint/ZZMmbP2 deleted.
- GREEN (light check only, Emiel "Fold into scheduler"): Verifier, SpecIris (75 s, 8.06 GB), Tables/Contracts/GenContract/GenSegment/Prelude, MuladdParamClose, RsaSpikeArrv (Fail controls still fail), RsaMemcpy. Everything else downstream of Verifier.v is STALE until the scheduler's full rebuild, which is the merge's check.
- NEXT: draft **PLAN-consume-scheduler** (new file in plans/), show it to Emiel, then implement it BEFORE mmoRec (Emiel "Draft and do next"). Design decisions already taken (Emiel, 2026-11-14):
  1. "Consume + produce hoist": consume gets a dynamic agenda; core `produce` gets a STATIC rule that assumes each `secLeak` as soon as its variables are in scope (after its ∃, before chunks, pattern matches and equations), which covers the produce-side rules (secLeak before a match on the same variable, `checked_mem_read`; secLeak before equations, `pick_pref`). With both, no authoring rule is left and `asn_canon` could later retire.
  2. "Rescan after each pin": a PIN (`x = t`, x an unpinned evar, t free of unpinned evars; unpinned = the evar's persisted term is still a bare `term_var`) runs at once; any other pure atom mentioning an unpinned evar is deferred; the agenda is retried after every chunk, pin and pattern_match, and flushed in order at the end.
  3. "Core SHeapSpec.consume" in `theories/Symbolic/Monads.v` (like T1). Proof sketch: generalise `refine_consume` (`Refinement/Monads.v:1806`) to "concrete consume, then assert the agenda" plus one concrete lemma that `assert_formula P` commutes with a `CHeapSpec` action (concrete assert is a plain Prop, `Shallow/Monads.v:1198`). Same for `refine_produce` with the hoist. One full rebuild (needs Emiel's OK) also checks Phase 3's merge.
  Open design points for the PLAN: how the evar list is threaded and persisted (terms vs In-witnesses; `occurs_check` for "mentions"); whether `angelic_binary` (asn.or) carries the agenda into both branches; the order of the end flush; negative controls that must still fail; whether to retire `asn_canon` in the same PLAN.
- WAITING ON EMIEL: review of the PLAN-consume-scheduler draft; OK for its full rebuild.
- NOT IN SCOPE, flagged: raw `asn.chunk_angelic` in MuladdParamLoopD(0/Ang)/MuladdParamTail and the now-redundant `asn_arr_angelic` wrapper in `MuladdParamLoopD.v`; the per-file skill-path-guard does not see Bash `sed -i` on `.v` files (the Phase 3 rename passed it).
- OPEN: the ≈11.5 GB SIGKILL source (§9) is still unidentified.
Branch: `issue/arrv-auto`, as a side trip like PLAN-segspec. It blocks mmoRec (PLAN-arrv-auto, montymul outer loop).
The Coq below is a SKETCH and has not been checked.

Decisions so far (Emiel, 2026-11-14): "Ordering shouldn't matter … solve this once and for all … I don't want proving stuff to involve black magic."
- Chunk fix: "Generic consume".
- Formula canonical order: "Same PLAN now".

## 1. Problem

Contracts carry authoring rules about `∗` order (cfgver-contracts "∗ ORDER MATTERS", core-solver "A residual was discharged against what was known WHEN IT RAN"):

- pure conjuncts go after the chunk that pins their variable;
- an equation goes before the `secLeakvar` of the variable it should eliminate (`mmq_inv`, for S2's `pick_pref`);
- since mmoRec, also: a precise chunk only matches if its input variable was pinned, and pinned to the right TERM.

mmoRec's block consume of `mmb_pre` fails in some orders and passes in others (probe `Example/Rsa/ZZMmo.v`, stand-in pre over `mmbCtx ▻ "a"`, loop post True):

| order (X = x part, R = regs/facts/scratch, YM = precise yv/mv, D = precise dd) | result |
|---|---|
| R·YM, X·R·YM·D, X·R·D | pass |
| R·D, R·YM·D, R·X·D | FAIL |
| R first, angelic dd | pass |
| R first, precise dd with fully fresh outputs (count/end/value) | FAIL |
| angelic arrays: X·Ya·Da·R, R·Ya·Da·X, Da·Ya·R·X | pass (all three) |

X·R·D passes but R·X·D fails. So no static order of CHUNKS fixes it reliably.

## 2. Root causes

### 2a. Chunks: precise matching is syntactic, with an error fallback

`SHeapSpec.consume` (theories/Symbolic/Monads.v, ~1340) sends `asn.chunk c` to `SPureSpec.consume_chunk` (~841):
1. try an exact match;
2. else a precise match, a syntactic `Term_eqb` on the INPUT arguments (arrv: the base; `ptstomem`: the address), with equalities asserted on the outputs;
3. else **`error`**.

Consequences:
- An input that is still an unpinned evar fails.
- An input pinned to a term that is provably but not syntactically equal also fails. With regs first, `d` is pinned through `A4 ↦ d + 4·n` before `n` is known.

`asn.chunk_angelic` goes to `consume_chunk_angelic` (~868). It is the same, except that step 3 is `angelic_list (heap_extractions h)` with `assert_eq_chunk`, which the solver decides.

Shallow `consume_chunk` (theories/Shallow/Monads.v ~504) is fully angelic. Both symbolic variants refine it: `refine_consume_chunk` / `refine_consume_chunk_angelic` (Refinement/Monads.v 1357/1426, heap level 1755/1770, RefineCompat instances 1766/1782). So the precise path is only a symbolic fast path, and its `error` is an incompleteness.

### 2b. Pure formulas: asserted against what is known when they run

A formula ahead of the chunk that pins its variable is asserted about an unconstrained angelic evar. `cfg_postprocess`'s replay usually rescues it, so this costs residuals rather than failures. The equation-vs-`secLeak` order decides which variable S2 eliminates, which decides whether `rv_leaf` can close.

## 3. Design

### T1 (Phase 1): `asn.chunk` falls back to the angelic search

Change one arm, in `theories/Symbolic/Monads.v` `SHeapSpec.consume`:

```coq
      | asn.chunk c =>
          consume_chunk_angelic (subst c ζ)     (* was: consume_chunk *)
```

- Do NOT change `SPureSpec.consume_chunk` itself: `read_register`/`write_register` and others call it (Refinement/Monads.v 1491/1518), and nothing there needs the fallback.
- **Proof:** `refine_consume`'s `rsolve` should pick `refine_compat_heapspec_consume_chunk_angelic` (1782) by itself. Otherwise this is a one-line `iApply`.
- `produce` is untouched.
- **Effect:**
  - On every path that is green today, nothing changes: the exact or precise match hits first and the fallback never runs.
  - Behaviour changes only where a precise miss used to `error`:
    - a pruned branch of an `asn.or` or of an angelic choice (now a heap search instead of an instant error);
    - a negative control;
    - VCs that were previously unprovable.
- **`asn.chunk` and `asn.chunk_angelic` become the same consume.** So `clem_arrv` vs `clem_arrv_angelic` (Verifier.v 207-212) only differ by name (§6 Q2).

### T2 (Phase 2): a canonical order for generated segment contracts

`GenSegment.v` gets a computable `asn_canon : Assertion Σ -> Assertion Σ`. `gen_seg_contract_at` applies it to its WHOLE built pre (`asn_pc_eq ∗ gen_base_bound ∗ extra_pre ∗ gen_regs_at`) and to its post (`post ∗ minimal_pre`). It must be the whole pre: today the register chunks always come after `extra_pre`, so canonicalising `ss_pre` alone would not give a global order.

Canonical order (as first drafted; SUPERSEDED: §7 Q1 moved equations first, §9 moved secLeak to the very front. As built: ∃ prenex → secLeak → bare-var equations → chunks/`or`/`pattern_match` → other pure):
1. **∃ prenex.** `(∃x. P) ∗ Q ↦ ∃x. P ∗ Q⟨wk1⟩`, binders kept in written order. This hoists only through `∗`, never out of an `asn.or` disjunct.
2. **Spatial atoms**, in written order: chunks, plus each `asn.or` as one atom, canonicalised inside each disjunct (`RsaCcopy.v` 252/278 uses `or` in a segment pre/post).
3. **Pure formulas** except `secLeak`, in written order.
4. **`secLeak` formulas**, in written order. ~~This makes the `mmq_inv` rule automatic.~~ Wrong: it broke three loop VCs, see §9.

Scope limits:
- `asn.pattern_match`: no segment contract has one today (the only users are `Spec.v`/`SpecIris.v` function contracts, e.g. `checked_mem_read`'s `secLeakvar "inv"` + `match_bool`, which must NOT be reordered). `asn_canon` is the identity on any assertion containing one. That is documented, and a lint example checks it.
- Function contracts (`Spec.v` SepContracts) and generator contracts (`gen_contract_param`, whose order is fixed by the generator) are not canonicalised.

Why this is not black magic, and why it is sound:
- The contract IS the canonical assertion. The block's VC is proved for it, and its callers consume it. No soundness argument is needed for the reorder itself.
- The heavy readers of the pre's SHAPE need one Iris lemma: `asn_canon_interp : asn.interpret (asn_canon P) ι ⊣⊢ asn.interpret P ι`, proved by induction (∃-hoisting is `bi.sep_exist_r` plus the weakening lemma for `subst`). Each reader then rewrites with it before its existing proof:
  - `seg_pre_placement` (GenCompose ~324, reads conjunct 1);
  - `seg_pre_bound` (~370, conjunct 2);
  - `seg_exit_sync_pub` (~414, the `ExitRet` `secLeak r` conjunct);
  - `blkValid_of_spec`'s `Hfix` (~2411).
- A reader is safe to see a reordered pre exactly because of that `⊣⊢`.

### Order of the phases

T1 first, measured alone. It is the root-cause fix and the only change to `theories/`. T2 is measured on top of it. Each phase attributes its own regressions.

## 4. Phases

**Phase 0: baseline (light, no edits).**
- Record user time and peak RSS for the sentinels (phase-check table), `RsaMontymul.v`, `RsaMontymulOuter.v` and `RsaCcopy.v` (the `asn.or` user). Most numbers are already in memory or the PLANs; re-measure only the missing ones.
- List every `Fail` negative control: 15 non-ZZ files under CFGVer contain `Fail`.

**Phase 1: T1.**
1. Edit `theories/Symbolic/Monads.v` (one arm) and fix `refine_consume` if `rsolve` does not.
2. Build: `make -f Makefile.coq theories/Symbolic/Monads.vo theories/Refinement/Monads.vo`, then the downstream closure. Monads.v invalidates EVERYTHING, so this is in effect a full build (~35–40 min `-j1`, `GATE_JOBS=1`, 1.5× watchdog per file). **Needs Emiel's OK before starting** (merge-gate memory: ask before a full build).
3. Check every negative control. One that now PASSES is read before anything else: either it has become a true lemma (completeness gain, as with RsaSpikeArrv's `rest ++ done`), or it is a soundness alarm. Report each to Emiel.
4. Compare with the baseline. Expected: no change on green VCs. Watch `RsaCcopy` (its `or` branches) and anything with a slow-failing branch.
5. Unit check: the ZZMmo stand-in with PRECISE arrays in the failing orders (R·D, R·X·D) now passes.

**Phase 2: T2.**
1. `asn_canon` plus its lint examples in `GenSegment.v` (light; check with `vm_compute` on mmb_pre and RsaCcopy's pre that the order is as specified). Apply it in `gen_seg_contract_at`.
2. `asn_canon_interp` plus the four readers in `GenCompose.v` (heavy).
3. Rebuild all `SegSpec`/`gen_seg_contract*` users (every loop file and its Result). Compare against the Phase 1 numbers: the produced heap order changes, and so may the angelic search order. A per-file regression past 1.5× stops the phase and is reported, with the alternative order (§6 Q1) as the first thing to try.

**Phase 3: cleanup and docs.**
- Remove the authoring rules T1/T2 made obsolete:
  - cfgver-contracts "∗ ORDER MATTERS" (keep the `pattern_match` exception, now confined to function contracts);
  - core-solver's ordering paragraph;
  - the `mmq_inv` equation-before-secLeak comment.
  Each removal goes verbatim to `.claude/archive/`.
- Merge `clem_arrv`/`clem_arrv_angelic` if Q2 says so.
- Update the memory, and record the new cost numbers in project_compile_cost if they moved.

**Then:** resume mmoRec with `mmb_pre` as written (precise arrays, any order): `valid_mmo`, its negative control, and the rebuild chain in PLAN-arrv-auto.

## 5. Risks

- **R1 Cost on failing paths.** A precise miss now searches the heap. Same-predicate candidates each leave an equality assert. S1/S3 decide most address equalities (constant difference). A residual angelic disjunction is the bad case. It is confined to paths that previously errored, but those include pruned `or` branches.
- **R2 Negative controls** (Phase 1.3). This was decided up front: a newly passing control is never "progress" until it has been read.
- **R3 T2 changes the heap order of every produced segment pre.** Same-tag arrays are already disambiguated by tag (cfgver-arrays "Tags"), so it is mostly harmless. Measured in Phase 2.3.
- **R4 Formula order inside the last class (other pure).** "Written order" leaves the equation-vs-relop order to the author. It is only a residual or cost question, since replay re-offers it.
- **R5 Build cost.** Phase 1 costs one full rebuild. Phase 2 costs every loop file again. The merge gate later costs another.

## 6. Open questions for Emiel

- **Q1 (T2 class order).** Recommended: spatial, then pure, then `secLeak`, as above. With this, `asn_pc_eq` (`a = base`) moves AFTER the chunks, so at a block firing the base is pinned by a register chunk or, after T1, by the angelic search. That is correct, but perhaps slower than pinning it first. The alternative is an extra class 0, "equations `x = t` with `x` a bare ∃/context variable", before the chunks. It is more predictable for pinning but a less obvious rule. My suggestion: start with the simple order and fall back to class 0 only if Phase 2 measures a regression.
- **Q2.** After T1, `clem_arrv` and `clem_arrv_angelic` mean the same thing in consume. Should they merge (delete the `_angelic` constructor; 15 non-probe files use it) in Phase 3, or stay as is?
- **Q3.** Should Phase 1's full rebuild double as the check for the still-uncommitted `MuladdParamClose.v` `bv_lin_rw_in` deletion, or should that be committed separately first?

## 7. Decisions (Emiel, 2026-11-14)

- Q1: **"Equations first"**. The T2 class order becomes:
  ∃ prenex → equations with a bare-variable side → spatial atoms (chunks, `or`) → other pure formulas → `secLeak`.
  "Bare-variable side" means a `formula_propeq`/relop-eq where one side is a `term_var` (a context or ∃ variable). That includes `asn_pc_eq` (`a = base`).
- Q2: **merge** `clem_arrv_angelic` into `clem_arrv` in Phase 3.
- Q3: the `MuladdParamClose.v` `bv_lin_rw_in` deletion is **folded into Phase 1**: checked by its full rebuild and committed with T1.
- **GO for Phase 0 + Phase 1, including the full rebuild.** Report before Phase 2.

## 8. Phase 1 result (2026-11-14): T1 GREEN

- **Edit:** `SHeapSpec.consume`'s `asn.chunk` arm now calls `consume_chunk_angelic` (`theories/Symbolic/Monads.v`). The only proof fallout is `cext_consume` in the same file (one line, `cext_consume_chunk` → `cext_consume_chunk_angelic`). `refine_consume` (`Refinement/Monads.v`) went through UNCHANGED via `rsolve`: 144.9 s user, 3.73 GB.
- **Full rebuild** (`make -j1 TIMED=1 -k`, 115 files, `Results.vo` included): exit 0, no watchdog kill. That includes every negative control in the 15 control files (§4 Phase 0): each still FAILS. None newly passes, so there is nothing to review for soundness.
- **Sentinels** (user s; baseline in brackets): MuladdParamLoopI 38.1 [38.8], CheckScalarParamLoop2 12.1 [12.7], Cmovznz4 15.2 [15.4], RsaCcopy 47.8 [48.9], RsaMontymul 397 [392], MuladdParamVC 277 [305], RsaMontymulOuter 77.5 [77.5]. Peak memory is unchanged to within 0.1%. **R1 did not materialise** on green paths.
- **`RsaMontymulOuter.v` is NOT in `_CoqProject`** (tracked, but outside the build), so it was built by hand: green. Add it to `_CoqProject` when mmoRec lands there.
- **Order check** (probe `ZZMmo.v`, PRECISE arrays): X·Y·D·R, R·Y·D·X, D·Y·R·X all pass (`zz_haserr = false`). Before T1, R·X·D and R·D errored.
- `MuladdParamClose.v`: `bv_lin_rw_in`/`rw_land_ones_in` deletion (Q3) checked by the same rebuild.

## 9. Phase 2 (2026-11-14): T2 with secLeak FIRST

**What was built.**
- `GenSegment.v` §2b: `asn_canon` (flatten to a telescope, hoist ∃ through `∗`, stable insertion sort by class; the identity on an assertion containing a `pattern_match`), applied by `gen_seg_contract_at` to the whole pre and the whole post.
- `asn_canon_interp : interpret (asn_canon a) ι ⊣⊢ interpret a ι` and `asn_canon_interp_ext` (under `extend_to_minimal_pre`), both in `GenSegment.v`.
- Readers rewritten with it. Besides the four of §3 (`seg_pre_placement`, `seg_pre_bound`, `seg_exit_sync_pub`, `blkValid_of_spec`), three more read the shape: `GenCompose.loop_one_trip`, `GenCompose.loop_counter_transfer`, `GenProg.gen_prog_noninterferent`, plus the ImplPre of `Example/CountdownRecResult.v`. The reader pattern is `cbn -[… asn_canon]. rewrite asn_canon_interp. cbn …`.

**First attempt, order of §7 (equations → chunks → pure → secLeak): three loop VCs FAILED**: `D0`, `RsaCcopy`, `RsaMontymul`'s `valid_mmt_loop`. Cause: S2's `pick_pref` (core-solver) decides which variable an equation eliminates FROM THE FACTS KNOWN WHEN THE EQUATION IS ASSUMED. With secLeak last, an invariant's `T = k + c` was assumed before `secLeak k`/`secLeak c`, so S2 eliminated `k` (the innermost unknown-public candidate), and `rv_leaf` could no longer close. (Corrected 2026-11-15, probe `ZZHoistD0Dbg.v`. `rv_leaf` destructs EVERY RelVal. The fact became `secLeak (N − c)`, an opaque hypothesis, and the goal `secLeak N` reached `rv_leaf`, which proves secLeak goals only by `assumption`. It never unfolds `secLeak` for `bv_lin`; core-solver S2 has the details.) The hand-written contracts had always put `secLeakvar c ∗ secLeakvar k` BEFORE the equation, which is exactly what the canonicaliser undid.

**Option (b), considered and dropped: make `pick_pref` order-independent.** Assume and assert share `combined_solver` (`Monads.v` `assert_pathcondition`/`assume_pathcondition`). When an equation runs, a later `secLeak` is not visible yet. In an ASSUME the right choice is "eliminate the variable that will NOT be stated public"; in an ASSERT (an angelic consume), it is the angelic evar. A rule that is right regardless of order would need the solver to know the polarity (assume vs assert) or to look ahead into the rest of the assertion. Neither fits inside `pick_pref` alone. Emiel: "Back to (a)".

**Option (a), built: secLeak first.** The class order is now
0 `secLeak` → 1 equation with a bare-variable side (propeq, relop eq) → 2 chunks, `or`, `pattern_match` → 3 other pure.
It is still a fixed canonical rule, not a per-contract authoring rule: every generated contract states its publicness facts before its equations, which reproduces the convention the hand-written mmt/mmq/D0 contracts followed. Its possible cost: in a consume, a `secLeak` of a not-yet-pinned evar is asserted before the chunk that pins it. That is a residual which replay re-offers, not a failure. Measured below.

**Rebuild (watchdog 1.5× of the post-T1 numbers):**

| file | post-T1 | Phase 2 |
|---|---|---|
| D0 (tactic) | 14.4 | 17.8 |
| RsaCcopy (file, user s) | 48.9 | 59.9 |
| RsaMontymul `valid_mmt_loop` (tactic) | 20.8 | 23.0 |
| RsaMontymul `valid_mmq_loop` (tactic) | 352 | 304.7 |
| RsaMontymul (file, user s; peak) | 563.7; 9.5 GB | 575.4; 10.4 GB (in this file's run-to-run range); its 3 `Fail` controls still fail |

(The first RsaMontymul run was killed by the watchdog against a STALE pre-T1 baseline of 392 s; the post-T1 file total is 563.7 s.)

**Rebuild of every SegSpec user (31 files in `_CoqProject`, plus D0/RsaCcopy/RsaMontymul above): GREEN**, no watchdog kill, every `Fail` control still fails. The apparent 1.3–1.6× slowdowns in that run came from machine contention (load average 3.7). Re-timed on a quiet machine, they were back at their baselines.

**The one regression: `RsaMontymulOuter.valid_mmb`** (outside `_CoqProject`, the base for mmoRec). No error node in the VC. Two leaves fail in `mb_search`: `cons v26 v27 = v27` and `v12 = cons v26 v12`. Probe `Example/Rsa/ZZMmbP2.v`: with mmb's OWN post left in written order (pre and inner blocks still canonical), the VC closes. Cause: `mmb_post` has `∃ y1 y2. arrv "yq" … y1 ∗ arrv "yt" … y2 ∗ VY = y1 ++ y2` (and the same for `VM`). `VY` is a FIXED context variable, so the equation has a bare-variable side and counted as class 1. That put it BEFORE the two chunks, the only things that pin the existentials `y1`/`y2`. The consume at mmb's stop then asserts it about two unpinned evars: exactly the consume-order risk noted under "Equations first".

**Phase 2b (Emiel 2026-11-14, "General binding rule"): the class depends on whether a conjunct mentions an ∃ binder.** `rebuild_k k` counts the binders hoisted so far. `Canon.fm_bound k F` asks, syntactically, whether `F` mentions one of the k innermost variables (`ctx.in_at < k`). A tuple, a record, a user predicate or `formula_prop` counts as mentioning one, which errs toward placing it later. Classes:

| class | atoms |
|---|---|
| 0 | `secLeak` over free variables only |
| 1 | equation with a bare-variable side, over free variables only |
| 2 | chunks, `or`, `pattern_match` |
| 3 | `secLeak` mentioning an ∃-bound variable |
| 4 | equation with a bare-variable side, mentioning an ∃-bound variable |
| 5 | other pure, debug |

So a conjunct over an existential is never asserted before the chunks that can pin it. This is the old authoring rule "pure conjuncts last" (cfgver-contracts), made automatic. Within each group `secLeak` still precedes the equations, so `pick_pref` keeps seeing the publicness facts first (the reason for option (a)). Soundness is unchanged: `isort k` is a permutation for every `k` (`isort_perm`, `rebuild_k_sound`).

**Phase 2b rebuild (quiet machine, user s):** green at ≈1.00× of the post-T1 baselines for every SegSpec user (MuladdParamVC 280.9, RsaCcopy 51.0, PaddedLoop 21.2, the Rsa spikes and mem* files within noise). `RsaMontymulOuter.valid_mmb` is green again (53.8 s). **Except `RsaMontymul.v`: killed by SIGKILL (Error 137), twice**, the second time on a quiet machine, at ≈258 s user and ≈11.5 GB, inside `valid_mmq_loop` (`valid_mmt_loop` had finished in 21.2 s). The killer is NOT identified: the kernel OOM killer (`oom_kill 0` in `/proc/vmstat`, empty kernel log), cgroup `memory.max`/`memory.events`, systemd-oomd, the watchdog (it sends SIGTERM and logs) and ulimits are all ruled out. The green Phase 2 run peaked at 11.26 GB, so the kill is something at ≈11.5 GB.
Cause of the growth: both `mmt_post` and `mmq_post` hold `∃ c0 … (mm_d td c0 … ∗ regs c0 … ∗ c0 = 0)`. `c0 = 0` mentions the binder `c0`, so 2b moved it to class 4, AFTER the chunks. But it is the only thing that PINS `c0`; the chunks before it (the `ln_back eD c0 …` arrv's, matched angelically) are then searched with `c0` unknown.

**Phase 2c (Emiel 2026-11-14, "Do the static pin rule now"): pins go early.** A PIN is `x = t` (either side) with `x` a BARE ∃-bound variable and `t` mentioning no bound variable (`Canon.is_pin`). In a consume it instantiates the evar `x` by unification, so it is class 1, ahead of the chunks it helps match. `VY = y1 ++ y2` is not a pin (its bare side is free, the binders are on the other side) and stays in class 4.
The principle, in one line: **in a consume, run an atom once the evars it needs are pinned, and run every pin as early as possible.** The static classes approximate it from the syntax of one conjunct.

**This is still a static approximation, not order-freedom.** The order in which a contract is WRITTEN no longer matters for a generated segment contract (asn_canon fixes it), but the order the ENGINE runs atoms in still does, and the class table is our guess at a good one. The real fix is a **scheduler inside core `consume`** (`theories/Symbolic/Monads.v`): postpone a pure atom while it mentions an unpinned evar, and apply a pin as soon as its other side is known. That makes the outcome independent of the order for EVERY consume (hand-written contracts, lemma calls), not just generated ones. Cost: a re-proof of `refine_consume` and a rebuild of every case study. Recorded as the follow-up for Phase 3 / a later PLAN; NOT started.

**Phase 2c result (2026-11-14, quiet machine, user s; peak):**

| file | post-T1 | Phase 2 | Phase 2b | Phase 2c |
|---|---|---|---|---|
| RsaMontymul `valid_mmt_loop` (tactic) | 20.8 | 23.0 | 21.2 | 21.3 |
| RsaMontymul `valid_mmq_loop` (tactic) | 352 | 304.7 | killed ≈258 s, 11.5 GB | 287.4 |
| RsaMontymul (file) | 563.7; 9.5 GB | 575.4; 10.4 GB | SIGKILL | **540.0; 9.85 GB**, 3 `Fail` controls still fail |
| RsaMontymulOuter (file, coqc; `valid_mmb`) | 77.5 | red | 76 | 83.0; 6.0 GB (`solve_mb_vc` 46.6 + Qed 25.6), green |

**Rebuild of every SegSpec user under 2c (`make -j1 -k`, 40 files incl. the VC/Result deps): GREEN**, no watchdog kill, every `Fail` control still fails, all at their quiet baselines (MuladdParamVC 279.7, MuladdParamTailVC 127.5, MuladdParamLoopI 38.4, RsaCcopy 50.6, RsaSpikeSub2 28.6, PaddedLoop 21.2). Phase 2 + 2b + 2c committed together.

## 10. Phase 3 (2026-11-14)

**Decisions (Emiel, 2026-11-14):** Phase 3 "Go: docs + merge"; consume scheduler "Draft and do next" (a PLAN of its own, BEFORE mmoRec); probes `Example/ZZCanon.v`, `Example/ZZCanonLint.v`, `Example/Rsa/ZZMmbP2.v` deleted (ZZBvCore/ZZBvRing kept).
- **Docs "Rescope now, delete later".** The "pure conjuncts LAST" rule is only partly obsolete: chunks are order-free (T1) and generated segment contracts are ordered by `asn_canon` (T2), but hand-written contracts (`Spec.v` `SepContract`s, lemma contracts, `gen_contract*` outputs) are consumed as written. So cfgver-contracts, core-solver (two places) and cfgver-solve-vc were RESCOPED to hand-written contracts, not deleted; old text verbatim in `.claude/archive/consume-order-rules-2026-11-14.md`. The `asn_canon` class table, missing from the skills since Phase 2, is now in cfgver-gen-contract-internals. Delete the rule completely when the scheduler lands.
- **Merge, "Fold into scheduler".** `clem_arrv_angelic` deleted from `Verifier.v` and renamed to `clem_arrv` in all tracked `.v` files (14 examples + 3 tracked ZZ probes + the `clem_lemma` contracts). A semantic no-op since T1: `SHeapSpec.produce`/`consume` treat `asn.chunk` and `asn.chunk_angelic` identically. Light check only (Verifier chain, `SpecIris.vo`, RsaSpikeArrv, RsaMemcpy); the full rebuild is the scheduler's. Not in scope: raw `asn.chunk_angelic` in MuladdParamLoopD(0/Ang)/MuladdParamTail and the now-redundant `asn_arr_angelic` wrapper in `MuladdParamLoopD.v`.
