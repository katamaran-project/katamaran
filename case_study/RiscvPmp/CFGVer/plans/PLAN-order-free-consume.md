# PLAN-order-free-consume: `∗` order must not decide whether a consume succeeds

Status: Phase 1 (T1) DONE GREEN 2026-11-14 (§8). Phase 2 awaits Emiel's OK.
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

Canonical order:
1. **∃ prenex.** `(∃x. P) ∗ Q ↦ ∃x. P ∗ Q⟨wk1⟩`, binders kept in written order. This hoists only through `∗`, never out of an `asn.or` disjunct.
2. **Spatial atoms**, in written order: chunks, plus each `asn.or` as one atom, canonicalised inside each disjunct (`RsaCcopy.v` 252/278 uses `or` in a segment pre/post).
3. **Pure formulas** except `secLeak`, in written order.
4. **`secLeak` formulas**, in written order. This makes the `mmq_inv` rule automatic.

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
- **R4 Formula order inside class 3.** "Written order" leaves the equation-vs-relop order to the author. It is only a residual or cost question, since replay re-offers it.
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
