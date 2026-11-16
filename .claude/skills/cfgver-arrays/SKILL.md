---
name: cfgver-arrays
description: >
  Katamaran CFGVer arrays: the arrv chunk (Sig.v), its tags, value lists and
  publicness, the clem_arrv_* ghost-lemma catalogue (Verifier.CLem, soundness
  SpecIris.clemSem), the word ⇄ byte view (regroup, to_bytes / of_bytes), and
  loops over arrays (LoopN template, the suffix form with auto-open /
  auto-close, a read-only array stated with one value). Name-only; gated by content (any RiscvPmp .v edit mentioning
  arrv) in the skill-path guard.
---

# CFGVer arrays: `arrv` and its ghost lemmas

Part of the **cfgver-executor** hub. Ghosts in general (where they run, how
they are interpreted): **cfgver-ghosts**. Loop and block VCs: **cfgver-loop-vc**.
History: `.claude/archive/skill-history-cfgver-contracts-2026-11-10.md`,
"Arrays: the `arrv` chunk …".

## The chunk

`arrv w s t [a; n; e; vs]` (`Sig.v`): n cells of **w bytes** at a, a+s, …,
a+s(n−1), cell i holding the i-th element of `vs : list (bvec 8w)`, and
e = a + s·n.

- w = |s| tiles: words `4 4` / `4 (-4)`, bytes `1 1`. |s| > w is an array of
  structs.
- a, n, e must be PUBLIC (the interpretation is False on NonSyncVal). State
  `secLeakvar` of the count in a loop invariant; the executor does not infer it.
- Ghost lemmas are `Verifier.CLem` constructors (`clem_arrv_*`), written
  `AnnotCLemma (...)` in `ai_ghost_before/after`. Soundness:
  `SpecIris.clemSem`, `SpecIris.clem_arrv_*_sound`.
- The array argument is matched ANGELICALLY.

## Tags

`t : string` is a Coq-level index the Iris interpretation ignores. It tells
same-shape arrays apart in the executor's angelic chunk match; without it every
match among same-shape arrays branches per candidate. It is NOT a logic
variable: a callee would bind that angelically and the ambiguity would return.

- A top-level `DArr`/`DBytes` array's tag is its value name (`gen_data_at`).
- A template takes its arrays' tags as Coq parameters (`LoopN`'s
  `ln_tm ln_tx`, RSA's `sub_mem ta tb`).
- Every lemma names the tag of EACH array it matches or makes: `join w s t1 t2 t`
  (result `t`), `split w s t t1 t2 r` (results `t1`, `t2`),
  all others one `t`, which is kept
  (`flip` included). A seeded array therefore keeps its tag until a `join`
  gives the result another (`join 4 4 th t t`, RsaCcopyGate's header).
- A tag mismatch is a FAILED match, not an ambiguity: the ghost or block
  consume errors.

## Values and publicness

No publicness flag. A public array is `arrv … vs ∗ secLeak vs`. A take hands
publicness to the parts: `vs = x :: r` is a `formula_propeq` (Leibniz on
RelVal), and a lifted op is SyncVal iff its arguments are, so there are no
`_pub` lemma variants. The solver does the hand-off (`Resimp`,
**core-solver**): when unification substitutes `vs := x :: r`, `secLeak vs` is
re-split into `secLeak x`, `secLeak r`. The solver also decomposes
`x' :: r' = x :: r` on the pair, so a syntactic cons keeps its head's identity.

## Catalogue (`clem_arrv_*`)

| lemma | effect |
|---|---|
| `take_first` | `vs = x :: r`; the ONLY take from the front |
| `take_last` | `vs = r ++ [x]` |
| `add_first` / `add_last` | `x :: vs` / `vs ++ [x]` |
| `nonempty` | `arrv a n e vs ∗ a ≠ e ⊢ arrv a n e vs ∗ n ≠ 0` |
| `empty` | `secLeak a ⊢ arrv a 0 a []`; `a` is bound later by an ANGELIC match |
| `empty_at t t'` | `arrv t a … ⊢ itself ∗ arrv t' a 0 a []`: a seed at an existing array's start |
| `empty_elim` | `a = e` and `vs = []` (w ≥ 1); CONSUMES the array |
| `count0` | the same `vs = []` (w ≥ 1), KEEPING the array |
| `drop` | `arrv a n e vs ⊢ True` |
| `flip` | `arrv s a n e vs ⊢ arrv (−s) (e−s) n (a−s) (rev vs)`; `peval_rev` normalises to snoc form |
| `join` | `arrv a n e v1 ∗ arrv e n2 e2 v2 ⊢ arrv a (n+n2) e2 (v1 ++ v2)`; no overflow premise (the count is the length mod 2^32) |
| `split t t1 t2 r` | cut at the count REGISTER `r` holds: `arrv t a n e vs ∗ r ↦ᵣ k ∗ secLeak k ∗ k ≤u n ⊢ r ↦ᵣ k ∗ arrv t1 a k (a+s·k) v1 ∗ arrv t2 (a+s·k) (n−k) e v2`, `vs = v1 ++ v2` (an unrolled loop + its remainder loop, montymul). Two result tags (join's mirror): with one tag the halves are same-shape arrays and every later match on them branches |
| `to_bytes` | `arrv 4 4 a n e ws ⊢ arrv 1 1 a (4 *ᵇ n) e (regroup ws)` |
| `of_bytes` | PATTERN form: `arrv 1 1 a (4 *ᵇ k) e (regroup v) ∗ k <u 2^30 ⊢ arrv 4 4 a k e v`. The bound is needed: ·4 is not injective mod 2^32 |
| `regroup_cons t` | `regroup (x :: r)` ⊢ `x₀ :: x₁ :: x₂ :: x₃ :: regroup r` (slices `clem_word_bytes`, exactly `le_bytes`' take/drop), so a callee taking named header bytes matches |
| `word_of_bytes1 t` | `arrv 1 1 a 4 e [x₀;…;x₃]` ⊢ `arrv 4 4 a 1 e [x]`, a pattern on the slices |
| `of_bytes_any t` | bytes whose value is NOT syntactically `regroup v` (a callee's unnamed output) back to words, with a fresh `v` and `vs = regroup v`; needs `k <u 2^30` |
| `of_bytes_al t` | the same for a count `c` that is NOT syntactically `4 *ᵇ k` but is 4-ALIGNED: `arrv 1 1 a c e vs ∗ c & 3 = 0 ⊢ ∃ v, arrv 4 4 a (c >> 2) e v ∗ vs = regroup v`; no bound premise. For a compiler's `(…) & -4` byte count (montymul's memset, PLAN-rsa 3c) |

When to use which:
- **`empty_at` instead of `empty`** when the seed is also made on a path that
  SKIPS the loop (a `beqz n, ret` guard). There `empty`'s address is never
  pinned and a later `join`'s plain match fails (`Example/Rsa/RsaMemmove.v`
  contract (b)). A loop in the self-call SUFFIX form needs no seeds
  (RsaMemcpy, RsaMemset, RsaMemmove (a), RsaCcopy and the LoopN users
  since P3: no ghosts in the loop at all).
- **`count0` before a retagging `join`**: this empties a source remainder
  so that it can join. In the suffix form auto-close's group 1 does it
  (`count0` on a count-0 array with a unique shape).
- **Back from bytes to a word header:** `empty_at` at the array start,
  `take_first` ×4, `add_last` ×4, `word_of_bytes1`, then `join` with the limbs
  (`Example/Rsa/RsaCcopyGate.v`).

### Word ⇄ byte view

`uop.regroup` splits each cell into its little-endian bytes (`bv.le_bytes`,
memory order). `arrv` regroups words only. The byte count must stay
syntactically `4 *ᵇ k`: a program's `slli k,2` normalises to it, but a word
count that is a ring SUM does not survive (`4·(n+1)` becomes `4 + 4·n`), so
name such a count.

Worked probes with negative controls: `Example/Rsa/ZZArrvCatalogue.v`,
`Example/Rsa/ZZArrvWords.v` (a public header WORD survives a BYTE memcpy).

## Auto-open (PLAN-arrv-auto D3, 2026-11-10, symbolic side only)

Before a LOAD/STORE, `Verifier.auto_open` runs `clem_arrv_take_first w s t`
on the first arrv of the access width that STARTS at `peval (rs1 + sext
imm)`, when no `ptstomem`/`ptstomem_readonly` cell is already there and the
array's count does not peval to `0`. Otherwise it does nothing. It only
chooses the ghost, so the take's premise `n ≠ 0` must still be provable
(from the loop guard). A written `take_first` still works: it runs first,
and the cell it opens then stops the auto-open.

- The matches are syntactic modulo peval, and peval is NOT a normal form
  (`s - c` vs `s + 0xffffffff*c`; TODOS.txt), so a cell or array can be
  MISSED. That only costs completeness, not soundness.
- A take written on one of two same-tag arrays can match the wrong one
  angelically. That is the written CLem's ambiguity, not auto-open's
  (RsaCcopy's done and remaining "dv" arrays, PLAN-arrv-auto "D3 RESULT").

## Auto-close (PLAN-arrv-auto D4, 2026-11-10, symbolic side only)

At the stop of a LOOP VC only (`self = Some _`), before the post is
consumed, `Verifier.auto_close os` runs two groups of ghosts.

1. `count0` on each arrv whose count pevals to 0 and whose (w, s, t) is
   UNIQUE in the heap.
2. For each cell auto-open opened (`os`, newest first) that is still a
   cell, with a same-shape arrv based at `peval (p + s)`: `count0` (if that
   array is count-0 and was not in group 1), then `add_first`.

Ghosts written by hand are not folded.

- **Never let auto ghosts branch.** A `count0` on one of two same-tag
  arrays opens an angelic disjunction. A `vs = []` assumed inside it cannot
  be substituted into an equation assumed before it, which strands a true
  leaf that `rv_leaf` cannot close (RsaMemcpy `valid_ml_loop` in its
  pre-P3 done-array form, "D4 RESULT").

## Loops over arrays

Template: `Example/Muladd/MuladdParamLoopN.v` (suffix form since
PLAN-arrv-auto P3, 2026-11-12). The remaining count n is the only varying
variable; addresses are END − s·n.

- **Suffix form.** The block's pre and post state only the UNPROCESSED
  suffix `arrv … (END − s·n) n END rs`. Fixed: base/end and totals; entry:
  n and the suffix values. Auto-open takes the head, the self-call (a
  non-tail call, **cfgver-loop-vc**) consumes the tail, auto-close folds the
  head back on. No seeds, no done arrays, no ghosts in or around the loop.
- **A read-only array** is stated with the SAME value in pre and post
  (`rM`); an overwritten one is `∃ xs` in the post. Outside the loop, the
  caller's array at its full count IS the suffix at n = total, so a block
  fires on it directly: no hand-over, no `flip`/`join` (Muladd's tail,
  RsaSpikeSub, RsaSpikeNest, whose inner block takes the outer suffix
  whole). Negative controls: `MuladdParamLoopI` c1–c3, `RsaSpikeNest` (1)–(4).
- **The array must start in the heap with the block's tag.** A tag
  mismatch is a failed block consume (see Tags above).
- Ghosts that ARE still needed before a block go in `ai_ghost_after` of
  the instruction BEFORE it: ghosts on an instruction that carries a block
  never run (**cfgver-loop-vc**). After its exit: `ai_ghost_before` of the
  exit instruction.
- Pre-P3 done-array form (seeds, `VM = rev dM ++ rM`, `flip` + `join`):
  `git show 59f4e8d3:case_study/RiscvPmp/CFGVer/Example/Rsa/RsaSpikeSub.v`.
- **Name the bare count as the existential** (cfgver-contracts, "Every
  existential must occur BARE").

## DON'Ts

- Don't make the tag a logic variable: a callee binds it angelically and the
  same-shape ambiguity returns (LoopN was ≈3.7× slower untagged; archive,
  "The values and the tag").
- Don't bring back `arr pub w s [a; n; e]`, the `RgWidth` halfword/doubleword
  regroups, or `_pub` lemma variants (`.claude/archive/arr-removal-2026-10-26.md`).
- Don't bring back `take_cons` (pattern) or `take_any` (angelic): the solver's
  cons decomposition made `take_first` sufficient (archive, "Arrays").
- Don't put an array's seed ghost on the instruction that carries the block: it
  never runs.
- Don't bring back `lockstep` (two same-count arrays, one at its end ⊢ the
  other too): the suffix-form loops left it without users
  (`.claude/archive/arrv-lockstep-2026-11-16.md`, PLAN-arrv-auto P4).
