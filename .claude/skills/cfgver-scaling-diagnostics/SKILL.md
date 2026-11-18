---
name: cfgver-scaling-diagnostics
description: >
  How to run and WRITE UP a CFGVer cost/scaling investigation — pinning down
  which mechanism makes a symbolic-execution example's cost blow up with
  trip count N, distinct from fixing it. Use this when asked to "diagnose",
  "investigate", "figure out the driver", "isolate the cause", or "write up"
  a cost/performance finding for a CFGVer loop or example, or before
  proposing a fix for a scaling wall so the fix targets the right mechanism.
  Covers the catalog of known cost-driver mechanisms (declared-chunk-count
  scaling with N, self-referential symbolic term growth, per-step
  instruction/term density, historically leaked duplicable chunks), the
  `diagnostics/` file convention (a completed causal record, distinct from a
  phased `plans/` document), and — the step most often skipped — how to
  design an ablation that isolates ONE candidate driver at a time instead of
  attributing a compound effect to a single cause. NOT for in-the-moment
  "why is this hanging right now" triage or the exact `allocated_words`
  measurement recipe — both live in `rocq-timeout-triage` (its Step 3
  already states the one-factor-at-a-time principle in miniature; this
  skill is the fuller treatment for when the output is a durable written
  record, not a quick unblock).
---

# CFGVer scaling diagnostics

A *diagnostic* answers "which mechanism, and by how much" for one example. A
`plans/` document answers "what we will build". The diagnostic outlives the fix,
so it lives in `case_study/RiscvPmp/CFGVer/diagnostics/`. Worked example of
everything below: `diagnostics/key-schedule-loop2-cost-drivers.md`.

History (retractions, superseded figures, per-record stage-split notes):
`.claude/archive/skill-history-cfgver-scaling-diagnostics-2026-11-10.md`.

## Read the record before measuring

Half of a new investigation is often already on disk, and a recurrence of a known
driver looks like a fresh one until you compare. Current conclusion per record
(all in `diagnostics/`; each file carries its own retractions):

| file | current conclusion |
|---|---|
| `vm-vs-tactic-split.md` | **Read first.** Every figure is whole-process `allocated_words` of `vm_compute; solve_vc; …`, so it prices a PIPELINE. The executor/tactic split is rig-dependent: measure it with a staged `Admitted` arm. Tactic cost was `inst_symprop`'s `edemonicv` case, (leading `demonicv`/`angelicv` chain) × (widest binder), fixed by `cbn -[Erasure.inst_symprop]`. Cheapest triage: count the leading binder chain with one `Eval vm_compute`. |
| `key-schedule-loop2-cost-drivers.md` | Two axes. Term growth closed (`bop.mulx`, 0.98×). The declared-cell penalty was the LOGIC-VARIABLE count, closed by `gen_contract_rel_classed` (exponent 1.72 → 1.22). The remainder (exp ≈1.22) is unidentified. |
| `lvar-lookup-cost-drivers.md` | A chunk mints ZERO variables and costs a flat 1.289 M words to carry. Its expensive part is LOOKUP DEPTH of its variables (`persist` re-looks-up at every extension). Declared-variable count is quadratic. 91–100% executor. |
| `table-entry-sigma-axis.md` | Per table entry: `env.lookup` on the table's own variables in `persist_itableW`, `3.0261 + 0.08188·D` M words (exactly linear in depth). The total's `|Σ|` quadratic is NOT a table cost. |
| `table-entry-cost.md` | Table-size cost is ~89% CARRYING (no extra VC nodes). The exit overshoot it found is fixed (a declared exit now stops). `pbody`/`pflat`/`pseg` give the right mechanism at 224× too small a magnitude. |
| `branch-refutation-payoff.md` | Refuting against one `wco` entry (`cfdcc92f`) removed the prefix-length quadratic (3544× smaller coefficient). Refutation and sub-table trimming are ORTHOGONAL levers. |
| `prefix-length-cost.md` | Pre-`cfdcc92f`: a live infeasible branch made program length quadratic. Superseded by the record above; the method (pad BEFORE the segment) stands. |
| `composition-payoff.md` | Post-fix, a cut costs 7.10 M, composition is 0.56× the flat VC, break-even ~4.65 trips per cut. |
| `check-scalar-combined-cost-drivers.md` | Combining two loops costs 5.5–18.6× the sum: symbolic-base amplification 2.8–7.2× plus 1.6–2.6× inventory. Read §6.6: chunk count is linear, the superlinearity is `|Σ|`. |
| `check-scalar-loop1-cost-drivers.md` / `-loop2-` | Loop 1's accumulator ~4–6%. Loop 2 is per-iteration DENSITY, accumulation 7.3%. Their own early tables are cross-protocol. |
| `byte-classed-block-payoff.md` | The byte-granular classed block: 1.10× / 1.32× / 1.77× at 2/4/8 cells. Not established as an exponent fix. |
| `word-slicing-payoff.md` | Slicing instruction words off one wide variable: 2.77–2.86×, a constant factor. The shorter program paid off more. |
| `base-k-hunt.md` | Negative results. The finished VC is ≤2.6% of peak heap, so `Base(K)` is TRANSIENT construction state that needs OCaml heap profiling. |
| `ctx-fresh-cost.md` | `ctx.fresh` is 0.32–0.48% and falling. Closed. |
| `arrv-loop-cost-drivers.md` | Angelic AMBIGUITY between same-shape chunks (×2.27, plus ×1.63 for value ∃ trapped under it). Fixed by the `arrv` tag. Also: a ~4.3 s first-VC-in-process warm-up. |
| `havoc-abstraction-payoff.md` | `havoc_regs` removes a per-trip term recurrence (10.7× → flat). |

Driver NAMES transfer between examples; MAGNITUDES do not. Check-scalar's
accumulator is ~5%, while key-schedule's identically shaped one was exponential.

## The core discipline: one axis at a time

The most common error is comparing two variants that differ along more than one
candidate mechanism, then crediting the whole gap to the one you are looking at.

1. **Name every candidate as an axis before measuring** (`chunk-usage: 1 | N`,
   `term-growth: flat | growing`).
2. **Each variant moves exactly one axis** relative to one you already have. List
   every difference between the two before trusting the ratio.
3. **Name variants by their axis-state** (`N-used+growing`), not `DISTINCT`/
   `PADDED`. An arbitrary name hides a second axis.
4. **With clean single-axis readings, compositions are informative.** 2× and 4×
   should compose to ~8×. A mismatch is an interaction, and it is itself a finding.

`rocq-timeout-triage` Step 3 is the one-sentence version.

## Known cost-driver mechanisms

Each line is a way one factor of the executor's cost grows with trip count or
program size. Isolation recipe in *italics*.

- **Logic-variable count `|Σ|`: QUADRATIC, and the biggest per-unit cost.**
  `env.lookup` is a linear walk, so `persist` is `O(H·T·|Σ|)` per extension. The
  per-unit ratio against a chunk grows with `|Σ|` (19.5× at 25, 111× at 153), so
  never quote one without its `|Σ|`.
  - Sources: one `asn.exist` per unpinned spec entry (closed by the classed
    builders, word and byte), per-step demonic variables (OPEN), and instruction
    words (closed by slicing).
  - Levers, in order: a classed builder; pin what need not be existential
    (`PVConst` is ~16–25× cheaper than `PVExist`); share one variable across
    related chunks; fewer, larger symbolic objects.
  - *Hold chunk count and term shape fixed; vary how many distinct variables the
    values project from.*
- **Declared chunk count: LINEAR, cheap to carry, expensive to look through.**
  Carrying one chunk is a flat 1.289 M words. The same chunk with its variables 64
  binders deeper costs several times more. Reduce DEPTH, not the count. Steps are
  an independent co-factor: on a diagonal where both grow, the product reads as
  super-quadratic. The precondition's resource list is asserted once for the whole
  run, so `N` declared cells cost `N` for the entire run. *Vary only whether the
  precondition touches `N` chunks or 1.*
- **Instruction-table size: a per-entry carrying cost**, linear in the depth of
  the table's own variables (`persist_itableW`). Lever: a SUB-TABLE contract or a
  block (**cfgver-contracts**), payoff 1.3–1.9× after the `cbn` fix.
  *Pad BEFORE the segment and start past the filler, so steps stay constant.*
- **Undecidable branch the solver cannot refute.** It used to multiply table
  cost quadratically. Since `cfdcc92f` a formula refuted by one `wco` entry
  collapses. If an infeasible branch survives, everything downstream is executed
  under it.
- **Unrefuted pointer equality at a loop exit: one dead path per trip.**
  `bne A0, A1` with `A0 = p+c₁`, `A1 = p+c₂`: if the solver does not refute
  `c₁+p = c₂+p`, the rest of the program is executed under the dead arm. Residual
  goals obey `A_first + A_second × T_first`.
  - Tells: the cost is POSITIONAL (it depends on loop order); a single loop hides
    it; a concrete base removes it.
  - Design rule: exit on a public pinned COUNTER rather than a pointer compare.
- **Self-referential term growth** (`H := f(H)` across iterations, which is
  different from reading a value twice in one formula): an `O(k)` term at step
  `k`, `O(N²)` total. Levers: a solver rule that keeps the term flat, or
  `havoc_regs`. *Reroute the self-referencing operand to a constant.*
- **Per-step density.** Many chained ops over `PVExist` operands are expensive per
  iteration even at a fixed trip count, with no self-reference at all.
- **Angelic ambiguity among same-shape chunks.** Every match branches per
  candidate, and values defined under the choice survive as ∃ for the closer. Fix:
  a Coq-level index such as `arrv`'s tag (**cfgver-arrays**).
- **Non-short-circuiting `&&` / `List.forallb` in per-step code.** `andb` is a
  function, so `vm_compute` evaluates BOTH arguments. `var_dead` (the dead-variable drop, removed 2026-11-19) paid 22.7× for
  it. Grep per-step code for `&&` and `forallb` and respell them as nested `if`s,
  cheapest first. Check alongside it for an `oc_ok`-style wrapper that builds a
  constructive result only to inspect its constructor (`occurs_check`
  copy-and-discard).
- **Leaked duplicable chunks** (fixed by chunk-GC). Any `is_duplicable` predicate
  in `Sig.v` that is produced fresh per STEP grows the heap by one chunk per step.
  `grep is_duplicable` before ruling it out.
- **Tactic-side binder chain** (fixed). `cbn` used to rebuild each binder's type
  per level. If a staged arm shows a large `solve_vc` share, count the leading
  binder chain first.

## Reliable measurements

`allocated_words` is the metric. The recipe (`OCAMLRUNPARAM='v=0x400'`, an
imports-only baseline, one heavy proof per process, gate on `Finished
transaction`) is in `rocq-timeout-triage`'s `references/allocation-probes.md`.

- **A wrong number is a comparison-design error, not noise.** The same probe run
  twice differs by 0.0008%, so one run per point is enough. Before re-running a
  surprising number, re-examine the denominator, the baseline and the axes.
  Repetition cannot fix a design error, and only launders it.
- **Re-measure the imports baseline on the commit you measure.** It is the same
  across examples but not across commits (it moved +39% in six days).
- **Wall-clock** can be contaminated by the session pausing: read the `u`/`s`
  split. **OS peak RSS** saturates and can point the wrong way. For footprint use
  `top_heap_words`, but it is quantised to ~15% heap steps and blind at the low end.
- **`Time` user CPU** inside one process carries a ~4.3 s first-VC warm-up.
  Compare warm against warm.
- **Price a pipeline stage** with a staged `Admitted` arm, a ~10 s run, before
  attributing a figure to the executor.

### Reading goal state during a diagnostic

Each of these has produced a confidently wrong result here:

- `tac1. tac2.` acts on the FIRST goal only. Use `all:`.
- `all: idtac "X"` prints ONCE whatever the goal count, so it is no counter.
  Count with `all: (let n := numgoals in idtac "count:" n)`. A bare `numgoals`
  sentence always says 1. Dump per goal with
  `all: (match goal with |- ?G => idtac G end)`.
- `Time (all: tac)` is a syntax error. Time `(t1; t2)` instead.
- `n: Show.` does not parse. Use the vernacular `Show n.`, which includes the
  hypotheses: diffing two contexts is how duplicated goals are told apart.

If a tactic "fails" on N goals, confirm which goals it ran on (`all: try tac.`
plus a per-goal dump) before theorising.

## Before proposing a fix

A correct diagnosis does not make a fix worth building. `select_last_k` bought
~12% because a separate quadratic dominated: fix the dominant driver first, then
re-measure. The world-GC's "speedup grows with N" came from dividing by a
superlinear baseline. Before writing a plan, state:

1. the **predicted end-to-end speedup**, at the N you care about;
2. **constant factor or exponent change**, in those words, with both arms on equal
   footing;
3. **is the mechanism still dominant after the fix?** (Amdahl: 40% of cost caps the
   win at 1.7×).

"A constant factor on a non-dominant mechanism" is a legitimate result; record it
as such.

## Common mistakes

- Not gating on `Finished transaction`. A variant that fails to compile reads as
  free.
- More than one heavy `Eval`/proof per `coqc` process.
- Concluding a growth law from two points. Fit on n−1 points and report the error
  at the withheld one. Small-N plateaus have fooled this project repeatedly.
- **Mixing tactic protocols: `Qed` vs `Admitted` is 1.81×**, larger than most real
  findings. Generate the second probe from the first with `sed`, and put a
  PROTOCOL column in every results table.
- **Comparing two commits by editing the working tree.** Build the old arm in a
  scratch copy:
  1. `cp -r case_study/RiscvPmp $OFF/RiscvPmp`.
  2. `git show <old>:…/Verifier.v > $OFF/…`.
  3. Rebuild the light chain there, including every file that `Require`s the
     swapped one.
  4. Measure with `-Q $OFF/RiscvPmp Katamaran.RiscvPmp -R theories Katamaran`.
  5. Re-measure the baseline on both arms.

## Writing the diagnostic file

`diagnostics/<short-name>.md`:

1. a one-sentence causal finding;
2. the experiment: named axes, and a table of variant → change → file;
3. results, with the held-out-point check (a fit without one is a curve through
   its own data);
4. the axes read apart: same-N, one-knob ratios;
5. what it means: the concrete next step;
6. files and reproduction: `ZZ*.v` probes outside `_CoqProject`, plus exact
   commands.

Keep it dense: the causal picture, not the order of attempts.

**When a later measurement overturns an earlier one**, mark the old claim
`RETRACTED <date>:` in place, with one line on what was wrong. Separate "numbers
real, conclusion wrong" from "measurement bad". Say "never requote" for a
quotable wrong figure. Keep the measurements and retract the conclusion. In the
same commit, fix every memory note and `plans/` doc that cites it.

## DON'Ts

- Don't requote a retracted figure: the "+64% superlinear chunk" law, check-scalar
  loop1's 1.0038×/1.0136× or loop2's ~3%, pre-`cfdcc92f` composition numbers
  ("6.4× worse", "~71 trips per cut", "9.19× unknown counter"), lvar-lookup's
  16.1× depth surcharge (now 4.71×), or the `cbn` fix's 9× as a project speedup
  (0–7.4% on real examples). Pre-2026-08-17 absolute figures in
  `key-schedule-loop2` are 3–6× too high. (Archive, "Read these before measuring
  anything".)
- Don't fit `c·H^a·S^b` on corner points of a grid where both grow: it is
  ill-conditioned (it returned a negative exponent), and the missing factor is
  `|Σ|`.
- Don't fund a `ctx.fresh` fix, and don't re-test `base-k-hunt`'s four eliminated
  candidates or `vm-vs-tactic-split`'s eliminated `cbn` constants.
- Don't predict a payoff from the `pbody`/`pflat`/`pseg` rigs (magnitude off
  224×), and don't rest anything on `ZZSeg2C.v` (it does not compile).
- Don't ablate for FOOTPRINT something that merely aliases its bytes. Bound the
  container (one term-node count) before dissecting its contents.
- Don't rank a candidate by code reading alone: two microbenchmarks closed
  `ctx.fresh`, which had been "the recommended next experiment".
