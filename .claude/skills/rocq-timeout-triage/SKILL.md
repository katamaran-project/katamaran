---
name: rocq-timeout-triage
description: >
  Triage a Rocq compile / vm_compute / Qed / tactic that runs far past its own
  history, reports "still running... moved to background", or hits a timeout,
  BEFORE waiting longer: killed (→ rocq-compile-oom) vs still running and slow
  (find why cheaply, incl. the CFGVer loop-scaling blowup). Also HOW TO MEASURE
  a Rocq performance question (run-to-run disagreement, contaminating
  vm_computes, one-factor ablations). NOT for a compile still within its normal
  time, or a Coq error message.
---

# Triaging a slow or timed-out compile

Don't bump the timeout and wait. Each step below is cheaper than a second
full-length wait. Evidence behind every rule:
`.claude/archive/skill-history-rocq-timeout-triage-2026-11-10.md`.

## Step 0: killed, or just running?

- **Silently killed** (`Terminated`, `Error 143`, no Coq diagnostic): go to
  **rocq-compile-oom**. The cause is orphans, or a `make -jN` whose per-process
  floor × N exceeds RAM, often right after a checkout or merge.
- **Still running past this file's own history** (`"reason": "timeout"`, or a
  background task far longer than ever before): continue below.
- **"Still running after 120 s, moved to background"** within normal time is
  routine async behaviour. Nothing to investigate.
- **`Stack overflow` at a CFGVer VC's `Qed`** (the tactic finished): it comes
  from depth, not size. The instruction words are ONE variable
  `ty.bvec (32·n)` (Verifier.v `words_ctx`), whose width vm_computes to a
  UNARY nat, and the kernel recurses through it. Above ~250 instructions
  that exceeds the default 8 MB stack. `make` already runs coqc through
  `scripts/coqc-stack.sh` (64 MB, via `Makefile.coq.local`). A bare coqc or
  rocq-mcp's pet does not: use `ulimit -s 65536` there. (PLAN-rsa 5d RESULT.)

## Step 1: find WHICH sentence is slow

Pass `timing: true` to `rocq_compile_file`. Even on a timeout, `top_slowest` and
`last_completed` name the running sentence and the cost of every completed one.
It is almost always one `vm_compute` or one `Qed`, not "the file".

Writing a cost probe (`allocated_words`, the baseline layout, a raw-tree census,
`nc_debug` instrumentation, held-out fits): `references/allocation-probes.md`.
Read it before hand-rolling one.

## Step 1b: wall-clock does not compare across runs

Multi-GB `coqc` processes evict each other's page cache, so wall time depends on
what ran before. An unchanged 3 s file measured 22 / 43 / 32 s.

- For build-layout questions use **peak RSS**: it is deterministic, and it is
  what bounds `-jN`.
- For time, use **user CPU** (`coqc -time`'s `(Xu,Ys)`), never wall.
- Run the variants back to back, never against a number from another day.
- Under ~2× is noise unless controlled. Re-run the unchanged baseline first: if it
  does not reproduce, you are measuring the box.

## Step 1c: ONE heavy `Eval`/`vm_compute` per `coqc` process

Later reductions run against a heap the earlier ones grew. With three per
process, even the SHAPE of a growth curve flipped between runs.

- Put one heavy reduction in each file and run each N or variant as its own
  `coqc`. Share definitions through a `Require Export` file.
- Record `/usr/bin/time -f "RSS=%M user=%U"` per process.
- A/B inside one process only for cheap, equal-sized arms.

## Step 1d: force a stage with a cheap consumer, don't print it

`Eval vm_compute in <stage>` mostly measures the PRINTER (a VC prints at
~100 MB). Since CBV forces the argument anyway, consume it instead:

```coq
Time Eval vm_compute in (SymProp.Statistics.size (postprocess (CFG_VC_triple …))).
```

Sweep the consumer over the stages (`raw` → `prune` → `solve_evars` → … →
`postprocess`): per-stage cost is the delta, and the result doubles as a size
metric. Caveat: `size` scores `error`/`block` as 0 and never counts embedded terms.

## Step 2: construction vs proof search

Run `vm_compute.` then `Abort.` alone. If the blowup is already there, it is the
reduction, not `solve_vc`/`eauto`, and the fixes differ completely.

## Step 3: bisect the parameter you just changed

Time intermediate values (4, 5, 6, 7) with `vm_compute; Abort` and read the
RATIO between consecutive points:

- ratios small and flat or falling: polynomial, so a bigger budget will do;
- ratios steady around 2× per +1: exponential, so attack it structurally
  (**cfgver-scaling-diagnostics**; for the term-size mechanism, **core-monads**).

If two factors grew together, hold one at its fast value and move the other, then
swap.

## Step 3b: ablations — control the intervention

- **A weakening ablation can change the TREE, not just its cost.** Removing the
  solver's facts lets forks it used to kill survive (path explosion).
- **A removal can truncate execution and read as a speedup** (an assert fails, the
  path ends at `error`). Prefer ADDITIVE interventions: adding to a postcondition
  adds assumes, not asserts.
- **Census the structure, not just the clock.** Count node kinds in the raw tree
  (binary, `block`, `block` as a binary child, `error`, `assertk`, `assumek`,
  `angelicv`, `demonicv`, `assert_vareq`, `assume_vareq`, `debug`). Every counter
  except the intended one must stay identical.
- To NAME what grows: diff the multiset of `demonicv` names against those
  eliminated by `assume_vareq`.

## Step 4: hand off

- A killed process or OOM: **rocq-compile-oom**.
- Superlinear scaling in a CFGVer example, or a finding to write up as a durable
  record: **cfgver-scaling-diagnostics** (its mechanism catalogue, and the
  one-factor discipline in full). The usual driver is the live logic-variable
  count `|Σ|`, not term duplication.
- The same shape outside CFGVer, or the executor mechanism itself:
  **core-monads**.
- Polynomial and simply large: a capacity question. Give it more budget or more
  fuel, or report the ceiling. It is not a bug to keep digging into.
