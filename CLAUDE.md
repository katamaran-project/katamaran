# Katamaran — Claude Code Project Guide

Katamaran is a Rocq/Coq framework for formal security verification of RISC-V PMP
programs. Active development: `case_study/RiscvPmp/CFGVer/`. Commits tagged
`WIP (LLM):` are primarily LLM-generated.

## Skills — where to start

- CFGVer work: the **`cfgver`** hub (routing map); a new program:
  **`cfgver-new-example`**. Topic skills `cfgver-loop-vc`, `cfgver-ghosts`,
  `cfgver-arrays` are name-only, gated by edit content.
- Writing, repairing or understanding a proof script: **`rocq-implementation`**
  (load it BEFORE the first attempt). It is the only route to the tier-2 skills,
  which are listed by NAME only: `bv-pitfalls`, `rocq-pitfalls`, `iris-proofmode`,
  `core-solver`, `core-monads`, `relval-model`, `relval-rewrite-over-secrets`,
  `pred-modalities`, `cfgver-rsolve`, `cfgver-wp2`,
  `cfgver-gen-contract-internals`, `cfgver-endtoend-internals`.
- Tier-1 skills that fire on their own: `cfgver-solve-vc`, `secret-data-walls`,
  `leakage-model-change`, `gmap-pitfalls`, `rocq-timeout-triage` (→
  `rocq-compile-oom`, `cfgver-scaling-diagnostics`), `phase-check`,
  `branch-workflow`. `fresh-session` (name-only) is injected after a PLAN
  phase commit.
- Skills do not load reliably by description; hooks force the important ones
  (a denial names the skill to load — load it, do not work around it).

## Project layout

| Path | Logical name |
|------|-------------|
| `theories/` | `Katamaran` (core framework) |
| `case_study/RiscvPmp/` | `Katamaran.RiscvPmp` |
| `case_study/RiscvPmp/CFGVer/` | `…CFGVer` (active work) |

`_CoqProject` fixes the compilation order. Two layering invariants, each worth
>1 GB or ~40 s: (1) the light files (`Spec`, `Verifier`, `Tables`, `Contracts`,
`GenSegment`, `Example/*`) stay free of Iris / `ShallowExecutor` /
`MicroSail.Soundness`; (2) `Example/Prelude.v` stays free of `EndToEnd`. The
TRUSTED statement surface is `Noninterference.v`, `Layout.v`,
`Example/*Result.v` statements and the `*_instrs` lists. Details:
`case_study/RiscvPmp/CFGVer/CLAUDE.md` (auto-loaded in that subtree).

Toolchain: opam switch `katamaran-8.20-hc` (Coq 8.20.1 + the kernel hash-cons
patch, source `~/src/coq-8.20.1-hc`; ~4× less memory). `.vo`s from the old
`katamaran-8.20` are incompatible: rebuild.

## rocq-mcp workflow

Prefer rocq-mcp over spawning `coqc` (~3 orders of magnitude per iteration):

```
rocq_compile_file(file, mode="vos")                # statements only
rocq_compile_file(file, mode="full", keep_vo=True) # proofs; downstream can Require it
s = rocq_start(file=..., theorem="my_lemma")       # interactive
s = rocq_check(from_state=s["state_id"], body="...")
```

A CFGVer file's dependencies need `.vo`s first (`keep_vo=True`, or
`make -f Makefile.coq <file>.vo`). The rocq-mcp gotchas (false-green `vos`,
preamble mode, stale `.vo` in an open session) are in `rocq-implementation` §1.
rocq plugin: `rocq-golf/review/refactor/doctor/checkpoint/formalize` auto-trigger;
`/rocq:autoprove`, `/rocq:autoformalize`, `/rocq:prove`, `/rocq:draft`,
`/rocq:learn` are suggest-only (autoprove/autoformalize need an explicit go-ahead
and a scope bound).

## Maintenance rules (full protocol + hook details: `.claude/hooks/README.md`)

- Keep this file lean: it loads into every request of every agent.
- New knowledge: symptom→fix to the matching pitfalls / `cfgver-*` skill; rarely
  needed detail to a `references/*.md` under its parent skill; session state to
  memory, never skills; removed text verbatim to `.claude/archive/`.
- Docs travel with code: before committing, grep the skills for every name you
  renamed, removed or moved, and fix the stale reference.
- Before `Write`-ing a new `SKILL.md`, editing a skill `description:`, or editing
  the skill list above: route through `skill-creator` / `skill-routing-maintenance`
  (hook-enforced). Never use `skill-creator`'s `run_loop.py`/`run_eval.py` here.
  A new skill needs a GATE (a hook denial or an injected error string), decided
  together with its content.
- Hooks deny by design (`*.v` edits need `rocq-implementation`; per-file skills;
  git merge/push need `branch-workflow`; `main` is never a push/merge target —
  integrate on `KatamaranRel`). Overrides are environment variables only Emiel
  can set. A denied Bash call loses EVERYTHING in it: one call = an edit OR a
  guarded command, never both.
- Use PIDs, not `pgrep -f`/`pkill -f` patterns (they match their own shell).
