# Removed from .claude/skills/cfgver-gen-contract/SKILL.md, 2026-11-10 (skill trim: history to archive)

## Register specs

Per register `(r, s)` (since PLAN-spec-layer, 2026-10-09; `r : gpr` is x1–x31 —

## Register specs

The old `(r, is_public, option v)` triple is gone: `(r, false, Some v)` read as
"secret" but was public, which is the trap `val_spec` closes.

## Memory-word specs (contract side) / Byte-granular cells

An existential (`Secret`/`Public`) entry costs **one** logic variable, not four: the entry
declares one `ty_xlenbits` variable and the four chunks are byte projections
(`term_word_byte j`) of it. This is a performance decision, measured — four
independent byte variables cost +43% `vm_compute` and +56% `Qed` at 32 bytes, and
turn a VC doubling-slope of 1.02 into 1.39. The general rule behind it: cost tracks
the size of state TRANSPORTED PER WORLD EXTENSION, and `|Σ|` feeds the
`Sub`/`Valuation` rebuilt at every extension — so prefer fewer, larger symbolic
objects even when the small ones have smaller individual terms. The same rule is
why speeding up heap LOOKUP is a dead end (≤7%) while shrinking the heap is not.

## Memory-word specs (contract side) / Byte-granular cells

`gen_contract_rel` itself is deliberately NOT refactored to delegate to the bytes
variant — nine `vm_compute` VC proofs reduce through it, so the duplication is
cheaper than the perturbation.

## The generator call

`instrs` used to be `list AST`; it is `list AnnotInstr` since the AnnotInstr
migration (PLAN-annotinstr.md, Phase 1). This is invisible to every existing
caller: a plain `_instrs : list AST` value (e.g. `cmovznz4_instrs`) still passes
straight in, via a non-Local `Coercion` in `Verifier.v` (`AST -> AnnotInstr`
per-element, plus a second `list AST -> list AnnotInstr` coercion for reusing an
already-typed list wholesale — both needed, see **cfgver-executor**). All six
builders (`gen_contract(_param/_rel/_u/_rel_classed/_rel_bytes)`) took the same
change; the four that compute an exit offset or bound from `length instrs`
switched to `length (strip instrs)`, since ghost entries occupy no address.

## The end lemma / Common case: the `_simple` bridges

The classed bridge's unclassed predecessor `gen_contract_noninterferent_rel_simple`
(over `gen_contract_rel`) was **deleted 2026-08-18** as dead — stage 0 of
`plans/PLAN-unify-generators.md`. Its conclusion was byte-identical to the classed
one's, which is why switching an example between them was a one-identifier change
in each of its two files and never touched the trusted statement surface. Note the
builder `gen_contract_rel` itself was KEPT: it has no example users but 26 rig
users, and is the unclassed control arm for the `|Σ|` cost measurements.

## The end lemma / Common case: the `_simple` bridges

**For the `_rel_*` bridges name the bound:** `eapply
(gen_contract_noninterferent_rel_classed_simple (bound := 164))`. Without it
`?bound` floats until `solve_valid` (last bullet) and the `Hbound` bullet sees an
evar — the old proofs pinned it with `exact Hb` against a literal premise, which
the `fits` premise no longer provides.

## The end lemma / Common case: the `_simple` bridges

Since `plans/PLAN-exit-targets.md` there is no difference between the general and
`_simple` forms regarding exits: `_param_simple` / `_u_simple` are aliases of
`_param` / `_u`, and the `_rel_*_simple` ones are thin delegations onto `_u`.

## CRITICAL — discharge `valid_contract` FIRST, not last

**Scope since `plans/PLAN-exit-targets.md`:** the historical instances involved a
floating exit condition, which no longer exists; `_param` and all `_simple`
bridges now leave only `fuel` floating (VC premise only), so the hazard applies at
most to a direct `eapply gen_contract_noninterferent_u` whose data lists /
`bound` / `fuel` are not pinned by name. The advice below is kept as a cheap
precaution.

## CRITICAL — discharge `valid_contract` FIRST, not last

An `eapply` can leave existential metavariables shared across ALL the goals
(from unifying spec lists / `bound` / `fuel` against the conclusion). Solving the OTHER bullets
first lets their tactics (especially `constructor`) resolve those shared
metavariables to the WRONG instantiation. The symptom is NOT a clean tactic
failure — it's a `Qed` that either **hangs indefinitely** or fails with a
bizarre, ambient-import-dependent error (observed directly: hangs with the
project's Iris/Equations imports in scope, but fails fast with a clean "no
subterm found" error without them — same underlying bug, different symptom
depending on which `rewrite` engine, plain Coq's or transitively-imported
SSReflect's, is active). This cost a multi-hour debugging session that initially
looked like a memory/OOM/environment problem (see **rocq-compile-oom**) before
being traced here.

## CRITICAL — discharge `valid_contract` FIRST, not last

No tracked call site needs this any more (all use `_simple` or name-pinned
`eapply`s); history in `plans/PLAN-exit-targets.md`.

## Whole-program generator form

## Whole-program generator form: `gen_prog_contract` + data specs (2026-10-02)

## Whole-program generator form

The older `gen_contract*` builders and their 7 bridges stay (kept 2026-10-02
for their perf work, e.g. classed existentials).

## Parametric base

proved ONCE for `∀ init_addr`, not per concrete address. **The contract takes no
load address at all** (since PLAN-valid-blk-annot §8.2, 2026-09-28, which dropped
the record's `cfg_init_addr` field): `<prog>_cfg_contract_param` and its
`valid_…` lemma are closed terms, and only the BRIDGE takes `init_addr`, for
the placement valuation and the trusted statement.

**Since 2026-08-18 there is only ONE real implementation, `gen_contract_u`**
(`PLAN-unify-generators.md` stage 3); everything below it is a one-line wrapper.
Which name you *call* is an ergonomics choice, but a change to the contract record
now touches `gen_contract_u` alone.

## Parametric base

  `reg_spec_to_rel` translation *and* fixes `bound = 4·|instrs|`, which is why it
  is worth keeping. **Three arguments** — `reg_specs instrs fl`
  (the exit arguments went 2026-09-25, `init_addr` 2026-09-28); the concrete
  memory list it used to accept was removed (all 15 call sites passed `[]`). Data memory → call `gen_contract_u`.

## Parametric base

  Two things to know. **The win scales with declared cell count**: 3.31× at 32
  cells, but only ~1.19× at 12 — so for a handful of cells it is close to a
  wash. And **the heap order changes** to pinned, then public, then private,
  rather than spec order; `consume` is order-sensitive, so a VC residual shape
  can in principle move. In practice it did not for any of the four migrated
  examples, because their data blocks are homogeneous (all `Secret`),
  which makes the reordering the identity. Expect to have to look only when a
  data block genuinely MIXES pinned/public/private cells.

  There is deliberately **no classed counterpart of `gen_contract_rel_bytes`**.
  For `gen_contract_param` the situation CHANGED on 2026-08-18: it is now itself a
  classed builder, delegating to `gen_contract_rel_classed` at `mem_specs = []`
  (`PLAN-unify-generators.md` stage 1). What stays impossible is classing a
  **non-empty concrete `mem_cell` block** — the two sides' existential widths
  are `mem_class_width (mem_rel_keys L)` and
  `mem_class_width (mem_full_keys (map (concretize_mem ia) L))`, equal only
  propositionally, so the bridge would need a dependent transport across a type
  index (`core-executor-internals` §6; note at `GenContract.v:536`). That case is
  now *unrepresentable* rather than merely unimplemented, since the parameter is
  gone. The deeper reason it could never have worked: a `mem_cell` carries
  ABSOLUTE addresses and the classed block needs base-relative `mem_spec_rel`
  offsets, and you cannot translate one to the other without knowing the base.

## Parametric base

(The `ni_rel_corollary` tactic that used to fold a spec-equality ritual here was
deleted 2026-10-09: the corollary now states the same shallow data as the
parametric theorem, so there is nothing to prove equal.)
