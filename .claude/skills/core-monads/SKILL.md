---
name: core-monads
description: >
  Katamaran's core generic symbolic-execution monad (SPureSpec / SHeapSpec,
  theories/Symbolic/Monads.v), the generic statement executor sexec
  (theories/MicroSail/SymbolicExecutor.v) and their refinement lemmas
  (refine_<combinator>, theories/Refinement/Monads.v): choice combinators,
  construction-time pruning, ⊢ vs an implicit {w : World}, and why symbolic
  execution gets slow (term duplication, not forking). Name-only; gated by path
  in the skill-path guard.
---

# Core monads, `sexec`, refinement lemmas

Framework-wide, under every case study's own executor (CFGVer's
`sexec_cfg_addr` is **cfgver-executor**). The solver these combinators call is
**core-solver**. History: `.claude/archive/skill-history-core-executor-internals-2026-11-10.md`.

## Two sides

The symbolic `SPureSpec`/`SHeapSpec` and the concrete `CPureSpec`/`CHeapSpec`
expose the SAME named combinators (choice, pattern matching, assume/assert).
Every symbolic combinator has a `refine_<name>` lemma in
`theories/Refinement/Monads.v` stating `ℛ⟦R…⟧ (CPureSpec.<name>)
(SPureSpec.<name>)`, proved in Iris (`refine_bind`, `rsolve`). Changing a
combinator means re-proving its `refine_` lemma and recompiling every case
study.

Don't confuse this `ℛ⟦⟧` layer with CFGVer's own `sexec_cfg_addr`-vs-
`cexec_cfg_addr` refinement (**cfgver-refinement**).

## `⊢` vs an implicit `{w : World}`

`⊢ A` is `Valid A := forall w, A w`, an EXPLICIT Pi. An action with
world-indexed value arguments gets its world from unifying those arguments.
A NILADIC action (no such argument) does not: used bare in a bind, it fails
with "cannot unify `(□(…)) w0` and `World`". **Declare a niladic action with an
implicit `{w : World}`** (`chunk_gc`, `sexec_ghost`). Check whether a `⊢`
neighbour you copy actually takes value arguments.

## Choice combinators (`theories/Symbolic/Monads.v`)

- `demonic_finite F := demonic_list (finite.enum F)` (~431) enumerates EVERY
  value of `F`. `angelic_finite`/`angelic_list` are the existential versions.
- `demonic_pattern_match(')` (~574–618) picks a case with `demonic_finite
  (PatternCase pat)`, then `assume_formula` ties it to the scrutinee. Every
  `if`/`match` desugars through it (`stm_if` is a boolean pattern match).
  - Fast paths exist for uniquely reversible patterns (`pat_var`, `pat_unit`,
    a statically known `pat_union`).
  - Upstream's `term_get_val` fast paths are commented out (~490–571).
- `angelic_pattern_match(')` is the same with `assert_formula`.

**Pruning happens one step after the fork.** Each case's `assume_formula` runs
`combined_solver` at construction time. A contradiction gives `SymProp.block`
(angelic: `SymProp.error`), and the case's continuation is never built. A fork
on a concrete scrutinee therefore costs O(1) per dead case. Scrutinees arrive
`peval`'d (`eval_exp`; `peval_binop'` folds val-val binops, relations
included).

`consume` walks `∗` left to right (`Monads.v:1067`); `call_contract`
(`:1085`) binds a contract's logic variables as angelic evars, pinning only the
`sep_contract_localstore` ones first. Consequences: **core-solver**, "A residual
was discharged against what was known WHEN IT RAN". `consume`/`produce`
`peval_chunk` chunks (`:833,860`) but only `subst` formulas (`:1302,1335`).
`replay` (`:765`) re-runs a finished `SymProp` through the solver; its
`pattern_match` cases are NOT implemented.

## Generic statement executor (`theories/MicroSail/SymbolicExecutor.v`)

`sexec (inline_fuel : nat) : Exec` (~609) is the `Fixpoint` every case study
calls. Its dispatch (~426–490) is a plain match over `Stm` constructors;
`stm_pattern_match` goes through `demonic_pattern_match`.

## Slow or exponential symbolic execution: look at TERM SIZE

The symbolic register store holds raw `Term`s with no sharing. A loop body that
rebuilds a register from k ≥ 2 copies of its old value grows it k^trips, and
every peval, solver pass and the final `vm_compute` pays linearly in term size.
Diagnose by counting per-iteration references to registers holding growing
terms, not by counting branches (those are pruned, above). Worked example:
key_schedule's masking loop (~2.5×/trip), **cfgver-scaling-diagnostics**.

Fix directions, none attempted in core:
- value naming at register writes (SSA-style; `unify_pathcondition` may
  substitute the definition straight back);
- hash-consing;
- loop-invariant VCs (CFGVer's loop blocks do this, **cfgver-loop-vc**;
  `havoc_regs`, **cfgver-ghosts**).

## DON'Ts

- Don't blame `demonic_finite`'s forking for exponential cost, and don't add a
  decidability short-circuit to `demonic_pattern_match'` for it: probes showed
  pruning already covers concrete scrutinees (archive, "Slow/exponential";
  `.claude/archive/term-explosion-diagnosis-correction-2026-07-19.md`).
