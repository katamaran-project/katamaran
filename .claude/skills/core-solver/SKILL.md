---
name: core-solver
description: >
  Katamaran's core path-condition solver (theories/Symbolic/Solver.v):
  solver_generic / combined_solver, how an assert is discharged or a branch
  refuted against wco (formula_simplifies, formula_refuted_by), the linear bv
  rules S1/S2/S3 (lin_decide, lin_isolate / pick_pref, rng_decide),
  ResimpSecLeak, and the recipe for adding a new solver rule. Name-only; gated
  by path (Solver.v) in the skill-path guard.
---

# Core solver (`theories/Symbolic/Solver.v`)

Framework-wide, under every case study. The monad it runs inside is
**core-monads**. History of every rule here, verbatim:
`.claude/archive/skill-history-core-executor-internals-2026-11-10.md`.

## How a formula is discharged

`solver_generic w C` (~3007) runs three stages in order:

1. `simplify_pathcondition C`: per-formula rewriting (`simplify_formula`). It
   does NOT consult `wco`. `simplify_secLeak` decomposes `secLeak` down to
   variable leaves; `term_val ⇒ true`.
2. `assumption_pathcondition (wco w) C1`: per `wco` entry, first
   `formula_refuted_by F F'` (a hit returns `formula_false`), then
   `formula_simplifies F F'` (first line `formula_eqb hyp fact`, which covers
   `secLeak` and `propeq`).
3. `unify_pathcondition`: eliminates a BARE `var = term` only (`try_unify_eq`).

`combined_solver` (~3053) runs `solver_generic` several times, so a leftover
`formula_true` or `formula_false` clears on a later pass.

- **Both `assume` and `assert` extend `wco` with their residual**
  (`wpathcondition`, `Worlds.v:104`). An undischarged assert per step is a
  quadratic `wco` walk.
- **A manufactured conjunct must be tested against `fact` when it is built**
  (`formula_discharge`). The walk only offers a formula the OLDER entries, so a
  conjunct made mid-walk would never meet the newest one.
- **Refutation shapes:** `simplify_relop`'s `eq` arm yields `formula_propeq`
  with the operands SWAPPED. `formula_refuted_by` therefore matches a `propeq`
  against a `bop.neq` relop in BOTH argument orders. Loop body and loop exit hit
  opposite directions; both are needed.

## A residual was discharged against what was known WHEN IT RAN

`call_contract`/`call_lemma` hand a contract's logic variables over as angelic
evars, and a consumed `∃` adds more. An assert about an evar nothing is known
about yet cannot be discharged, and once `solve_evars` substitutes the evar,
the residual PRINTS as something trivially true. That is a SCHEDULING
problem, not a solver weakness. Since PLAN-consume-scheduler, `consume` defers
such atoms until their evars are pinned (**core-monads**, "Consume
scheduler"). A residual of this shape coming out of a consume therefore points
at the scheduler's pin test, e.g. an evar the caller did not seed through
`consume_ev`, or one "pinned" to another bare variable (PLAN-consume-scheduler R3).

- **Never conclude "the solver is broken" from a printed residual.** Rebuild
  the world and call `combined_solver` on it in a preamble (~20 ms).
- CFGVer's pipeline is `cfg_postprocess = postprocess ∘ SPureSpec.replay ∘
  postprocess`, which re-offers asserts in substituted form.
- The order effects that remain (ties in written order; pattern matches):
  **cfgver-contracts**.

## Linear bitvector arithmetic: S1 / S2 / S3

One linear view, `lin_diff t1 t2 := canon_term (t1 + (−1)·t2)` (peval's own
normal form). Self-tests, positive and negative: `Example/SolverLin.v`.

| formula | order |
|---|---|
| `formula_relop` eq/neq (`simplify_relop`) | `try_lin_cancel` = S1 then S3; None → `simplify_eq` / `simplify_relopb` |
| `formula_propeq` (`simplify_formula`) | `try_lin_propeq` (S1, S3), then `lin_isolate` (S2), then `try_bvadd_cancel_val_propeq`, then `simplify_propeq` |
| relop le | `try_fetch_bound` |

- **S1 `lin_decide`**: `lin_diff` a constant ⇒ decide. No publicness guard
  needed: a constant difference decides the pair in both runs.
- **S3 `rng_decide`**: unsigned intervals of LINEAR FORMS. It decides only,
  never rewrites.
  - `rng_table (wco w)` turns each bv relop fact into seeds on forms
    (`canon_term` per side, M1): an interval `RngIn` or an excluded point
    `RngNe`. A query form matches a seed up to an offset or a negation.
  - Excluded points trim interval endpoints (M2). An ult/ule between two
    non-constants bounds each side by the other's constant bound (M3).
  - M4 `rng_m4`: a fact `a ≤u b` decides `t1 <u/≤u t2` for forms `a + j`,
    `b + k` when neither side wraps, from the interval of `b − a`.
  - `rng_eqb`/`rng_ultb`/`rng_uleb` are `#[local] Opaque` after `End RngE`.
    A `Qed` that converts through one otherwise makes the KERNEL reduce
    `canon_term` on open terms and never finish, while every tactic is
    instant (`rng_decb_sound`, 2026-11-12). Any new decider needs the same.
  - The per-term seeds it replaced: `.claude/archive/old-rng-seeds-2026-11-12.md`.
- **S2 `lin_isolate`**: among bare ±1 variables occurring in no other atom,
  `pick_pref` chooses one and emits `x = ∓(rest)`, so `try_unify_eq` can act.
  In an assert the variable to eliminate is the ANGELIC one a consume
  introduced.
  - `pick_pref` takes the innermost variable with no `secLeakT` fact, or a
    public one whose rest is a constant (a pin). If every candidate is public,
    it falls back to the innermost.
  - The choice is made from the facts known WHEN the equation runs.
    Eliminating a public variable costs the closer:
    - Good order (`secLeak c, k` then `N = k + c`): S2 eliminates the
      never-public N. A later `secLeak N` becomes `secLeak (k + c)`, which
      `secLeakT` decides.
    - Bad order: S2 eliminates `k := N − c`, so the fact becomes
      `secLeak (N − c)`, an opaque hypothesis on a compound term. The goal
      `secLeak N` then reaches the leaf closer.
    - `rv_leaf` (`MuladdParamClose.v`) destructs EVERY RelVal, but it proves
      a `secLeak` goal only by `assumption` or syntactic equality. It never
      unfolds `secLeak` (`projLeft = projRight`) for `bv_lin`, so it fails
      on a TRUE leaf. `unfold secLeak in *; cbn; bv_lin` closes it (probe
      `ZZHoistD0Dbg.v`, 2026-11-15).
  - Ordering is handled in three places:
    - For assumed (produced) assertions, `SHeapSpec.produce` hoists every
      `secLeak` formula to the front of its sep-spine, out of `∃`
      (`asn_hoist`). It does not hoist across `or`/`pattern_match`
      branches; inside a branch it hoists that branch's own spine.
    - In a consume, the scheduler defers a `secLeak` and an equation over an
      unpinned evar alike. Atoms that become ready in the same rescan run in
      WRITTEN order, so a hand-written consumed assertion still states the
      `secLeakvar`s before the equation (`mmq_inv`: `secLeak c, k` then
      `L4 = k + c`, L4 not public).
    - `asn_canon` gives generated segment contracts that order (classes 0/3
      before 1/4, **cfgver-gen-contract-internals**).
  - A rewrite must run BEFORE `try_bvadd_cancel_val_propeq`, and must emit
    peval's normal form (`y + (−1)·s`, never `bvsub`, which no closer handles).
- `try_bvadd_cancel_val_propeq` WEAKENS `c + x = c + y` to `x = y` (either
  argument order) so unification can act; S1 cannot decide that shape.
  `simplify_propeq` does not decompose `bvadd`. It does decompose the injective
  constructors `pair`/`cons`/`bvapp`/`bvcons`.
- `secLeakT` is compositional: a literal, a binop/unop of passing operands, or
  the exact term in `wco`.

## `Resimp`: re-simplify what a substitution touched

`unify_pathcondition` substitutes the old `wco` but never re-simplifies it.
So `secLeak vs` with `vs := x :: r` would stay `secLeak (x :: r)`, and a fact
`x :: r = y1 ++ y2` with `y1 := []` would stay `x :: r = [] ++ y2`. That
leaf is stranded: the goal simplifies to `y2 = x :: r`, and
`assumption_formula` is syntactic, so it never matches.

`solver_generic` returns `C2 ▻▻ resimp_tri ν`. After a non-trivial `ν`, every
old `wco` formula that `ν` touches is substituted, run through
`simplify_formula`, and the parts are appended:

- **Touched** (`resimp_touches`) means `occurs_check` along the Tri.
- **A refuted formula** appends `formula_false`. The next `combined_solver`
  pass turns that into an inconsistent branch.
- **Against an EMPTY path condition:** `resimp1` runs `simplify_formula` at
  `wlctx Σ`, not at `w1`. Every structural split (`[] ++ y`, cons, secLeak)
  still happens, but nothing scans `wco` (`rng_table`, fetch bounds,
  `secLeakT`). Measured against the post-P3 baselines (2026-11-13): LoopI
  1.04×, RsaCcopy 1.02×, Cmovznz4/CSL2 flat. RsaMontymul's mmq is 2.3×
  (198 → 463 s), and all of that is in the CLOSER (`mb_search`/`rv_leaf`),
  not in VC construction (vm_compute + solve_vc ≈ 95 s, unchanged).
  `w1` vs `wlctx` made no difference there. Closer fixes since then
  (single-pass `bv_lin`; `Contracts.erasure_norm`, **cfgver-solve-vc**)
  brought the mmq tactic to 231 s (+92 s Qed) and the whole file
  563.7 → 391.8 s.
- **Dedup:** skip a part equal to the plainly substituted formula, a part
  already appended, and a part already in `wco w1`. Without this, old copies
  double on every later substitution.
- **Soundness:** the parts follow from `wco w1` (`resimp_tri_valid`), so only
  `solver_generic_spec` changes.

It applies to ALL formula kinds. Emiel decided this on 2026-11-13, replacing
the secLeak-only `ResimpSecLeak`. The motivating case is RsaMontymulOuter
`valid_mmb`'s L4 = 0 path.

## Adding a NEW solver rule

Copy from: `try_lin_cancel` (relop eq/neq, decides), `try_lin_propeq` /
`lin_isolate` (propeq), `try_bvadd_cancel_val_propeq` (weakens),
`try_fetch_bound` (relop le, against `wco`).

1. **Dump the real shapes first** on a 1–2 instruction program:
   `Eval vm_compute in (cfg_map <c> (fun p ex P i fl Q => cfg_postprocess
   (CFG_VC_triple p ex P i fl Q)))`. It shows `wco` and the goals together.
2. **Know the normal form.** `t1 <= t2` reaches the solver as `0 <= t2 - t1`,
   and so does an assumed one.
3. **Hook at a `{w : World}` level** (`simplify_relop`'s arm), with `None`
   falling through. Extend `simplify_relop_spec`'s `destruct op` (one branch per
   RelOp).
4. **NEVER return `error` for "cannot decide".** `Some error` means refuted,
   which is unsound and does not fail the build.
5. **Guard cheaply** before any O(|wco|) scan.
6. **`Equations` will not let two type indices meet** ("forced by typing").
   Return non-dependent data (`Z`, `Term Σ ty.int`, `nat`). Use plain
   `Equations` for anything you will `funelim`.
7. **The spec is `instpred d ⊣⊢ instpred F` relative to `wco w`**, so `Some
   empty` for a formula that follows from the path condition is fine.
   `MkBientails`: `constructor`, two intros, an iff.
8. **Prove at `instprop` level and lift once** (`instpred_prop`). No Iris needed.
9. **Decide the publicness guard deliberately.** `formula_relop` has the
   NonSyncVal wall (**secret-data-walls**); `formula_propeq` does not. A rule
   derived from a hypothesis under the same wall needs no guard.
10. **Every arm must peval its input, fall-throughs included.** Formulas from a
    hand-written `asn.formula` arrive un-pevaled (`consume`/`produce` only
    `subst` formulas). If you add a formula constructor, peval in every branch.

### Iteration order (Solver.v costs ~6 min and invalidates everything)

- `rocq_compile_file` cannot build it; use `make -f Makefile.coq
  theories/Symbolic/Solver.vo`. Position-mode `rocq_start` past ~line 2400 times
  out, and the definitions are unreachable from a position state (inner
  `Module Import GenericSolver`).
- **Prototype in a preamble.** `RiscvPmp.Sig` loads there. After `Import
  GenericSolver` you have the real `Formula`, `formula_eqb`, `smart_and`,
  `instpred`, so a whole modified `Equations` block can be cloned under a `zz_`
  name and proved in ~10 s.
- **Match the file in the preamble:**
  - Load `iris.proofmode` (Solver.v parses `rewrite` SSReflect-style: `rewrite
    ?a ?b`, not `?a, ?b`).
  - `Local Set Implicit Arguments` (Solver.v line 67).
  - Pass `DList.instpred_dlist` explicitly (it is not in the typeclass DB
    outside the functor).
  - `uip`/`dependent elimination` are missing; use `Eqdep_dec.UIP_refl_nat`.
- **After the build, unit-test firing** with `Eval vm_compute` on the dumped
  term, plus NEGATIVE cases. Then one real example with a real `Qed`. Then the
  sentinels (**phase-check**).
- Externally the definitions are `RiscvPmpSignature.GenericSolver.<name>`.

### Proof traps

- `cbn [formula_refuted_by]`, never a bare `cbn`: a bare one unfolds
  `formula_eqb` into a match, and `destruct (formula_eqb_spec ..)` then
  abstracts nothing. Tell: a `destruct rop; try discriminate` closes every case.
- `Arguments instpred_formula [w] !fml`: `cbn` unfolds a constructor-headed
  conjunct and `iApply` stops matching. Rewrite with
  `instpred_formula_and'`/`smart_and_spec`. `tauto` cannot see through `∗`.
- Unifying under a definition that pevals a CONSTRUCTOR-headed term times out.
  Prove the lemma for a variable term and `exact` it per branch.
- `now` on a `⊣⊢`-rewritten entailment can time out in pet;
  `apply (bi.equiv_entails_1_2 _ _ H)` is instant.

## DON'Ts

- Don't bring back `drop_pub_zero`: on the RelVal pair `peval` drops a
  cancelled atom itself (archive, "REMOVED 2026-10-31").
- Don't bring back `try_bvadd_cancel` / `try_bvadd_cancel_propeq` /
  `try_isolate_inner`: S1/S2 replaced them
  (`.claude/archive/old-bvadd-rules-2026-11-09.md`).
- Don't chase `key_schedule_loop2`'s blowup through `formula_simplifies`: its
  VC has no relop/propeq node, and that lead is refuted (archive, "Fixed
  2026-07-28").
