# Archived: cfgver-solve-vc SKILL.md before the 2026-11-10 history trim

Verbatim copy of `.claude/skills/cfgver-solve-vc/SKILL.md` as of 2026-11-10.

````markdown
---
name: cfgver-solve-vc
description: >
  Discharging Katamaran CFGVer verification conditions: the vm_compute +
  solve_vc pattern, residuals (VerificationConditionWithErasure …) and their
  tactics, DebugCFGVerifierContract, a VC reducing to bare False (tight fuel),
  vm_compute diverging (symbolic bv.of_N), a `secLeak` GOAL left open after a
  comparison on private data. Operational side only; the framework reason
  secret data gives False is `secret-data-walls`. NOT for building the contract
  (cfgver-contracts / cfgver-gen-contract).
---

# Discharging CFGVer VCs (`vm_compute. solve_vc.`)

The standard discharge is one line:

```coq
Lemma valid_<prog>_cfg_contract : ValidCFGVerifierContract <prog>_cfg_contract.
Proof. vm_compute. solve_vc. Qed.
```

`solve_vc` is the exported Ltac defined in `CFGVer/Contracts.v` (on top of
`RiscvPmpCFGVerifExecutor` helpers); `Require Import …CFGVer.Contracts`
brings it in.

**Parametric-base VCs need one more tactic.** A `gen_contract_param`/`_rel`
contract (base `term_var "p"`) leaves `solve_vc` with per-instruction
fetch-bound residuals it cannot close (the base register value is a free
`secLeak` `RelVal`, so nothing computes). These are closed by a SEPARATE
tactic, `solve_symbase_fetch` (also in `Contracts.v`), run right after — the
full one-liner for every parametric VC is:

```coq
Lemma valid_<prog>_cfg_contract_param :
  cfg_vc <prog>_cfg_contract_param (cfg_instrs <prog>_cfg_contract_param).
Proof. solve_param_vc. Qed.   (* = intros; vm_compute; solve_vc; solve_symbase_fetch *)
```

`solve_vc` is deliberately NOT specialised for this — it stays a general VC
solver; `solve_symbase_fetch` is the add-on. It applies five evalRel-level
lemmas (`relval_secLeak_bvadd`, `relval_fetch_lower`, `relval_fetch_upper_bare`,
`relval_fetch_upper_add`, `relval_neq_irrefl`). The upper-bound-with-offset
numeric sides are discharged via `Z.leb_le; vm_compute; reflexivity` rather than
`lia`, because with stdpp's gmap Zify instances in scope `lia` mis-handles
`bv.bin` of a literal (see `gmap-pitfalls`). This replaces the old hand-copied
15-line `destruct secLeak … / bv.bin_add_small / lia` tail that used to sit in
every `_param` proof.

Despite the tactic's name, two of those shapes are NOT about instruction fetch —
worth knowing before concluding "the residual is unrelated, the tactic can't
help":

- **Data-access bounds are WIDTH-GENERIC, not always offset 4** (2026-08-05).
  `sep_contract_mem_read`'s bound is `unsigned paddr + bytes ≤ maxAddr`, so an
  `lbu` (`mem_read 1`) leaves an upper bound with goal-side offset **1** and an
  `lh` would leave **2**, where fetch and word accesses leave 4.
  `relval_fetch_upper_bare`/`_add` therefore take the goal-side offset as a
  PARAMETER `A` (`… (v) (A B : Z)` / `… (v) (cbv) (A B : Z)`) rather than
  hardcoding 4 — do not "fix" a width-1 residual by adding a duplicate lemma.
  `_add` carries an extra `0 ≤ A` premise because its no-wrap step bounds
  `bin cbv + bin a` via `maxAddr - A` (written symbolically since 2026-09-08;
  it used to be a literal `1024`).
- **`relval_neq_irrefl` closes a loop-EXIT residual, not a bound.** A loop whose
  exit test is a POINTER COMPARE — `bne a0, a1` with both operands
  base-relative, which is what clang emits for BearSSL `check_scalar`'s byte
  loops — leaves, on the final not-taken iteration, `p+k ≠ p+k → False`. A
  counter-vs-zero loop (`Example/KeyScheduleLoop.v`) never produces this shape,
  which is why it appeared only when the first pointer-walking loop was
  verified. Both `RelVal` cases are immediate (`SyncVal` gives `x <> x`;
  `NonSyncVal` collapses the match to `False`).

**A fourth residual shape used to be listed here and is GONE (2026-07-29,
commit `55421905`): `secLeak` of a constant-offset pc.** It was never "by
design" — it came from a conjunct-ORDER bug in `sep_contract_fetch_instr`
(`CFGVer/Spec.v`), fixed by moving `secLeakvar "a"` after the
`chunk_ptsreg pc (term_var "a")` chunk. `relval_secLeak_bvadd` and the
`relval_fetch_lower` branch that calls it are now believed dead as top-level
`solve_symbase_fetch` alternatives; they were left in place (a dead `solve[…]`
alternative is harmless) and NOT verified dead. Do not re-derive per-proof
workarounds for a leftover `secLeak (c +ᵇ p)` — if one reappears, a contract's
precondition has the ordering bug. See **cfgver-contracts** for the authoring
rule and **core-solver** for the mechanism.

### A residual that looks trivially provable may be post-`solve_evars`

The single most expensive trap in reading a VC. `ValidCFGVerifierContract` is
`safeE (cfg_postprocess …)`, and `postprocess` runs `solve_evars`/`solve_uvars`,
which SUBSTITUTE angelic/demonic variables throughout the tree.  Since
2026-10-01 `cfg_postprocess` is `postprocess ∘ replay ∘ postprocess`, so the
substituted asserts ARE re-offered to the solver once (`replay`); a residual
that still looks trivial after that is genuinely beyond the solver, e.g. a
ring identity whose atoms differ (see core-solver). So the formula
you read in a residual is not necessarily the formula the solver was given. The
tell is a residual that is obviously discharged by an `assumek` sitting directly
above it — as `assumek (secLeak p)` / `assertk (secLeak p)` did for a year.
Before concluding the solver is broken:

1. Reproduce on the SMALLEST example with the same shape, not on the big one.
   For any parametric-base residual that is `SetX2` — one instruction, whole VC
   is a handful of nodes.
2. Reconstruct the world by hand and call the solver on it directly, in
   rocq-mcp preamble mode (`MkWorld <ctx> <pathcondition>` + `Eval vm_compute in
   (combined_solver w C)`). ~20 ms per iteration. If it returns residual
   `[ctx]`, the solver is fine and the printed formula is not what it saw.
3. Only then look at construction order — the pre-`postprocess` form is what
   matters. (`vm_compute` on a RAW `CFG_VC_triple` is pathological, >10 min even
   for one instruction; do not try to dump it.)

## Residual patterns after `vm_compute`

| Residual | Solution |
|----------|----------|
| `VerificationConditionWithErasure (Erasure.eformula_secLeak [bv 0x0] ∧ ⊤)` | `solve_vc.` |
| `VerificationConditionWithErasure ⊤` | `constructor.` |
| `VerificationConditionWithErasure False` | wrong VC — see below |
| `secLeak ?x` left as an open GOAL after `vm_compute. solve_vc.` (not a hypothesis `Hs : secLeak ?x` to `destruct`) | comparison-on-private-data gap — see below, likely not closable per-proof |

## `secLeak` left as a GOAL, not a hypothesis (comparison/relop on private data)

Distinguish this from the destructible-hypothesis pattern (`Hs : secLeak ?x |- _`,
closed via `destruct x as [?|??]; [|destruct Hs]`, the mechanism now packaged
inside `solve_symbase_fetch`'s `relval_fetch_*` lemmas — see above): here the
residual is `|- RiscvPmpSignature.secLeak v` for some
free `v : RelVal _` that has NO existing hypothesis about it at all — an
obligation to *prove* `v` is public, not a case to eliminate.

**Root cause:** `solve_vc`'s automation only derives `secLeak (f t1 t2)`
*compositionally*, from `secLeak t1`/`secLeak t2` already holding
(`instprop_formula_secLeak_binop`, `Contracts.v`). There is no rule for "this
relop's two worlds may legitimately disagree, and nothing downstream needs it
to be public" — i.e. no support (yet) for a comparison used as a pure VALUE on
genuinely private operands. Concretely this fires on `SLTU`/`SLT`-family
instructions (RV32's only carry/borrow-detection primitive, e.g. the standard
`sltu`-based borrow chain a compiler emits for any multi-word/64-bit-on-32-bit
subtraction) when their operands are private register/memory values — every
comparison in every other CFGVer example is instead used as an actual (public)
branch predicate, which is a different, already-supported code path.

**What to do:** if the compared value can legitimately be marked public in the
`reg_spec`/`mem_spec_rel` (`Public`, or pinned with `Known`), do that — the residual disappears. If it genuinely
must stay private (the whole point of the proof), this is **not** closable by
any known tactic combination; it needs the executor/`solve_vc` model extended
with a rule for "case-split on the relop, then show non-interference holds
either way" (tracked in `TODO.md`'s "Botan CT::Mask / 64-bit-subtraction gap",
hit by `precompute`'s real `uint64_t` form — worked around there by scaling the
data to a native 32-bit word so the subtraction never needs a borrow-chain
comparison at all). Diagnostic path: `rocq_start` at the failing lemma,
`rocq_check` with `vm_compute. solve_vc.`, and read the remaining `Goal N`s'
hypothesis lists — a bare `secLeak v` with `v` unmentioned anywhere above it is
the tell.

## When the VC is `False` (or `solve_vc` can't close it)

1. **Inspect instead of guessing:** state the same contract as
   `DebugCFGVerifierContract c` (a `VerificationCondition` instead of `safeE`),
   `vm_compute`, and read the residual formula.
2. **Tight fuel:** a bare `False` deep in the VC often means fuel is too tight —
   it must exceed the executed step count *with slack* (`cmovznz4` needed 35 for
   29 instructions; exactly 29 produced a misleading `False` that looked like a
   missing `secLeak` fact).
3. **Wrong backward-branch offset, if the program has a hand-authored loop:**
   the exact same misleading-`False` symptom, but with fuel already generous —
   a `BNE`/`BEQ` immediate is relative to *that instruction's own address*, not
   the loop body's total length (`key_schedule_loop2` hit this: `-(N*4)` instead
   of the correct `-((N-1)*4)` sent the taken branch to an unmapped address).
   Not an issue for programs translated via `asm_to_ast.py` (it resolves labels
   automatically) — only for loops hand-authored like `countdown`/
   `countdown_mem`/`key_schedule_loop2`. Full convention + worked examples:
   **`cfgver/references/asm-vocabulary.md`**.
4. **Exit mismatch:** a run stops only when the pc equals the contract's ONE exit
   term `cfg_exit` (modulo `peval`); a run that leaves by any other address
   (e.g. a branch past the program when the exit is the fall-through) runs on
   until it hits an unmapped pc or fuel. Cut at the join point, or make it a
   segment (`gen_seg_contract`, one `target`).
5. **Wrong postcondition wiring** in hand-written contracts —
   → **cfgver-contracts**.

## When the TACTIC, not the executor, is slow

Split the cost before guessing: `Time vm_compute` alone, then each stage of
`solve_vc` separately (`Time all: try <stage>`). On the muladd flat program
(2026-09-29) `vm_compute` was 4.5 s and `solve_vc` 79 s, 77 of it in one
`try solve_bv` -- which turned out to be theories/Bitvector.v's
`Tactic Notation "solve_bv" := bv.bv_zify` (zify + lia on every goal),
SHADOWING Contracts.v's same-named Ltac: a tactic notation wins over an
Ltac. The call is gone from `solve_vc` (commit bd3ff6b7; all tracked
examples verify without it). Trap for the measurement itself: a copy of a
tactic pasted into a probe under ANOTHER name is not the same tactic if the
original's name is shadowed -- time the real one.

**A closer leaf (`rv_leaf` / `bv_lin`, `Example/Muladd/MuladdParamClose.v`)
times out in `lia`, a FALSE ground leaf reaches the closer, or true leaves
spend their time translating hypotheses unrelated to the goal → implement
S4** (`plans/PLAN-bv-arith-solver.md`, "S4 closer hardening (C)"): a
precheck that fails a leaf at once when its negation is ground-decidable,
plus a relevance filter that runs `bv_lin` first on only the hypotheses
connected to the goal through shared variables (full context as fallback).
Designed, NOT built: its one motivating case (montymul's false
`q = 0x180 + q`, given 430 hypotheses, `lia` timeout 60 s, 2026-11-05) is
refuted by solver rule S1 since O2. Emiel, 2026-11-09: if the symptom
recurs, do S4 rather than another workaround.

## When `vm_compute` itself hangs

A symbolic (non-literal) argument reaching `bv.of_N` at width 32 does not reduce
and `vm_compute` diverges. In parametric-base contracts, keep the base as
`term_var "p"` and apply `bv.of_N` only to concrete offsets.
````
