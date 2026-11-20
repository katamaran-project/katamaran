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

**Parametric-base VCs need one more tactic.** A parametric-base
contract (`gen_prog_contract` / `gen_seg_contract`, base `term_var "p"`) leaves `solve_vc` with per-instruction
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
`bv.bin` of a literal (see `gmap-pitfalls`). History of these shapes:
`.claude/archive/skill-history-cfgver-solve-vc-2026-11-10.md`.

Two of those shapes are NOT about instruction fetch, despite the tactic's name:

- **Data-access bounds are WIDTH-GENERIC.** `sep_contract_mem_read`'s bound is
  `unsigned paddr + bytes ≤ maxAddr`, so `lbu` leaves goal-side offset **1**,
  `lh` **2**, fetch and word accesses 4. `relval_fetch_upper_bare`/`_add` take
  the offset as a PARAMETER `A`; `_add` adds a `0 ≤ A` premise (its no-wrap
  step bounds `bin cbv + bin a` via `maxAddr - A`). Don't add a duplicate
  lemma for a width-1 residual.
- **`relval_neq_irrefl` closes a loop-EXIT residual.** A loop whose exit test is
  a POINTER compare (`bne a0, a1`, both base-relative, as clang emits for
  BearSSL `check_scalar`) leaves `p+k ≠ p+k → False` on the final not-taken
  iteration. Counter-vs-zero loops never produce it.

**A leftover `secLeak (c +ᵇ p)` (constant-offset pc)** was the symptom of a
hand-written contract asserting a pure conjunct before the chunk that pins its
variable. The consume scheduler (**core-monads**) now defers such conjuncts, so
if it shows up, suspect the pin test (an evar not seeded via `consume_ev`, or
one pinned to another bare variable) before touching the contract. Don't write
a per-proof workaround.

### A residual that looks trivially provable may be post-`solve_evars`

The single most expensive trap in reading a VC. `ValidCFGVerifierContract` is
`safeE (cfg_postprocess …)`, and `postprocess` runs `solve_evars`/`solve_uvars`,
which SUBSTITUTE angelic/demonic variables throughout the tree.
`cfg_postprocess` is `postprocess ∘ replay ∘ postprocess`, so the substituted
asserts are re-offered to the solver once; a residual that still looks trivial
after that is genuinely beyond the solver (e.g. a ring identity whose atoms
differ, see core-solver). The formula you read is still not necessarily the one
the solver was given. The tell is a residual obviously discharged by an
`assumek` directly above it. Before concluding the solver is broken:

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
`solve_vc` separately (`Time all: try <stage>`). Time the REAL tactic: a copy
pasted into a probe under another name differs if the original name is
shadowed (a `Tactic Notation` beats a same-named Ltac — that is how
`Bitvector.v`'s `solve_bv` once cost muladd 77 s inside `solve_vc`).

**A closer leaf (`rv_leaf` / `bv_lin`, `Example/Muladd/MuladdParamClose.v`)
times out in `lia`, a FALSE ground leaf reaches the closer, or true leaves
spend their time translating unrelated hypotheses → implement S4**
(`plans/PLAN-bv-arith-solver.md`, "S4 closer hardening (C)": a ground-decidable
negation precheck plus a shared-variable relevance filter). Designed, not
built; Emiel (2026-11-09): if the symptom recurs, do S4 rather than another
workaround.

**A true leaf needs TRANSITIVITY between equations whose two sides are both
non-variables** (the solver substitutes only a variable side), e.g.
`ya ++ (c::r) = c'::r'` and `c'::r' = y1 ++ y2` against goal
`ya ++ (c::r) = y1 ++ y2`: an array split before a take on the same value.
`rv_leaf`'s LAST arm, `solve [congruence]` on the original leaf, closes it
(PLAN-rsa 5b, RsaMontymulSq `valid_msb`, 2026-11-17). It runs only when the
stock arms fail, so passing VCs keep their path; sentinels showed no cost.

**An `eexists`/`hnf`/`cbn` over the opened residual tree costs seconds to
tens of seconds → the ERASURE LAYER is being reduced simpl-style.** Every
`inst_eq` atom (from an `eassert_vareq`) walks the valuation and
type-checks each variable occurrence (`inst_eterm`, `nth_error`,
`list_remove`, `Ty_eq_dec`), with no sharing. A closer that opens the tree
with `cbn [Erasure.inst_symprop]` must next run `Contracts.erasure_norm`
(a whitelist `lazy`) and then ONE whole-goal `cbn`, as `solve_mb_vc` and
RsaCcopy's `solve_cc_vc` do. On montymul's mmq goal 7 this took eexists
from 45 s to 0.27 s. A whole-goal `cbn` alone cost 79.5 s, against 4.8 s for
both. Never drop the `cbn`: without it `mb_search` went OOM. Never replace
the whitelist with a blacklist `lazy -[…]`: that OOMed at 7.6 GB.

## When `vm_compute` itself hangs

A symbolic (non-literal) argument reaching `bv.of_N` at width 32 does not reduce
and `vm_compute` diverges. In parametric-base contracts, keep the base as
`term_var "p"` and apply `bv.of_N` only to concrete offsets.
