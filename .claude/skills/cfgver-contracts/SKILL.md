---
name: cfgver-contracts
description: >
  Katamaran CFGVer contracts in general — what a CFGVerifierContract IS and how to
  write one by hand. Use when asking about the contract record and its fields
  (cfg_placement, cfg_exit — the single exit address term —,
  cfg_precondition, cfg_instrs, cfg_fuel, cfg_postcondition), choosing the logical
  context Σ ([ctx] concrete vs ["p"∷ty_xlenbits] parametric base), why a contract
  carries no load address (cfg_init_addr is gone; the bridges take init_addr),
  ValidCFGVerifierContract / Valid_CFG_VC / DebugCFGVerifierContract,
  or hand-writing a contract without the generator (as for
  cmovznz4_cfg_contract_param) — including the assertion vocabulary: ↦ᵣ / ↦ₘ
  points-to, asn.exist, secLeakvar (leak permission for public values),
  asn_init_pc, and base-bound formulas. NOT for the gen_prog_contract generator's
  register and data specs (cfgver-gen-contract) and NOT for discharging VC residuals (cfgver-solve-vc).
---

# CFGVer contracts in general

What a contract *is*, independent of the generator (`gen_prog_contract` /
`gen_seg_contract`, **cfgver-gen-contract**). Definitions in `CFGVer/Contracts.v`. Related:
loop contracts and blocks **cfgver-loop-vc**; arrays (`arrv`) **cfgver-arrays**;
annotations **cfgver-ghosts**. History:
`.claude/archive/skill-history-cfgver-contracts-2026-11-10.md`.

## The record

```coq
Record CFGVerifierContract {Σ} :=
  MkCFGVerifierContract
  { cfg_placement     : Term Σ ty_xlenbits
  ; cfg_exit          : Term Σ ty_xlenbits
  ; cfg_precondition  : Assertion (Σ ▻ "a" ∷ ty_xlenbits)
  ; cfg_instrs        : list AST
  ; cfg_fuel          : nat
  ; cfg_postcondition : Assertion (Σ ▻ "a" ∷ ty_xlenbits ▻ "an" ∷ ty_xlenbits)
  }.
```

| Field | Meaning |
|---|---|
| `Σ` | logical context: `[ctx]` for a concrete contract; `["p"∷ty_xlenbits]` for a parametric base (the base is then `term_var "p"`) |
| `cfg_placement` | where the code sits, as a **term**: `term_val … (bv.of_N ia)` concrete, `term_var "p"` parametric |
| `cfg_exit` | the ONE exit address, as a **term** (usually `exit_of_off p off`, `Tables.v`). A run stops exactly when pc = exit (except at the entry step) |
| `cfg_precondition` | "a" is the start pc. A parametric contract must also include the base bound `unsigned p + size ≤ lenAddr`, or fetch bounds are unprovable |
| `cfg_instrs` | the program, a plain `list AST` placed at `cfg_placement` |
| `cfg_postcondition` | `consume`d when the pc reaches the exit, with `"an"` bound to `cfg_exit`. The soundness bridge hands it back to the caller, which is what makes two segment contracts composable. `asn_no_post` for an ordinary whole-program contract |

- **No load address.** A contract says where its code is only through
  `cfg_placement`. The end-to-end bridges take `init_addr` themselves and link
  it by `inst (cfg_placement c) ι = SyncVal (bv.of_N init_addr)`, so a
  parametric contract is a CLOSED term.
- **Annotations are tool input, not specification.** The VC is `cfg_vc c a`
  over an annotated copy `a : list AnnotInstr`; `strip a = cfg_instrs c` is a
  premise of the soundness bridge, so a VC over the wrong `a` proves nothing
  usable. A plain `list AST` coerces to `a` (**cfgver-ghosts**).
- **The exit is stored once.** The end-to-end stage relates it to the trusted
  statement's literal `exit_addr : N` through `HexitFaith : etable_rel
  (SyncVal (bv.of_N exit_addr)) (cfg_exit contract) ι`, discharged by
  `etable_faith_exit_of_off` (`TablesRel.v`; the generator bridges do it
  internally).

## Validity

```coq
(* Contracts.v -- THE VC, over an annotated copy `a` of the program *)
Definition cfg_vc {Σ} (c : @CFGVerifierContract Σ) (a : list AnnotInstr) : Prop :=
  cfg_map c (fun p exits P _ fl Q => Valid_CFG_VC p exits P a fl Q).
(* Valid_CFG_VC p exit P i fl Q := safeE (cfg_postprocess (CFG_VC_triple p exit P i fl Q)),
   cfg_postprocess = postprocess o SPureSpec.replay o postprocess. *)

(* Validity.v (heavy, small; re-exported by EndToEnd.v) -- the SEALED
   property, built only via ValidCFGVerifierContract_intro / solve_valid *)
Definition ValidCFGVerifierContract {R} (c : @CFGVerifierContract R) : Prop :=
  exists LV : list (AnnotInstrV blkValid),
    cfg_vc c (map eraseV LV)
    /\ map aiv_instr LV = cfg_instrs c.
(* The witness is TYPED: each block carries its blkValid proof (vb_ok). *)
```

Every bridge takes this (`EndToEnd.v`, `GenCompose.contract_run`). A loop's own VC is `cfg_vc_loop` (**cfgver-loop-vc**).

- **Block-free program:** `solve_valid <VC>`.
- **Program with blocks:** write its `LV` in the heavy Result file (blocks as
  `MkBlkAnnotV b b_valid`) and use `@ValidCFGVerifierContract_intro _ c LV`
  with `[exact <light VC> | reflexivity]`. The light VC over the erased literal
  is accepted BY CONVERSION (`Example/CountdownRecResult.cdLink_valid`).
  `annotsValid` exists only on the way out (`_elim`, via `annotsValid_of_V`).
- **Discharge:** `Proof. vm_compute. solve_vc. Qed.` Residuals and failure
  modes: **cfgver-solve-vc**.
- **Debugging:** `DebugCFGVerifierContract c` is the same VC as a
  `VerificationCondition` instead of `safeE`. State it as a `Lemma`,
  `vm_compute`, and read the residual instead of guessing.

## A contract may cover only PART of the program (sub-table contracts)

`cfg_instrs` may hold only the instructions the segment executes, with the
segment's byte offset in `cfg_placement`:

```coq
cfg_placement := term_val ty_xlenbits (bv.of_N 256);   (* base + segment offset *)
cfg_instrs    := pl_seg;                               (* the SEGMENT only *)
cfg_exit      := exit_of_off (term_val ty_xlenbits (bv.of_N 256)) 0%N;
```

`table_of_list p 0 seg` then emits exactly `256, 260, …`, and
`etable_faith_exit_of_off` is placement-relative, so nothing else changes.

**Why:** never-executed instructions sharing a table cost quadratically in
their number when the segment's branch is undecidable (26.93× at 64 fillers;
`diagnostics/prefix-length-cost.md`).

**Prefer a BLOCK to a hand-composed cut.** A loop block whose table is a proper
subset of the program (checked by `blk_code_in`) needs no hand-written Iris:
`Example/PaddedLoop.v` (27 s / 7.3 GB, against 170 s / 9.4 GB hand-composed).

**When you do compose by hand:** the caller owns `ptsto_instrs P` of the WHOLE
program and runs the segment with **`GenCompose.contract_run`**. Its table-side
premises are the placement, a no-wrap fit, and `instrs_of_list pbase
(cfg_instrs c) ⊆ P` (a sub-map of `instrs_of_list` at the
program's base, lifted by `map_fmap_mono`). It derives table faithfulness itself and hands the
instruction ownership back. Users: `SwapComposedResult`,
`CountdownComposedResult`, `TwoLoopsComposedResult`. Two traps:

- **`list_AST_AnnotInstr` is `List.map AST_AnnotInstr`, not an identity.** The
  record field coerces a `list AST`; `ptsto_instrs` and `itable_rel` do not.
  Symptom: "Cannot infer the implicit parameter M of fmap" on `<$>`.
- **Define the program AS the decomposition** (`padded_annot := pl_pre ++
  pl_seg ++ pl_post`, all three named), so the `pre ++ seg ++ post`
  split matches syntactically.

## Hand-writing a contract: the assertion vocabulary

The same vocabulary the generator emits (`gen_reg_asn_at`/`gen_regs_at`,
**cfgver-gen-contract-internals**):

| Assertion | Meaning |
|---|---|
| `r ↦ᵣ t` / `t_addr ↦ₘ t_val` | register / memory-word points-to (terms) |
| `asn.exist "v" ty_xlenbits (…)` | existentially quantified value |
| `secLeakvar "v"` | **leak permission**: `"v"` is public, may influence leakage. Its *absence* makes a value secret |
| `asn_init_pc t` | the start pc `"a"` equals `t` |
| `asn.formula (formula_relop …)` | pure side conditions, e.g. the base bound |

Public register = `asn.exist "v" … (r ↦ᵣ term_var "v" ∗ secLeakvar "v")`;
private = the same without `secLeakvar`; pinned = `r ↦ᵣ term_val … v`.

Exemplar: `cmovznz4_cfg_contract_param` (`Example/Cmovznz4.v`): `Σ =
["p"∷ty_xlenbits]`, placement `term_var "p"`, exit at a `bvadd p (of_N off)`
term, precondition with the base bound plus register/memory assertions.

- Build addresses as `bop.bvadd (term_var "p") (term_val … (bv.of_N off))`,
  only concrete offsets under `bv.of_N`. A symbolic argument to `bv.of_N`
  makes `vm_compute` diverge.
- The notation `{{ P }} i @cfg[ fl ]` is `Local` to `Example/MvSwap.v`: it turns
  `{{`/`}}` into lexer keywords that break any other `}}`.

### `∗` order in a consumed assertion: the engine schedules it

Since PLAN-consume-scheduler (2026-11-15) the written order of `∗` no longer
decides whether ANY consumed assertion goes through: `SepContract`s
(`Spec.v`), lemma contracts and generated program/segment contracts
alike. `consume` defers a pure atom that mentions an unpinned evar,
asserts the pins of each spine first, and retries the deferred atoms after
every chunk, pin and pattern match (mechanism: **core-monads**, "Consume
scheduler"). Chunks have been order-free since PLAN-order-free-consume T1.
Write a contract in the order that reads best. Two order effects remain:

- **Ties.** Deferred atoms that become ready in the same rescan, and whatever
  is left at the end, are asserted in written order. That matters only for
  S2's `pick_pref` (**core-solver**): write a `secLeakvar` before an equation
  over the same variables (`mmq_inv`: `secLeak c, k` then `L4 = k + c`).
- **Pattern matches.** A match on an unpinned evar still splits at once (its
  branches hold the rest of the assertion), and produce's `secLeak` hoist
  does not cross a branch boundary. `asn.match_bool (term_var "inv")`
  ELIMINATES `inv`, after which a `secLeakvar "inv"` inside a branch only says
  that a literal is public. So `checked_mem_read` / `mem_read` keep
  `secLeakvar "inv"` in front of the match. Moving it made
  `valid_checked_mem_read` unprovable before the produce hoist existed. With
  the hoist, a same-spine `secLeakvar` after the match is untested. Their
  leftover `secLeak <literal>` closes trivially but is not free: as an
  `assertk` it stops `postprocess` hoisting a later var-eq above earlier
  assumes, so every LOAD changes what `replay` can re-simplify. Diagnosing
  such a residual: **cfgver-solve-vc**.

The old "pure conjuncts last" rule and its measurements are in
`.claude/archive/consume-order-rules-2026-11-15.md`.

### Every existential must occur BARE where the matcher looks (invariants, posts)

A consumed invariant/post turns each `asn.exist x` into an angelic evar, and
only two things instantiate one: matching a chunk whose argument is `x` ITSELF
(a register's value, an `arrv`'s base/count/end/value), and an asserted
equation `x = t`. An `x` that occurs only under an operator (`4*x + R`,
`e - 4*x`) is never instantiated: nothing divides (×4 is not invertible mod
2^32), and every leaf mentioning it fails slowly. So **choose as existentials
the quantities that appear bare** (an `arrv` count, a register's value) and
state everything else in terms of them. Count limbs, not trips.

**Check it mechanically** next to the contract (`Example/InvLint.v`, ms):

```coq
Example foo_inv_lint : unbare_exists foo_inv = [] := eq_refl.
```

Necessary, not sufficient, and by name (assumes no shadowing).

**Unrolled loops** (k = 2^m copies per trip, remainder R left to a tail loop)
also need: the count `c` to go stays `R` plus a multiple of k. State it with
`MuladdParamLoopN.unroll_cong k c R` (`(c - R) & (k-1) = 0`) over the bare
count; `bv_lin` reads any ones-mask (`rw_land_ones`, `MuladdParamClose.v`).

## Consuming a contract

Generator contracts: `ni_of_cells` + the whole-program bridge
`gen_prog_noninterferent` (`GenProg.v`, **cfgver-gen-contract**). Hand-written: `cfg_instrs_endToEnd`
(**cfgver-endtoend**).

## DON'Ts

- Don't put annotations back into the record (`cfg_instrs : list AnnotInstr`):
  annotations are tool input, which is what lets a block carry a real contract
  without circularity (archive, "The record").
- Don't model `AnnotInstr` as a sum `AnnotAST | AnnotGhost`: it can represent a
  ghost with no instruction (reverted 13eb91e0; **cfgver-ghosts**).
- Don't reintroduce `cfg_init_addr` or `cfg_exits`/`cfg_exitCond` (archive,
  "The record").
- Don't count TRIPS in an unrolled loop's invariant: montymul's `4j + R` leaves
  were killed at 11 GB and unprovable anyway (archive, "Every existential must
  occur BARE").
