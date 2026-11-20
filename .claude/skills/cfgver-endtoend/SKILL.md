---
name: cfgver-endtoend
description: >
  Katamaran CFGVer end-to-end wiring (register path) — using cfg_instrs_endToEnd to
  connect a verified contract to the concrete leakage-equivalence theorem for a
  register-only program: its premises (pc/privilege register reads, mem_has_instrs,
  length bound), the eapply call pattern with its implicit-argument traps, and the
  ImplPre proof obligation with its gen_contract patterns (including empty specs).
  Programs built with gen_contract_param / gen_contract_rel* normally use the
  matching gen_contract_noninterferent_param / _rel* bridge instead
  (cfgver-gen-contract); reach for this when wiring a hand-written contract or debugging
  the ImplPre goal. For programs that read/write DATA MEMORY see cfgver-memory
  (the _with_mem / _with_memory variants).
---

# CFGVer end-to-end wiring (register path)

Wires a verified `CFGVerifierContract` to a concrete leakage-equivalence statement
for a program that touches only registers.

**Shortcut for generated contracts:** if the contract came from
`gen_prog_contract`, you normally never call this directly: the bridge
`GenProg.gen_prog_noninterferent` (→ **cfgver-gen-contract**, "The end
theorem") wraps the whole wiring. This skill matters for a contract that is
NOT a whole-program `gen_prog_contract` (a hand-written one, or a linked
program whose top contract carries blocks, as in `CountdownRecResult` and
`PaddedLoopResult`), and for understanding/debugging the `ImplPre` obligation.
(The older `gen_contract*` builders and their `gen_contract_noninterferent_*`
bridges were removed in PLAN-cleanup Phase 4;
`.claude/archive/cleanup-older-generator-family-2026-11-19.md`.)

> **Data memory?** Use `cfg_instrs_endToEnd_gen` directly (or, for a
> generated contract, the bridge); the memory side (`data_layout_ok`,
> `interp_mem_with_public_memory`) is in **cfgver-memory**.

> **Modifying the wiring lemmas themselves** (their internal proofs, the
> double-iFrame idiom, the `_with_mem` proof patterns)? That's
> **cfgver-endtoend-internals**. The register predicates in the premises are
> documented in `.claude/skills/cfgver/references/registers.md`.

## Which end-to-end lemma

- **`cfg_instrs_endToEnd_gen`** is THE core: data memory anywhere
  (`data_layout_ok`, see **cfgver-memory**). Every other end-to-end lemma is a
  corollary of it.
- **`GenProg.gen_prog_noninterferent`** is the generic whole-program BRIDGE for
  a contract in `gen_prog_contract` form (see **cfgver-gen-contract**,
  "The end theorem"): ImplPre is done once inside; premises are a
  valuation, sync-ness, NoDup, facts, `data_ok`, `data_layout_ok`, the length
  bound, validity. The route for every generated program.
- `cfg_instrs_endToEnd` (below, register-only, no data memory) remains for
  contracts that are not `gen_prog_contract`s (users: `CountdownRecResult`,
  `PaddedLoopResult`, `GenCompose`).

## `cfg_instrs_endToEnd`

A corollary of `cfg_instrs_endToEnd_gen` at `data_specs = []`, so that
program-specific proofs only supply `ImplPre`.

```coq
Lemma cfg_instrs_endToEnd {γ1 γ2 γ1' : RegStore} {μ1 μ2 μ1' : Memory}
  {instrs : list AST} (exit_addr : N) n ws {R} {ι : Valuation R}
  public_registers
  (HpubReg : declare_public_registers γ1 γ2 public_registers)
  (contract : @CFGVerifierContract R)
  (valid_contract : ValidCFGVerifierContract contract)   (* SEALED, Validity.v *)
  (contractInstrs : cfg_instrs contract = instrs)         (* eq_refl *)
  (init_addr : N)                          (* the contract has no load address *)
  (contractPlacement : inst (cfg_placement contract) ι = ty.SyncVal (bv.of_N init_addr))
  (HexitFaith : etable_rel (ty.SyncVal (bv.of_N exit_addr)) (cfg_exit contract) ι)
  (ImplPre : forall `{sailGS2 Σ}, … -∗
      asn.interpret (extend_to_minimal_pre (cfg_precondition contract))
        ι.["a"∷ty_xlenbits ↦ SyncVal (bv.of_N init_addr)]) :
  (init_addr + 4 * N.of_nat (length instrs) < lenAddr)%N ->
  mem_has_instrs μ1 (bv.of_N init_addr) ws instrs ->
  mem_has_instrs μ2 (bv.of_N init_addr) ws instrs ->
  (* cur_privilege = Machine and pc = bv.of_N init_addr, in both γ1 and γ2 *) … ->
  ⟨ γ1, μ1 ⟩ -(atPc exit_addr, n)->* ⟨ γ1', μ1' ⟩ ->
  leakage_trace μ1 = leakage_trace μ2 ->
  ∃ γ2' μ2', ⟨ γ2, μ2 ⟩ -(atPc exit_addr, n)->* ⟨ γ2', μ2' ⟩ ∧
             leakage_trace μ1' = leakage_trace μ2'.
```

(Abridged; exact text at `EndToEnd.v`, `Lemma cfg_instrs_endToEnd`.) The exit is
the literal `exit_addr : N`; `atPc exit_addr` (`Noninterference.v`) is `fun v =>
bv.eqb v (bv.of_N exit_addr)`. `HexitFaith` ties it to the contract's one exit
term — for `cfg_exit := exit_of_off p off` discharge it with
`etable_faith_exit_of_off` (`TablesRel.v`), or for a segment with
`seg_exit_table_ok` (`GenCompose.v`).

**No annotation appears here.** Every bridge —
this one, `cfg_instrs_endToEnd_gen`, `cfg_instrs_verified_with_mem`/`cfg_instrs_safe_with_mem`,
`GenCompose.contract_run` — takes only the SEALED
`ValidCFGVerifierContract contract` (`Validity.v`) and states memory over the
plain `list AST`. The annotated list, the raw `cfg_vc`, and block validity live
inside the seal, and are supplied only where the contract is proved valid:
`solve_valid <the example's VC>` for a block-free program, or
`@ValidCFGVerifierContract_intro _ c LV` with a TYPED list
`LV : list (AnnotInstrV blkValid)` (each block carries its own validity), the
VC by `exact` (conversion) and `reflexivity` when it
carries blocks (`Example/CountdownRecResult.cdLink_valid`). There is no `blocksSound` premise.

## Call pattern

```coq
eapply (@cfg_instrs_endToEnd γ1 γ2 γ1' μ1 μ2 μ1'
  instrs (init_addr + 4 * N)%N n ws [ctx] [env]
  [existT ty_xlenbits x1] HpubReg my_cfg_contract
  my_cfg_contract_valid eq_refl init_addr).
  (* eq_refl: contractInstrs *)
(* contractPlacement and HexitFaith are then goals *)
all: try eauto.
```

Live example: `Example/CountdownRecResult.v` (placement by `reflexivity`, exit by
`seg_exit_table_ok`).

`my_cfg_contract` / `valid_my_cfg_contract` are placeholders for a **hand-written**
concrete-base (`Σ = [ctx]`) contract. No CFGVer example supplies one: each
`Example/*.v` proves only a `valid_*_cfg_contract_param` VC.

- `@` is required: `instrs` is implicit.
- **`all: try eauto.` must come BEFORE the `-` bullets** — it discharges the routine
  goals (memory, register reads, execution steps) first, leaving only `ImplPre` and
  the length bound for the focused bullets.

## The `ImplPre` obligation

The hypothesis gives Iris register ownership, `cur_privilege` and
`interp_inv_constant_time`; the goal is the interpreted (canonicalised)
precondition. Get the register points-tos from `gen_implpre` over a kernel
`reg_spec` list (→ **cfgver-gen-contract-internals**), read the contract's pre
back in written order, and frame. Worked: `Example/CountdownRecResult.v`:

```coq
- intros Σ' GS'.
  iIntros "(Hregs & Hpriv & #Hinv)".
  iPoseProof (gen_implpre [(X1, Known (bv.of_N 2)); (X2, Secret)]
                _ HpubReg ltac:(apply Prelude.nodup_fixed; reflexivity)
                HInitReg1 HInitReg2 with "Hregs") as "Hpre".
  (* the pre is canonicalised (GenSegment §2b): read it back in written order *)
  cbn -[bv.of_N asn_canon]. rewrite asn_canon_interp. cbn -[bv.of_N].
  iDestruct "Hpre" as "(HX1 & HX2 & _)".
  iFrame "Hpriv Hinv HX1 HX2".
  repeat iSplit; try done; iPureIntro.
  (* the remaining pure facts: reflexivity / bv.unsigned bounds / discriminate *)
```

With no registers, `declare_public_registers γ1 γ2 []` is proved `by
constructor` (stdpp's `Forall_nil` is an iff lemma, not the constructor).
