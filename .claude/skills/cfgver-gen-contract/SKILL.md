---
name: cfgver-gen-contract
description: >
  User guide for gen_contract and its parametric-base variants
  gen_contract_param / gen_contract_rel: spec lists (reg_spec, mem_full_spec,
  param_val / PVBaseOff, public/private/pinned), the single fall-through exit,
  the side premises of gen_contract_noninterferent(_param/_rel); migrating a
  concrete-base example to a parametric base; the "discharge valid_contract
  FIRST" gotcha (Qed hangs / "remaining open goals"). NOT for hand-written
  assertions or secLeakvar (cfgver-contracts), generator internals, or Iris
  memory resources (cfgver-memory).
---

# Specifying a program with `gen_prog_contract`

Everything you *write* to put a whole program through the verifier using the
generator. What a contract *is* (the record, hand-writing one) is
**cfgver-contracts**; how the generator works inside is
**cfgver-gen-contract-internals**; the full new-example workflow is
**cfgver-new-example**; loop blocks and segments (`gen_seg_contract`,
`SegSpec`) are **cfgver-loop-vc**.

There is ONE generator family: `gen_prog_contract` (`GenSegment.v`) with the
bridge `gen_prog_noninterferent` (`GenProg.v`). The older `gen_contract` /
`gen_contract_param` / `gen_contract_rel_classed` / `gen_contract_rel_bytes` /
`gen_contract_u` builders and their `gen_contract_noninterferent_*` bridges
were deleted in PLAN-cleanup Phase 4 (code:
`.claude/archive/cleanup-older-generator-family-2026-11-19.md`; this skill's
old text: `.claude/archive/cleanup-skills-generator-family-2026-11-19.md`).
Every example was migrated by the recipe in `plans/PLAN-cleanup.md`,
"Pilot result".

## Two register vocabularies

The trusted STATEMENT speaks the kernel's (`Noninterference.v`):

```coq
Inductive val_spec (V : Type) := Secret | Public | Known (v : V).
Definition reg_spec : Type := gpr * val_spec (Val ty_xlenbits).
```

Per register `(r, s)` (`r : gpr` is x1–x31: `A0`, `T1`, `S0`… from
`Tables.v`; `X0` cannot be a key):
- `Known v`: the register is **pinned**, it holds exactly `v` in both runs.
- `Public`: arbitrary value, the same in both runs (attacker-visible, allowed
  to influence leakage).
- `Secret`: arbitrary, may differ between the runs; must NOT influence leakage.
  That is what the verifier checks.

The GENERATOR speaks base-relative values over its logic context `R`
(`GenSegment.v`):

```coq
Definition reg_spec_q (Σ : LCtx) : Type := gpr * val_spec (param_val_q Σ).
(* Known (PQConst v)      a constant
   Known (PVVar "x")      holds logic variable x       (PVVar = PQAt x 0)
   Known (PVOff "x" k)    holds x + k                   (PVOff = PQAt x k) *)
```

A Known register is PUBLIC (its value is `secLeak`'d). The code base is the
variable `"p"`: a register pointing at the data is `Known (PVOff "p" doff)`,
and `ra` at the fall-through is `Known (PVOff "p" (4*|instrs|))`. The two
vocabularies meet through `concretize_reg_q ι` (`ι` sends `"p"` to the load
address), and the Result file proves them `≡ₚ` (see "The end theorem").

You never write assertions here: the generator emits them (Public compiles to
a `secLeak` conjunct). The assertion vocabulary, needed only for hand-written
contracts, is **cfgver-contracts**.

## Data specs

`data : list (data_spec R)` is laid out from `p + doff` (terms over the
contract's own `R`, NOT `R ▻ "a"`):

- `DCell (Secret | Public | Known t)`: one word (a Known cell is public; a
  pinned word is `Known (term_val ty_xlenbits (bv.of_N v))`).
- `DArr pub ArrUp|ArrDown count "v"`: an `arrv 4 (±4)` of `count` words holding
  the list `v` (count is a TERM, so sizes may be symbolic; ArrDown's list
  starts at the TOP word), `∗ secLeak v` when `pub`. **cfgver-arrays**.
- `DBytes pub count "v"`: an `arrv 1 1` of `count` bytes holding `v`, stored
  as ⌈count/4⌉ statement words.
- `DAt x`: pure fact "the next word is at x" (contiguous).
- `DPtr x`: the following data lives AT x, anywhere (a pointer argument).

**Array values are contract variables** (PLAN-arrv D9–D12): each `DArr` /
`DBytes` names ONE variable of `data_vctx data` (the first array is the LAST
variable), and the contract is `@CFGVerifierContract (R ▻▻ data_vctx data)`,
so the `post` (over `R ▻▻ data_vctx data ▻ "a" ▻ "an"`) can say an array comes
back with its own value. That is how a caller keeps what it knew (publicness
included) across a callee. Define `Ctx' := R ▻▻ data_vctx data` and type the
post with it; `term_var "v"` resolves by name. The bridge CHOOSES the values
itself after the runs (`EndToEnd.data_vals`): no premise mentions them, and
`gen_data_at` in a block takes `ζ`/`ν` explicitly (`gen_data_at (sub_id Σ) a
cells [env]` for cells only).

**Cost: one existential per `DCell Secret`/`Public`.** `|Σ|` feeds the
`Sub`/`Valuation` rebuilt at every world extension, so N secret words as N
`DCell`s cost more than one grouped variable: the cmovznz4 VC went 1.64x and
BearSSLModpowFull's 1.93x when migrated off the (removed) classed generator,
which grouped them (accepted by Emiel, 2026-11-19). A `DArr` is ONE variable
for the whole array: the likely fix if a VC with many secret words matters.
Don't speed up heap LOOKUP instead: a dead end
(`.claude/archive/skill-history-cfgver-gen-contract-2026-11-10.md`).

### Byte loads (`lbu`): `DBytes`

A byte load calls `mem_read 1` and so consumes a `ptstomem 1` chunk. Width is
part of the predicate index (`Sig.v`), so `ptstomem 1` and `ptstomem 4` are
DIFFERENT predicates and a resident word chunk cannot discharge a byte consume:
the chunk matcher has no split rule. Data a program reads byte-wise is a
`DBytes` entry. `Tables.v` supplies `LBU rd rs imm` (= `LOAD imm rs rd true
BYTE`; the `true` is the zero-extend flag, `LW` passes `false`). Worked:
`CheckScalarParamResult.check_scalar_param_noninterferent` (with `DAt`),
`CheckScalarPtrResult.check_scalar_ptr_noninterferent` (with `DPtr`).
Residual shapes a byte program leaves → **cfgver-solve-vc**.

## The generator call

```coq
gen_prog_contract {R} (pb : string) (pIn : pb∷ty_xlenbits ∈ R)
  (regs : list (reg_spec_q R)) (facts : Assertion (R ▻ "a"∷ty_xlenbits))
  (doff : N) (data : list (data_spec R)) (instrs : list AST) (fuel : nat)
  (post : Assertion (R ▻▻ data_vctx data ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits))
  : @CFGVerifierContract (R ▻▻ data_vctx data)
```

The usual call is `gen_prog_contract "p" _ <x>_regs_q (asn.formula
formula_true) doff <x>_data_q <x>_instrs fuel (asn.formula formula_true)` with
`R = ["p"∷ty_xlenbits]` and `doff = 4 * length instrs` (data right after the
code; any value when `data = []`).

- **Parametric base.** The placement is the TERM `term_var "p"`, so the VC is
  proved once for every load address. The contract takes no load address (no
  `cfg_init_addr` field): `<x>_cfg_contract_param` and its `valid_…` lemma are
  closed terms, and only the BRIDGE takes `init_addr`.
- **One exit only:** the fall-through `p + 4*|instrs|` (it is
  `gen_seg_contract` with the target `4 * length instrs`). A program that
  leaves other than by falling off the end is a SEGMENT: `gen_seg_contract_at`
  takes any exit term (**cfgver-loop-vc**). Cut at the join point so there is
  one exit (`jump_if_zero` got a trailing `NOP` for this). History:
  `plans/PLAN-exit-targets.md`.
- `facts`: any extra precondition the caller proves at the valuation
  (`asn.formula formula_true` when none).
- `fuel` must exceed the number of instruction steps actually executed, with
  slack (→ **cfgver-solve-vc** for the tight-fuel failure mode).

The full contract record is assembled for you; to inspect it, see
**cfgver-contracts**.

## The VC

```coq
Lemma valid_<x>_cfg_contract_param :
  cfg_vc <x>_cfg_contract_param (cfg_instrs <x>_cfg_contract_param).
Proof. solve_param_vc. Qed.
```

`solve_param_vc` (`Contracts.v`) is `intros; vm_compute; solve_vc;
solve_symbase_fetch`. Arrays and pointer arguments: `solve_mb_vc`
(`Example/Muladd/MuladdParamClose.v`), which also handles angelic array
matches on pointer variables. Residuals → **cfgver-solve-vc**.

## The end theorem

A Result file states its own SHALLOW data, not the generator's specs: a region
list (`Layout.v`: `Word s | Array n s | Bytes n s | Gap n`) and a register list
over `gpr` keys. The proof goes through `ni_of_cells` (`EndToEnd.v`) and ONE
`GenProg.gen_prog_noninterferent` application (worked:
`Example/Cmovznz4Result.v`):

```coq
Lemma <x>_noninterferent_param (init_addr : N) :
  fits (init_addr + 4 * N.of_nat (length <x>_instrs)) <x>_data ->
  noninterferent_strong init_addr <x>_instrs (init_addr + 4 * N.of_nat (length <x>_instrs))
    (<x>_regs init_addr) (compile (init_addr + 4 * N.of_nat (length <x>_instrs)) <x>_data).
Proof.
  intros Hfit. unfold fits, layout_size in Hfit. simpl in Hfit.
  set (ι := [env].["p"∷ty_xlenbits ↦ SyncVal (bv.of_N init_addr)]
         : Valuation ["p"∷ty_xlenbits]).
  apply (ni_of_cells (regs' := map (concretize_reg_q ι) <x>_regs_q)
                     (cs := concretize_data ι (init_addr + doff) <x>_data_q)).
  - apply compile_clear; lia.                          (* clear of the code, D19 *)
  - apply compile_in_range; [lia | unfold fits, layout_size; simpl; lia].
  - reflexivity.                (* regs; with PVOff: perm_of_eq. cbn. rewrite !bv.of_N_add. reflexivity. *)
  - apply perm_of_eq. cbn. simpl. solve_cells_eq.      (* D12: cells agree *)
  - apply (gen_prog_noninterferent "p" _ <x>_regs_q (asn.formula formula_true) doff
             <x>_data_q <x>_instrs fuel (asn.formula formula_true) ι init_addr).
    + reflexivity.                                     (* base lookup *)
    + repeat constructor.                              (* PVVar/PVOff vars are sync *)
    + apply Prelude.nodup_fixed. reflexivity.          (* register keys distinct *)
    + intros Σ' H'. iPureIntro. split; exact I.        (* facts *)
    + cbn. repeat split; unfold maxAddr, minAddr; lia. (* data_ok *)
    + apply Adequacy.contig_data_layout.               (* data_layout_ok *)
      * cbn. lia.
      * intros i s Hi. exact (concretize_data_addrs ι <x>_data_q I (init_addr + doff) i s Hi).
    + cbn. lia.                                        (* length bound *)
    + solve_valid valid_<x>_cfg_contract_param.
Qed.
```

Variants:

- **Register-only** (`data = []`): `(cs := [])`, both `≡ₚ` bullets
  `reflexivity`, `data_ok` is `exact I`, the layout bullet `split;
  constructor`, the length bullet `exact (fits_nil Hbound)`.
- **A pinned data word**: `data_ok` is `cbn. repeat split; try reflexivity.
  unfold maxAddr, minAddr. lia.`
- **`DPtr` / arrays**: `data_layout_ok` via `GenProg.data_layout_runs` (see
  **cfgver-memory**); `data_ok` after rewriting counts. Worked:
  `Example/CheckScalar/CheckScalarPtr{,VC,Result}.v`,
  `Example/Muladd/MuladdParamResult.v`.
- `Adequacy.contig_data_layout` is written with that short path: `EndToEnd`
  does not re-export `Adequacy` (import rule 4 in `CFGVer/CLAUDE.md`).

Every argument of the bridge is given by name, so no evar floats between the
bullets and they may be discharged in any order. (The old "discharge
`valid_contract` FIRST" hazard belonged to an `eapply` of the removed
`gen_contract_noninterferent_*` bridges; `.claude/archive/cleanup-skills-generator-family-2026-11-19.md`.)

`ni_of_cells` needs `clear_of_code`, `in_range` (both from `Layout.v`:
`compile_clear`, `compile_in_range` with the `fits` hypothesis), `regs ≡ₚ
regs'` and `cells m ≡ₚ cs`, and concludes `noninterferent_strong` from the
bridge's `ni_cells init_addr instrs (init_addr + 4 * N.of_nat (length instrs))
regs cells` (the kernel statement's ∀-part over a cell LIST; the exit fact is
discharged inside the bridge). `solve_cells_eq` closes cell-list equalities
address by address with `lia`; at SYMBOLIC sizes rewrite with
`words_at_repeat` first (worked: `CheckScalarParamResult.check_scalar_cells`,
`MuladdParamResult.muladd_cells`). A layout the region front-end cannot
express is written as a `mem_layout` directly, with its own disjointness proof
(`CheckScalarPtrResult.check_scalar_ptr_mem`).

**Concrete corollaries are free once the parametric lemma is proved** (no new
`vm_compute` of the VC); they are SANITY CHECKS that the `fits` premise is
satisfiable (PLAN-spec-layer D20):
```coq
apply <x>_noninterferent_param.
unfold fits; vm_compute; reflexivity.
```
(`cbn; lia` fails: `lenAddr` stays `2 ^ 12`.)
## Register choice for base-relative memory addressing

RISC-V's `X0` is architecturally hardwired to the constant `0` (`Machine.v`'s
`rX`/`wX` special-case register index `00000` to `[bv 0]` / a no-op write): a
`LOAD`/`STORE` computing its address via `X0 + imm` is an ABSOLUTE address
`imm`, regardless of where the program is loaded, and CANNOT be made
base-relative by any contract-level trick. To make a data word move WITH the
base (so the data can sit at `p + doff` for every base), the address must
instead be computed off a general register pre-initialized to the base (`(r,
Known (PVVar "p"))`, or `Known (PVOff "p" doff)` pointing straight at the
data): a genuine INSTRUCTION-STREAM change, not just a contract/proof-layer
one, when migrating a program originally written against `X0` (done for
`countdown_mem`: `X0` → a dedicated `X2`).
