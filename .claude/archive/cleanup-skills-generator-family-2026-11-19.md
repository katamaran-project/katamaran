# Archive: generator-family skill bodies before PLAN-cleanup Phase 4 step 5 (2026-11-19)

The six skills below were rewritten for the single generator family (`gen_prog_contract` / `gen_seg_contract`, bridge `gen_prog_noninterferent`) after the older family (`gen_contract*`, `gen_contract_noninterferent_*`, EndToEnd's memory intro lemmas) was deleted in step 4 (code archive: `cleanup-older-generator-family-2026-11-19.md`). Verbatim copies as of commit `b6e4f5ee`; descriptions were not changed.

## .claude/skills/cfgver-gen-contract/SKILL.md (verbatim)

````markdown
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

# Specifying a program with `gen_contract`

Everything you *write* to put a new program through the verifier using the
generator. What a contract *is* (the record, hand-writing one) is
**cfgver-contracts**; how the generator works inside is
**cfgver-gen-contract-internals**; the full new-example workflow is
**cfgver-new-example**.

## Register specs

```coq
Inductive val_spec (V : Type) := Secret | Public | Known (v : V).   (* Noninterference.v *)
Definition reg_spec : Type := gpr * val_spec (Val ty_xlenbits).
```

Per register `(r, s)` (`r : gpr` is x1–x31 —
`A0`, `T1`, `S0`… from `Tables.v`; `X0` cannot be written as a key):
- `Known v` — the register is **pinned**: it holds exactly `v` in both runs.
- `Public` — arbitrary value, the same in both runs (attacker-visible / allowed to
  influence leakage).
- `Secret` — arbitrary, may differ between the runs; must NOT influence leakage —
  that is what the verifier checks.

You never write assertions here — the generator emits them (public compiles to a
`secLeakvar` conjunct under the hood). For the assertion-level vocabulary — needed
only for hand-written contracts — see **cfgver-contracts**.

## Memory-word specs (contract side)

```coq
Definition mem_cell : Type := N * val_spec (Val ty_word).   (* SpecLists.v, proof side *)
```

Same three cases for the data word at the given (N) address; this is the
concrete-level type, which the base-relative generators reach through
`concretize_mem`. These become the
contract's memory precondition (assembled for you). Data words must sit
**contiguously right after the instruction region** (see the `HDataAddrs` premise
below and **cfgver-memory** for the proof-time counterpart).

### Byte-granular cells, for `lbu` programs (`gen_contract_rel_bytes`)

A byte load calls `mem_read 1` and so consumes a `ptstomem 1` chunk. Width is part
of the predicate index (`Sig.v`), so `ptstomem 1` and `ptstomem 4` are DIFFERENT
predicates and a resident word chunk cannot discharge a byte consume — the chunk
matcher has no split rule. Use `gen_contract_rel_bytes`, which takes a THIRD
data list whose entries are read byte-wise:

```coq
gen_contract_rel_bytes (reg_specs) (mem_specs)
                       (byte_mem_specs)      (* <-- these get 4 x ptstomem 1 each *)
                       (instrs) (bound) (fl)
```

Both data lists are `list mem_spec_rel` — same type, same `Secret`/`Public`/
`Known (PVConst v)`/`Known (PVBaseOff k)` vocabulary. **Byte expansion is opt-in PER ENTRY** so the 4× chunk
multiplier is paid only where a byte access needs it, and **the declaration unit
stays a WORD**: a byte-expanded entry still describes the 4 bytes at a word-aligned
address, so stride stays 4, `HDataAddrs` is unchanged, and on the concrete side
the two lists are just concatenated, `mem_specs ++ byte_mem_specs` (keep
`mem_specs` first and both blocks contiguous). So 32 secret bytes are **8 spec
entries**, not 32.

An existential (`Secret`/`Public`) entry costs **one** logic variable, not four: the entry
declares one `ty_xlenbits` variable and the four chunks are byte projections
(`term_word_byte j`) of it. Keep it so: `|Σ|` feeds the `Sub`/`Valuation` rebuilt
at every world extension, so prefer fewer, larger symbolic objects. Don't
speed up heap LOOKUP instead: it is a dead end (archive/skill-history-cfgver-gen-contract-2026-11-10.md, "Memory-word specs (contract side) / Byte-granular cells").

Public existential entries are fine to byte-expand: the precondition asks for
`secLeakvar` on the *word* variable, which is exactly the SyncVal word
`interp_mem_with_public_memory` provides.

`Tables.v` supplies `LBU rd rs imm` (= `LOAD imm rs rd true BYTE`; the `true` is
the zero-extend flag, and `LW` passes `false`). Byte programs DO have end
theorems: the whole `check_scalar` at every klen, via `DBytes` data and ONE
`GenProg.gen_prog_noninterferent` application each
(`CheckScalarParamResult.check_scalar_param_noninterferent` with `DAt`,
`CheckScalarPtrResult.check_scalar_ptr_noninterferent` with `DPtr`; both
contracts are `gen_prog_contract`, no hand-written ImplPre).
Residual shapes a byte program leaves → **cfgver-solve-vc**.

## The generator call

```coq
gen_contract (init_addr : N)
             (reg_specs : list reg_spec)
             (mem_specs : list mem_cell)
             (instrs : list AnnotInstr)
             (fl : nat) : CFGVerifierContract
```

The exit is always the fall-through `base + 4*|instrs|` (`cfg_exit :=
exit_of_off base (4 * |instrs|)`); no generator takes an exit argument.

`instrs : list AnnotInstr`. A plain `_instrs : list AST` value (e.g.
`cmovznz4_instrs`) passes straight in, via non-Local `Coercion`s in `Verifier.v`
(`AST -> AnnotInstr` per element, and `list AST -> list AnnotInstr` wholesale;
both needed, see **cfgver-executor**). Builders that compute an exit offset or
bound use `length (strip instrs)`, since ghost entries occupy no address.

- **One exit only.** A program whose control flow leaves other than by falling
  off the end is a SEGMENT: use `gen_seg_contract` (`GenSegment.v`), which takes
  its one `target : N`. Recommended discipline: cut at the join point so there is
  one exit (`jump_if_zero` got a trailing `NOP` for this). History (the removed
  `extra_exit_offs`/`ec` arguments): `plans/PLAN-exit-targets.md`.
- `fl` (fuel) must exceed the number of instruction steps actually executed —
  with slack (→ **cfgver-solve-vc** for the tight-fuel failure mode).

The full contract record (placement, exit terms, precondition assertion) is
assembled for you; to inspect or understand it, see **cfgver-contracts**.

## The end lemma

The VC is one line (`vm_compute. solve_vc.` for a concrete base, or
`intros; vm_compute; solve_vc; solve_symbase_fetch.` for a parametric base —
residuals in **cfgver-solve-vc**).

### Common case: the `_simple` bridges (prefer these)

Every generator contract exits at the fall-through, and the bridges in
`EndToEnd.v` conclude `ni_cells init_addr instrs (init_addr + 4 * N.of_nat
(length instrs)) regs cells` — the kernel statement's ∀-part over a cell LIST —
discharging the exit fact internally. The end theorem itself is reached through
`ni_of_cells` (see "The end theorem" below):

- **`gen_contract_noninterferent_param_simple`** (register-only, `mem_specs = []`):
  premises are just `HND` (`apply Prelude.nodup_fixed; reflexivity`), a
  simplified `Hlen` (`cbn; lia`), and the VC.
- **`gen_contract_noninterferent_rel_classed_simple`** (base-relative, possibly
  with data memory, data block in CLASSED form — the default for new work): for a
  contract built with `gen_contract_rel_classed` (see below). Premises `HND`,
  `HDataAddrs`, `Hlen`, `Hbound`, and the VC.
- **`gen_contract_noninterferent_rel_bytes_simple`** — the same premises for a
  BYTE-granular data block (`gen_contract_rel_bytes`).

`gen_contract_noninterferent_rel_simple` and the builder `gen_contract_rel`
are deleted (PLAN-cleanup Phase 2; `.claude/archive/cleanup-framework-dead-2026-11-18.md`).

For these three the **"discharge valid_contract FIRST" ordering hazard below
cannot arise** (only `fuel` floats, and it appears only in the VC premise — so
premises may be discharged in any order). Typical proof:

```coq
Proof.
  intros Hbound.
  apply (ni_of_cells (regs' := <regs>) (cs := []));
    [apply compile_clear; lia | apply compile_in_range; [lia | assumption] | reflexivity | reflexivity |].
  eapply gen_contract_noninterferent_param_simple.
  - apply Prelude.nodup_fixed; reflexivity.
  - exact (fits_nil Hbound).
  - solve_valid valid_<prog>_cfg_contract_param.
Qed.
```

**For the `_rel_*` bridges name the bound:** `eapply
(gen_contract_noninterferent_rel_classed_simple (bound := 164))`. Without it
`?bound` floats until `solve_valid` (last bullet) and the `Hbound` bullet sees an
evar.

`_param_simple` / `_u_simple` are aliases of `_param` / `_u`, and the
`_rel_*_simple` ones are thin delegations onto `_u`.

### General bridges: premises

The general bridges are `gen_contract_noninterferent_param` (register-only) and
`gen_contract_noninterferent_u` (base-relative data, word + byte lists). Their
premises:

| Premise | What it demands | Typical discharge |
|---|---|---|
| `HND` | `NoDup (map reg_spec_idx reg_specs)` | `repeat constructor` / `vm_compute`-style |
| `HDataAddrs` | data word i sits at `(init_addr + 4*|instrs| + 4*i)%N` | case split per entry; `inversion H; subst; cbn; lia` |
| `Hlen` | `init_addr + 4*|instrs| + 4*|mem_specs| < lenAddr` | `unfold lenAddr; lia` |
| *(`_u` / `_rel_*` only)* `Hbound` | `init_addr + bound < lenAddr` | `exact` the premise you were given |
| `valid_contract` | the `ValidCFGVerifierContract` VC | the one-line VC lemma — **discharge this ONE FIRST, see below** |

Conclusion: `ni_cells init_addr instrs (init_addr + 4 * N.of_nat (length
instrs)) reg_specs cells` (for `_u`, over `map (concretize_reg/mem init_addr)
specs_rel`). There is no exit premise: the exit fact is discharged inside the
bridge.

### The end theorem (statement side)

A Result file states its own SHALLOW data, not the generator's specs: a region
list (`Layout.v`: `Word s | Array n s | Bytes n s | Gap n`) and a register list
over `gpr` keys, then

```coq
Lemma <x>_noninterferent_param (init_addr : N) :
  fits (init_addr + 4 * N.of_nat (length <x>_instrs)) <x>_data ->
  noninterferent_strong init_addr <x>_instrs (init_addr + 4 * N.of_nat (length <x>_instrs))
    (<x>_regs init_addr) (compile (init_addr + 4 * N.of_nat (length <x>_instrs)) <x>_data).
Proof.
  intros Hfit.
  apply (ni_of_cells (regs' := map (concretize_reg init_addr) <x>_reg_specs_rel)
                     (cs := map (concretize_mem init_addr) <x>_mem_specs_rel)).
  - apply compile_clear; lia.                         (* clear of the code, D19 *)
  - apply compile_in_range; [lia | assumption].      (* in range: from fits *)
  - reflexivity.                                      (* regs: definitional *)
  - apply perm_of_eq. cbn. simpl. solve_cells_eq.     (* D12: cells agree *)
  - unfold fits, layout_size in Hfit. simpl in Hfit.
    eapply (gen_contract_noninterferent_rel_classed_simple (bound := <b>)). …
Qed.
```

`ni_of_cells` needs `clear_of_code`, `in_range` (both from `Layout.v`: `compile_clear`,
`compile_in_range` with the `fits` hypothesis), `regs ≡ₚ regs'` and `cells m ≡ₚ cs`.
`solve_cells_eq` (`EndToEnd.v`) closes cell-list equalities address by address
with `lia`; at SYMBOLIC sizes rewrite with `words_at_repeat`
first (worked: `CheckScalarParamResult.check_scalar_cells`,
`MuladdParamResult.muladd_cells`). A layout the region front-end cannot express
is written as a `mem_layout` directly, with its own disjointness proof
(`CheckScalarPtrResult.check_scalar_ptr_mem`). The fixed-address corollaries are
SANITY CHECKS: `apply <x>_noninterferent_param. unfold fits; vm_compute;
reflexivity.` (`cbn; lia` fails: `lenAddr` stays `2 ^ 12`).

### CRITICAL — discharge `valid_contract` FIRST, not last

Applies only to a direct `eapply gen_contract_noninterferent_u` whose data lists /
`bound` / `fuel` are not pinned by name (`_param` and the `_simple` bridges leave
only `fuel` floating, in the VC premise).

An `eapply` can leave existential metavariables shared across ALL the goals
(from unifying spec lists / `bound` / `fuel` against the conclusion). Solving the OTHER bullets
first lets their tactics (especially `constructor`) resolve those shared
metavariables to the WRONG instantiation. The symptom is NOT a clean tactic
failure — it's a `Qed` that either **hangs indefinitely** or fails with a
bizarre, import-dependent error (a "no subterm found" without the project's
Iris/Equations imports). It looks like a memory/OOM problem (**rocq-compile-oom**) but is this.

**Fix: always discharge the LAST premise (`valid_contract`) by explicit goal
number, before any bullet:**
```coq
eapply gen_contract_noninterferent_u.
5: exact valid_<x>_cfg_contract_param.                  (* MUST come first *)
- ...                                                            (* HND *)
- ...                                                            (* HDataAddrs *)
- ...                                                            (* Hlen *)
- ...                                                            (* Hbound *)
Qed.
```
## Whole-program generator form: `gen_prog_contract` + data specs

The most general form, for programs with pointer arguments,
symbolic sizes, or arrays (`GenSegment.v` defs, `GenProg.v` bridge):

```coq
gen_prog_contract "p" _ regs facts doff data instrs fuel post
```
- `regs : list (reg_spec_q Σ)` — `(r, Secret | Public)`, `(r, Known (PQConst v))`,
  `(r, Known (PVVar "x"))` (register holds logic variable x), `(r, Known (PVOff "x"
  k))` (x + k; ra = `PVOff "p" (4*|instrs|)`). A Known register is public.
- `facts` — any extra precondition the caller proves at the valuation.
- `data : list (data_spec R)` (terms over the contract's own R, NOT `R ▻ "a"`)
  laid out from `p + doff`:
  `DCell (Secret | Public | Known t)` one word (a Known cell is public);
  `DArr pub ArrUp|ArrDown count "v"` an `arrv 4 (±4)` of `count` words holding
  the list `v` (count a TERM — symbolic sizes; ArrDown's list starts at the TOP
  word), `∗ secLeak v` when pub; `DBytes pub count "v"` an `arrv 1 1` of
  `count` bytes holding `v`, (both TAGGED `"v"`, PLAN-arrv D15 — a loop or
  ghost that touches the array names that tag), stored as ⌈count/4⌉ statement words; `DAt x` pure
  fact "next word is at x" (contiguous); `DPtr x` the following data lives AT
  x, anywhere (pointer argument).
- **Array values are contract variables** (PLAN-arrv D9–D12): each `DArr`/
  `DBytes` names ONE variable of `data_vctx data` (the first array is the
  LAST variable), and the contract is `@CFGVerifierContract (R ▻▻ data_vctx
  data)`, so the `post` (over `R ▻▻ data_vctx data ▻ "a" ▻ "an"`) can say an
  array comes back with its own value — that is how a caller keeps what it
  knew (publicness included) across a callee. Define `Ctx' := R ▻▻ data_vctx
  data` and type the post with it; `term_var "v"` resolves by name. The bridge
  CHOOSES the values itself after the runs (`EndToEnd.data_vals`): no premise
  mentions them, and `gen_data_at` in a block takes `ζ`/`ν` explicitly
  (`gen_data_at (sub_id Σ) a cells [env]` for cells only).
- Generator side of the D12 correspondence: `concretize_reg_q ι regs` and
  `concretize_data ι off data` with `ι : Valuation R` (a `list mem_cell`; the
  values do not occur); the statement states its own shallow data and proves
  the cells equal (see "The end theorem").

End theorem: `apply (gen_prog_noninterferent "p" _ regs facts doff data
instrs fuel post ι init_addr)`; premises `reflexivity` (base lookup),
`repeat constructor` (sync of PVVar vars), `Prelude.nodup_fixed`, facts,
`data_ok` (`repeat split; lia` after rewriting counts), `data_layout_ok`
(via `GenProg.data_layout_runs`, see **cfgver-memory**), length bound, validity.
Worked example: `Example/CheckScalar/CheckScalarPtr{,VC,Result}.v`. Discharge
the VC with `solve_mb_vc` (`Example/Muladd/MuladdParamClose.v`), which handles
angelic array matches on pointer variables.

The older `gen_contract*` builders and their bridges stay available.

## Parametric base

These variants build a contract over a *symbolic* placement term
`term_var "p"` (`Σ = ["p"∷ty_xlenbits]`) instead of a concrete
`term_val (bv.of_N init_addr)` — the base stays a genuine variable, so the VC is
proved ONCE for `∀ init_addr`, not per concrete address. **The contract takes no
load address at all** (no `cfg_init_addr` field): `<prog>_cfg_contract_param` and its
`valid_…` lemma are closed terms, and only the BRIDGE takes `init_addr`, for
the placement valuation and the trusted statement.

There is only ONE real implementation, `gen_contract_u`; everything below it is a
one-line wrapper. Which name you *call* is an ergonomics choice, but a change to
the contract record touches `gen_contract_u` alone.

- **`gen_contract_u`** — the unified builder:
  `reg_specs word_data byte_data instrs bound fl`,
  all over the base-relative `param_val` vocabulary, classing by default.
  **Granularity is carried by WHICH LIST an entry is in** — `word_data` gets one
  `ptstomem 4` chunk per key, `byte_data` gets four `ptstomem 1`. There is
  deliberately no `gran` field on entries: a class's grouped existential width
  must be computable from a list you induct on directly, and a
  filtered-and-projected list needs a dependent transport across a type index (the
  width-index trap, **core-solver**, "Adding a NEW solver rule" step 6). Keep word cells first; the
  trusted side sees `word_data ++ byte_data`.
- **`gen_contract_param`** — wrapper for a **register-only** program whose register
  values are BASE-INDEPENDENT, keeping the plain `reg_spec` (`Secret` / `Public` /
  `Known v`) vocabulary rather than making you write `Known (PVConst v)`. It absorbs the
  `reg_spec_to_rel` translation *and* fixes `bound = 4·|instrs|`, which is why it
  is worth keeping. **Three arguments** — `reg_specs instrs fl`. It takes no
  memory list: data memory → call `gen_contract_u`.
- **`gen_contract_rel_classed`** — for reg/mem specs whose values are BASE-RELATIVE
  (`reg_spec_rel`/`mem_spec_rel`, `PVBaseOff k`, extra `bound : N` param); the data block emits **one existential per publicness
  class** instead of one per `Secret`/`Public` entry: an N-cell class becomes a single
  `bv (xlenbits * N)` variable whose cells are `bvtake`/`bvdrop` slices. This is
  *equivalent*, not weaker, and it exists because `|Σ|` is the dominant VC cost
  driver. **This is the default choice for a new base-relative example with data
  memory.** Its bridge is `gen_contract_noninterferent_rel_classed_simple` (above).

  Two things to know. The win scales with declared cell count (close to a wash
  for a handful of cells). And **the heap order changes** to pinned, then public,
  then private, rather than spec order; `consume` is order-sensitive, so a VC
  residual shape can move. Look only when a data block MIXES pinned/public/private
  cells (homogeneous blocks keep their order).

  There is **no classed counterpart of `gen_contract_rel_bytes`**.
  `gen_contract_param` is itself classed (delegates to `gen_contract_rel_classed`
  at `mem_specs = []`). Don't class a **non-empty concrete `mem_cell` block**: the
  two sides' existential widths (`mem_class_width (mem_rel_keys L)` vs
  `mem_class_width` of the concrete side's keys) are equal only
  propositionally (dependent transport across a type index, **core-solver**
  "Adding a NEW solver rule" step 6; note at `GenContract.v:536`), and a `mem_cell` carries ABSOLUTE addresses
  where the classed block needs base-relative offsets.

**Bridges**: `gen_contract_noninterferent_param`/`_rel` (in `EndToEnd.v`) take the
premises in the table above and instantiate the
placement valuation at `ι = ["p" ↦ SyncVal (bv.of_N init_addr)]`. For `_rel`, the
conclusion is stated over `map (concretize_reg/concretize_mem init_addr)
specs_rel` (`concretize_*` = `val_spec_map (pv_at init_addr)`, sending
`Known (PVBaseOff k)` to `Known (bv.of_N (init_addr+k))`; Secret/Public stay).

**Concrete corollaries are free once the parametric lemma is proved** — no new
`vm_compute` of the VC; they are SANITY CHECKS that the `fits` premise is
satisfiable (PLAN-spec-layer D20):
```coq
apply <x>_noninterferent_param.
unfold fits; vm_compute; reflexivity.
```
**Register choice for base-relative memory addressing.** RISC-V's `X0` is
architecturally hardwired to the constant `0` (`Machine.v`'s `rX`/`wX` special-
case register index `00000` to `[bv 0]` / a no-op write) — a `LOAD`/`STORE`
computing its address via `X0 + imm` is an ABSOLUTE address `imm`, regardless of
where the program is loaded, and CANNOT be made base-relative by any contract-
level trick. To make a data word move WITH the base (so `gen_contract_rel_classed`'s
contiguous-layout `HDataAddrs` premise can hold at any base), the address must
instead be computed off a general register pre-initialized to the base
(`reg_spec_rel` entry `Known (PVBaseOff 0)`) — a genuine INSTRUCTION-STREAM change
(not just a contract/proof-layer one) when migrating a program originally
written against `X0` (done for `countdown_mem`: `X0` → a dedicated `X2`).
````

## .claude/skills/cfgver-gen-contract-internals/SKILL.md (verbatim)

````markdown
---
name: cfgver-gen-contract-internals
description: >
  Internal machinery of the Katamaran CFGVer contract generator — library skill,
  normally reached from cfgver-gen-contract. Consult when MODIFYING or extending the
  generator itself, not when merely specifying a program: the gen_reg_asn / gen_pre /
  gen_mem_asn / gen_mem_pre assertion builders, gen_public_regs and reg_convert, the
  once-and-for-all gen_implpre lemma (Iris register ownership entails the interpreted
  gen_pre), declare_public_registers, and the declare_pub_head_true /
  declare_pub_tail helpers with their implicit-argument and Forall_nil pitfalls.
  For USING gen_contract see cfgver-gen-contract.
---

# Contract-generator internals

How `gen_contract`'s pieces are built and proved. Users specifying a program need
only **cfgver-gen-contract**; this skill is for changing the machinery (new spec forms,
new assertion shapes, extending `gen_implpre`).

Assertion builders and `gen_contract*` live in `GenContract.v`; the
`gen_implpre*` bridge lemmas live in `EndToEnd.v`.

## Assertion builders

```coq
Definition gen_reg_asn {Σ} (s : reg_spec) : Assertion Σ :=
  let '(r, sp) := s in
  match sp with
  | Known v => r ↦ᵣ term_val ty_xlenbits v
  | Public  => asn.exist "v" ty_xlenbits (r ↦ᵣ term_var "v" ∗ secLeakvar "v")
  | Secret  => asn.exist "v" ty_xlenbits (r ↦ᵣ term_var "v")
  end.

Definition gen_pre {Σ} (specs : list reg_spec) : Assertion Σ :=
  List.fold_right (fun s acc => gen_reg_asn s ∗ acc) ⊤ specs.
```

`gen_mem_asn` / `gen_mem_pre` follow the same shape over `mem_cell`
(`N * val_spec word`, address `term_val (bv.of_N a)`) with `↦ₘ`. `r : gpr`
reaches `↦ᵣ` (which takes a `RegIdx`) through the coercion `gpr_idx`
(`Tables.v`). **An Ltac `match goal` pattern does NOT insert that coercion**:
write `asn_regidx_pts (gpr_idx r) ?t`, not `asn_regidx_pts r ?t` (the latter
silently never matches — `GenProg.gen_regs_q_concretize`).
`gen_pre [] = ⊤`, so the empty-spec case degenerates gracefully.

```coq
(* SpecLists.v (proof side; the kernel states regs_sat): the Public entries' registers.  The Iris layer
   (IrisInstanceBinary.v, shared) still wants a sigma list; EndToEnd.v's
   pub_regs_sig converts at the bridges. *)
Definition gen_public_regs (specs : list reg_spec) : list (Reg ty_xlenbits) :=
  base.omap (fun '(r, s) => match s with Public => Some (gpr_reg r) | _ => None end) specs.
```

## `gen_implpre` — the once-and-for-all `ImplPre`

```coq
Lemma gen_implpre `{sailGS2 Σ}
    (specs : list reg_spec) (γ1 γ2 : RegStore)
    {Σ0} (ι : Valuation (Σ0 ▻ "a"∷ty_xlenbits))
    (HpubReg : declare_public_registers γ1 γ2 (gen_public_regs specs))
    (HND : NoDup (map reg_spec_idx specs))          (* reg_spec_idx := gpr_idx ∘ fst *)
    (HInitRegs1 : …) (HInitRegs2 : …) :
  interp_gprs_with_public_registers γ1 γ2 (pub_regs_sig (gen_public_regs specs)) ⊢
  asn.interpret (gen_pre specs) ι.
```

Converts Iris register ownership into the interpreted symbolic `gen_pre`. For public
registers it uses `regPstsTo_sync_is_nonsync` to unify `NonSyncVal v v` into
`SyncVal v`. The `ι` context is generalized over `Σ0` (backward-compatible with
`[ctx]`) so the same lemma serves the parametric-base bridges. A ~130-line Iris
induction — extensions should reuse it (cf. the concretize trick in the `_rel`
bridge) rather than re-prove it.

## The segment generator: one generator, the exit a TERM

`GenSegment.gen_seg_contract_at base base_a ex code fl regs extra_pre post`
is the ONE block generator — loops, straight segments and FUNCTIONS alike.
`gen_seg_contract … target …` is its abbreviation at `exit_of_off base target`
(a proof that `cbn`s through it needs `gen_seg_contract_at` in the list too).
A function is `gen_seg_contract_at … (term_var "r") … (secLeakvar "r" ∗ pre) …`
with `X1 ↦ᵣ term_var "r"` in pre: the block is entered from every call site
with whatever X1 holds and resumes at `subst cfg_exit`. Validity:
state the block as a `GenSegment.SegSpec` (`MkSegSpec "q" (ExitOff t |
ExitRet "r") code fuel regs pre post`; `ss_contract`/`ss_blk`; for `ExitRet`
the `secLeakvar "r" ∗` is added by `ss_contract`, so `pre` omits it) and
prove it with `GenCompose.blkValid_of_spec`. Inside, `blkValid_of_seg_at_blk`'s
ONLY exit-specific premise `Hex` is "the precondition makes the exit a
SyncVal" (`etable_rel`), discharged by `hex_of_offset_exit` (via
`seg_exit_sync_off`, from the placement) or `seg_exit_sync_pub` (the leading
`secLeak r`). Worked case: `Example/Rsa/RsaSpikeSub.v` (`br_i31_sub`). The
model's JALR is `pc := rs1 + imm` (no `& ~1`), and `is_exit` is syntactic, so
a function's VC needs no "return address outside the code" premise.

**`asn_canon` fixes the conjunct order of every generated pre and post**
(`GenSegment.v` §2b, PLAN-order-free-consume T2). `gen_seg_contract_at`
flattens the assertion to a telescope, hoists every `∃` through `∗`, and
stable-sorts the conjuncts by `Canon.fcls`. "Bound" means the conjunct
mentions a hoisted `∃` binder (`Canon.fm_bound`; a tuple, record, user
predicate or `formula_prop` counts as bound):

| class | conjuncts |
|---|---|
| 0 | `secLeak` over free variables only |
| 1 | equation with a bare-variable side, free only; or a PIN `x = t` (x a bare ∃ binder, t binder-free, `Canon.is_pin`) |
| 2 | chunks, `asn.or`, `pattern_match` |
| 3 | `secLeak` mentioning a binder |
| 4 | equation with a bare-variable side, mentioning a binder, not a pin |
| 5 | other pure, debug |

Since PLAN-consume-scheduler this order is only a HINT. The consume scheduler
(**core-monads**) defers an atom until its evars are pinned and runs pins
first, at run time, so the class order no longer decides success. It still
sets the chunk order, and the written order that breaks ties between
deferred atoms. That is why "publicness before equations" (classes 0/3
before 1/4) still pays: S2's `pick_pref` decides from the facts already known
(**core-solver**). Retiring `asn_canon` is a separate, measured step (PLAN-consume-scheduler
Q5). An assertion containing a `pattern_match` is returned
UNCHANGED (`has_pm`). Soundness: `asn_canon_interp` (`⊣⊢`) and
`asn_canon_interp_ext` (under `extend_to_minimal_pre`). A proof that reads the
shape of a generated contract does
`cbn -[… asn_canon]. rewrite asn_canon_interp. cbn …` (worked cases:
`GenCompose.blkValid_of_spec`, `Example/CountdownRecResult.v`).

A NON-LEAF function (worked case `Example/Rsa/RsaSpikeSub2.v`, a caller with
a frame and a tail call): its `code` is ITSELF AND ITS CALLEES as linked —
a block's table must hold every pc its run reaches, and a callee is reached
through a block on the callee's first instruction, so it must be in the
table. Pin `sp` and the callee-saved `s_i` to the SAME logic variable in pre
and post (that is what lets the caller keep its pointers across the call),
and own the frame as `gen_data_at (sub_id Σ) (t_add sp (-16)) [DCell Secret; …] [env]` — the
generator's cell form, so a whole-program `gen_prog_contract` stating
`DPtr (sp − 16)` + the same cells hands them over unchanged. A tail call's
block exit is the caller's own `r` reloaded by `lw ra`; that only matches
the caller's exit because `peval` drops the same-width `sext` every `lw`
produces (`PartialEvaluation.peval_sext`). Without it the
symptom is `"sexec_cfg_addr: no instruction key matches this pc term"` with
`secLeak (sext r)` in the dumped path condition.

## Register machinery

The two-world register predicates `gen_implpre` builds on
(`declare_public_registers`, `interp_gprs_with_(public_)registers`,
`something_registers`, `regPstsTo_sync_is_nonsync`, the `declare_pub_*` helpers and
their pitfalls) are documented in `.claude/skills/cfgver/references/registers.md` —
read that file when working on this layer.
````

## .claude/skills/cfgver-endtoend/SKILL.md (verbatim)

````markdown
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

**Shortcut for generated contracts:** if the contract came from `gen_contract_param`
or one of the `gen_contract_rel*` builders, you normally never call this directly —
the matching `gen_contract_noninterferent_param` / `_rel*` bridge
(→ **cfgver-gen-contract**) wraps the whole wiring. This skill matters for
hand-written contracts, for understanding/debugging the `ImplPre` obligation, and
for a literal-base `gen_contract` contract: that builder is still live (it has
example and rig users) but its bridge `gen_contract_noninterferent` is **deleted**, so a concrete-base end theorem must either wire through
`cfg_instrs_endToEnd` here or recover that lemma from git history.

> **Data memory?** For programs that read/write data memory use the
> **cfgver-memory** skill — `cfg_instrs_endToEnd_with_memory` and the `_with_mem`
> lemma variants.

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
  "Whole-program generator form"): ImplPre is done once inside; premises are a
  valuation, sync-ness, NoDup, facts, `data_ok`, `data_layout_ok`, the length
  bound, validity. Prefer it for a new example with data or pointer arguments.
- `cfg_instrs_endToEnd` (below, register-only) and `_with_memory`
  (contiguous data) remain for existing callers.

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
this one, `_with_memory`, `cfg_instrs_verified`/`_safe`(`_with_mem`),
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

## The `ImplPre` obligation for `gen_contract` contracts

When `contract = gen_contract …` (→ **cfgver-gen-contract**), the goal after `cbn` is a
pair of `⌜P⌝ ∧ emp` fragments (one per precondition conjunct) followed by
`cur_privilege` and `interp_inv_constant_time`.

**Empty specs** pattern:

```coq
assert (HpubReg : declare_public_registers γ1 γ2 []) by constructor.
eapply (@cfg_instrs_endToEnd ... [] HpubReg jmp_fwd_cfg_contract_gen
  valid_jmp_fwd_cfg_contract_gen init_addr eq_refl).
all: try eauto.
- intros Σ H.
  iIntros "(Hregs & Hpriv & #Hinv)".
  cbn. iFrame "∗ #".                        (* frames Hpriv and Hinv *)
  iSplit; (iSplit; [iPureIntro | done]).    (* decompose ⌜P⌝ ∧ emp per fragment *)
  all: vm_compute; done.
- cbn. by unfold lenAddr.
```

`declare_public_registers γ1 γ2 []` is proved `by constructor` (stdpp's `Forall_nil`
is an iff lemma, not the constructor).
````

## .claude/skills/cfgver-endtoend-internals/SKILL.md (verbatim)

````markdown
---
name: cfgver-endtoend-internals
description: >
  Internal proof structure of Katamaran CFGVer's wiring lemmas — library skill,
  normally reached from cfgver-endtoend or cfgver-memory. Consult when MODIFYING or
  extending cfg_instrs_endToEnd / cfg_instrs_endToEnd_with_memory themselves, or the
  cfg_instrs_verified(_with_mem) / cfg_instrs_safe(_with_mem) lemmas they build on:
  the iApply cfg_instrs_safe proof-body pattern, the double-iFrame idiom, the
  _with_mem call pattern with its implicit-argument asymmetry, and why the _with_mem
  variants exist (empty spatial context in ImplPre). For USING the wiring see
  cfgver-endtoend.
---

# End-to-end wiring lemmas: proof internals

How `cfg_instrs_endToEnd(_with_memory)` are proved inside — needed when extending
them (as was done for the memory variant), not when calling them.

> Only `cfg_instrs_endToEnd_gen` has a real proof body (data at any disjoint
> addresses, `Adequacy.instrsAndDataMemory_at`). `cfg_instrs_endToEnd` (data = `[]`)
> and `cfg_instrs_endToEnd_with_memory` (contiguous data, via `contig_data_layout`)
> are short `refine`s of it. The non-memory `cfg_instrs_verified`/`cfg_instrs_safe`
> are deleted. The idioms below still apply inside `_gen`, which uses
> `cfg_instrs_safe_with_mem`.

## Register-path proof body (idioms; `cfg_instrs_endToEnd` itself is a refine of `_gen`)

```coq
iApply (cfg_instrs_safe γ1 γ2 valid_contract).   (* NOT `contract`: see below *)
all: eauto.
iIntros "(Hregs & Hpriv & #Hinv')".
iApply ImplPre.          (* NOT iApply (ImplPre Σ') — Σ is implicit, inferred *)
iFrame "∗ #".
by iFrame "∗ #".         (* second iFrame closes the residual after the first *)
```

- **`contract` is IMPLICIT**: under `Set Implicit Arguments` it is inferable from
  `valid_contract : ValidCFGVerifierContract contract`, so passing `contract`
  positionally is a type error ("`contract` has type `CFGVerifierContract` while
  it is expected to have type `ValidCFGVerifierContract ?contract`"). Pass the
  validity instead; same for `cfg_instrs_safe_with_mem … μ2 valid_contract`.
- `iApply (ImplPre Σ')` fails with "expected gFunctors": `Σ` is explicit in
  `forall`-with-typeclass position; apply with no argument and let the ambient
  Iris context infer it.
- The **double `iFrame`** is load-bearing: the first frames the register/privilege
  resources, the second closes the residual `interp_gprs` goal. Omitting the second
  surfaces as a "Wrong bullet" error later.

## Memory-path proof body (`cfg_instrs_endToEnd_with_memory`)

```coq
iApply (cfg_instrs_safe_with_mem γ1 γ2 data_specs μ1 μ2 valid_contract).
all: eauto.
iIntros "(Hregs & Hmem & Hpriv & #Hinv')".
iApply ImplPre.
rewrite <- (something_registers HpubReg).
iFrame "Hmem ∗ #".
by iFrame "∗ #".
```

- `rewrite <- (something_registers HpubReg)`: the goal at that point already has
  `interp_gprs_with_public_registers`, so the rewrite goes right-to-left (the lemma's
  LHS is the non-public form).

## Why the `_with_mem` variants exist

`cfg_instrs_safe`'s `ImplPre` starts with an **empty Iris spatial context** — outer
hypotheses are invisible inside it, so memory ownership held outside cannot be
framed in (`iFrame "Hmemdata …"` fails with "not found"). `cfg_instrs_safe_with_mem`
threads `interp_mem_with_public_memory μ1 μ2 data_specs` through as a conjunct in
`ImplPre`'s domain instead.

## Implicit-argument asymmetry

`Set Implicit Arguments` makes `data_specs, μ1, μ2` implicit in
`cfg_instrs_verified_with_mem` (they appear in `ImplPre`'s type; first explicit
argument is `γ1 : RegStore`) but **explicit** in `cfg_instrs_safe_with_mem`
(explicit: `γ1, γ2, data_specs, μ1, μ2, contract`). Passing `data_specs` where a
`RegStore` is expected is the tell.

The same applies to the `gen_contract_noninterferent*` **bridges**, and it
bites when one bridge delegates to another. **Every** data argument — `reg_specs`, `mem_specs`, `instrs`,
`bound`, `fuel`, `init_addr` — is implicit, because
each occurs in some premise's type, so the first *explicit* argument is `HND`. The
tell is a type error naming `NoDup`:

```
The term "map reg_spec_to_rel reg_specs" has type "list reg_spec_rel"
while it is expected to have type "NoDup (map reg_spec_idx (map (concretize_reg ?init_addr) ?reg_specs))"
```

Use the `(name := v)` form (implicits accept it; explicit arguments do not).
**Which ones you must name:** anything the *conclusion* does not mention.
`noninterferent_strong` mentions only `init_addr`, `instrs` (the exit is `init_addr
+ 4 * N.of_nat (length instrs)`) and the two spec lists, so `bound` and `fuel`
float — and so does
`mem_specs` when you are instantiating it at `[]`, for a reason worth knowing:

> **Unification will not solve `map f ?l ≡ []`.** `eapply` on a `map S ?l = map S ?l` lemma against `[] = []` fails with
> *"Unable to unify `map S ?M = map S ?M` with `[] = []`"*. The conclusion's data
> slot is `map (concretize_mem init_addr) ?mem_specs`, so a bare `eapply` can never
> pin `?mem_specs := []`. Supplying it by **name** succeeds instead, because that
> route goes through *conversion* (`map f [] ≡ []` definitionally) rather than
> unification.

Pin all four by name and nothing floats, which also means the "discharge
`valid_contract` FIRST" ordering hazard cannot arise and premises may be
discharged in order. Conversely, the goal-determined arguments (`reg_specs` here)
should be left to unification — but only after the goal has been rewritten into
the concretized form, since `map (concretize_reg ia) (map reg_spec_to_rel rs) = rs`
(`map_concretize_reg_to_rel`) is **not** definitional for a variable list.

## The unified bridge (`gen_contract_noninterferent_u`)

Two real bridge implementations — `gen_contract_noninterferent_u` (general) and
`_u_simple` — over `gen_contract_u`'s two data lists. `_param`, `_param_simple`,
`_rel_classed_simple` and `_rel_bytes_simple` are *thin delegations*, deliberately:
calling `_u` directly costs a goal rewrite, two mandatory named implicits, an
ordering line and two extra bullets at every call site. `_rel` is a THIRD real
implementation (unclassed: its memory half is `gen_mem_pre_rel_concretize` +
`gen_implpre_mem`) for the flat muladd with loop blocks, whose entry ghosts need
one existential per cell. Its exit is
`init_addr + 4·|instrs|`; a caller stating a literal exit must `replace` it
into that form first, or naming `bound`/`fuel` makes the `eapply` miss.

`_u` concludes over the CONCATENATION `word_data ++ byte_data`, matching the
concatenation the trusted side already assumed. Its `ImplPre` therefore splits
both the resource and the hypotheses, via three small lemmas added for it:
`interp_mem_app` (just `map_app` + `big_sepL_app`, since
`interp_mem_with_public_memory` is a `big_sepL`), `gen_init_mem_app`, and
`declare_init_mem_app`.

Three traps when delegating to it, each of which is a *different* answer for the
two granularities:

- **`[] ++ B` reduces definitionally; `A ++ []` does not** (for a variable `A`).
  So the byte-only case needs no goal rewrite, while the word-only case must open
  with `rewrite <- (app_nil_r mem_specs)` and then `rewrite app_nil_r` in the
  `HDataAddrs` and `Hlen` premises.
- **`word_data`/`byte_data` must still be named even when `[]`**, for the
  `map f ?l ≡ []` reason above.
- **`gen_init_mem_app` is `omap_app` — do not hand-roll the induction.** `cbn`
  rewrites `omap` to `list_omap` while the IH keeps it folded, so `rewrite IH`
  fails with "found no subterm". stdpp already has `omap_app`; `unfold
  gen_init_mem. apply omap_app.` is the whole proof.

Ordering constraint worth knowing before moving anything: `_u` depends on
`gen_implpre_mem_bytes`, so **nothing above that lemma can reference `_u`** —
which is why the thin delegations live at the END of `EndToEnd.v`, below the
unified pair, rather than where their predecessors sat.

## What the wiring proofs carry and materialize

The chain threads the gmap instruction ownership
`ptsto_instrs (instrs_of_list (bv.of_N init_addr) instrs)` over the plain
`instrs : list AST` (= `cfg_instrs contract`, via the `contractInstrs` premise),
materialized from raw memory by `instrsAndDataMemory_at`
(code + data words) / `intro_ptsto_instrs` — internally via `big_sepM_insert` with
side condition `instrs_of_list_fresh`. There is no `strip`/`fmap` bridge in
`cfg_instrs_endToEnd*`: that projection
happens ONCE, where `cfg_instrs_verified[_with_mem]` unseal
`ValidCFGVerifierContract` at the top of their proofs (the annotated `instrs'`
exists only from there to the `Qed`; its `blocksSound` comes from
`blocksSound_of_annotsValid`).

## The CLASSED memory `ImplPre` (`gen_implpre_mem_class`)

For a contract built with `gen_contract_rel_classed` (→ **cfgver-gen-contract**),
the data block's `ImplPre` cannot reuse the `gen_mem_pre_rel_concretize` +
`gen_implpre_mem` pair, because no concrete classed builder exists to rewrite
into (the width-index trap, `GenContract.v:536`). `gen_implpre_mem_class` attacks
the rel assertion directly, in four moves:

| step | lemma |
|---|---|
| split the resource list three ways | `interp_mem_partition_rel` (→ `interp_mem_partition` + the `filter_*_concretize` commutations) |
| pinned group | `gen_mem_pre_rel_concretize` + `gen_implpre_mem` — the concretize rewrite IS available for that group |
| public class | `interp_mem_group_pub` + `gen_mem_pub_class_ks_intro` |
| private class | `interp_mem_group_priv` + `gen_mem_priv_class_ks_intro` |

`interp_mem_partition_rel` is provable at all only because Iris's
`big_opL_permutation` applies to index-INDEPENDENT bodies (`λ _ : nat, f`), and
`interp_mem_with_public_memory`'s body ignores the index.

Four traps:

- **The per-group lemmas need only the `is_pub` hypothesis, not `is_exist`.**
  `interp_mem_with_public_memory` branches on the publicness bit and ignores the
  value slot entirely, so the group conversion never has to know the group is
  existential (`Secret`/`Public`).
- **`μ1`/`μ2` are IMPLICIT in `gen_implpre_mem_class`** (they occur in
  `HInitMem1`'s type, under `Set Implicit Arguments`) — and this differs from the
  same statement at a file's top level. Passing them positionally reports
  `"μ1 has type Memory while RelVal ty_xlenbits was expected"`, which reads like a
  statement bug. Passing the whole call by name instead fails too: Coq's
  `(x := v)` accepts implicit names only (`Wrong argument name HInitMem2 (possible
  names: Σ H μ1 μ2)`). The working form is positional and μ-free.
- **`gen_init_mem_filter_pinned`** is why the caller's *unfiltered*
  `declare_init_memory` hypotheses suffice for the pinned group. Its proof needs
  `unfold gen_init_mem in *` — unfolding in the goal only leaves the IH folded and
  `rewrite IH` finds no subterm.
- In this file's notation environment `rewrite A, B` (comma form) is a **syntax
  error**, and so is a one-element delta flag `cbn [map]` (while
  `cbn [map List.filter]` parses) — write two `rewrite`s and `cbn [List.map]`.

## Register-machinery reference

The two-world register ownership predicates these proofs manipulate
(`declare_public_registers`, `interp_gprs_with_(public_)registers`,
`something_registers`, `declare_pub_*`) are documented in
`.claude/skills/cfgver/references/registers.md`.
````

## .claude/skills/cfgver-memory/SKILL.md (verbatim)

````markdown
---
name: cfgver-memory
description: >
  Katamaran CFGVer public-memory infrastructure and data-memory end-to-end. Use when a
  verified program reads or writes DATA MEMORY: cfg_instrs_endToEnd_with_memory,
  cfg_instrs_verified_with_mem / cfg_instrs_safe_with_mem, and the public-memory
  ownership predicates — mem_spec, declare_public_memory, gen_public_addrs,
  interp_mem_with_memory / interp_mem_with_public_memory, the something_memory
  equivalence, and instrsAndDataMemory (splitting raw memory into ptsto_instrs +
  data words). Extends the register-only cfgver-endtoend skill. NOT for the
  memory-word preconditions written INSIDE the contract itself (gen_mem_pre /
  mem_full_spec — use cfgver-gen-contract).
---

# CFGVer public-memory infrastructure

Data-memory extension of the end-to-end wiring. This is the register-machinery
(→ **cfgver-gen-contract** / **cfgver-endtoend**) mirrored for programs that also access
data memory. Read **cfgver-endtoend** first for the register-only base lemma.

`instrsAndDataMemory_at` / `intro_ptsto_instrs` produce the instruction-memory
ownership (`ptsto_instrs`) plus the data-word ownership for you (their proof
mechanics: → **cfgver-endtoend-internals**).

## Types and definitions (proof-side lists in `SpecLists.v`; Iris-level in `Adequacy.v`/`EndToEnd.v`)

The STATEMENT (`Noninterference.v`) does not mention any of these: it says
`mem_sat μ1 μ2 mem` (each block read word by word at `Addr`s). `ni_of_cells`
turns that into the cell-list form below via `SpecLists.mem_sat_declare`.

```coq
(* SpecLists.v: one word of a mem_layout's cells (`cells mem`); the
   bridges work on these lists. *)
Definition mem_cell : Type := N * val_spec (Val ty_word).

(* Prop: μ1 and μ2 agree on every address in the public subset of specs *)
Definition declare_public_memory (μ1 μ2 : Memory) (addrs : list (Val ty_word)) : Prop :=
  Forall (fun a => get_word μ1 a = get_word μ2 a) addrs.

(* The Public cells' addresses *)
Definition gen_public_addrs (cs : list mem_cell) : list (Val ty_word) :=
  base.omap (fun '(a, s) => match s with Public => Some (bv.of_N a) | _ => None end) cs.

(* Adequacy.v: a cell's address as a word, and whether it is Public.  Known and
   Secret cells take the per-run (NonSyncVal) route. *)
Definition cell_addr (s : mem_cell) : bv word := bv.of_N s.1.
Definition cell_pub (s : mem_cell) : bool := match s.2 with Public => true | _ => false end.

(* Two-world memory ownership — all entries as NonSyncVal (raw form) *)
Definition interp_mem_with_memory `{sailGS2 Σ} (μ1 μ2 : Memory)
    (specs : list mem_cell) : iProp Σ :=
  [∗ list] spec ∈ specs,
    let a := cell_addr spec in
    interp_ptstomem (width := 4) (SyncVal a)
      (NonSyncVal (get_word μ1 a) (get_word μ2 a)).

(* Two-world memory ownership — Public cells as SyncVal, the rest as NonSyncVal *)
Definition interp_mem_with_public_memory `{sailGS2 Σ} (μ1 μ2 : Memory)
    (specs : list mem_cell) : iProp Σ :=
  [∗ list] spec ∈ specs,
    let a := cell_addr spec in
    if cell_pub spec
    then interp_ptstomem (width := 4) (SyncVal a) (SyncVal (get_word μ1 a))
    else interp_ptstomem (width := 4) (SyncVal a)
           (NonSyncVal (get_word μ1 a) (get_word μ2 a)).
```

Note this body **ignores the list index** (and, in the public branch, `μ2`). Both
facts are load-bearing for the classed-existential path: index-independence is what
lets `big_opL_permutation` re-associate the resource list by publicness class, and
publicness-only dependence is why a per-group conversion needs no hypothesis about
the value slot. See `gen_implpre_mem_class` in **cfgver-endtoend-internals**.

## `something_memory` equivalence

```coq
Lemma something_memory `{sailGS2 Σ} μ1 μ2 (specs : list mem_cell)
    (HpubMem : declare_public_memory μ1 μ2 (gen_public_addrs specs)) :
  interp_mem_with_memory μ1 μ2 specs ⊣⊢
  interp_mem_with_public_memory μ1 μ2 specs.
```

Usage: `rewrite (something_memory data_specs HpubMem)` rewrites `interp_mem_with_memory`
to `interp_mem_with_public_memory` in the current Iris proof state (including hypothesis
types, since Iris environments are Coq terms).

## `instrsAndDataMemory_at` (data ANYWHERE)

`instrsAndDataMemory_at` is the general form: its data premise is
`data_layout_ok start (length instrs) data_specs` — every cell in range, clear
of the code `[start, start+4|instrs|)`, cells pairwise disjoint
(`ForallOrdPairs data_cell_sep`). Proof: code bytes ++ data bytes are NoDup and
live, so a sub-multiset of `liveAddrs`; `big_sepL_submseteq` peels them off.
`contig_data_layout` derives `data_layout_ok` from a contiguous premise. To prove
`data_layout_ok` for a layout of contiguous RUNS (e.g. code-adjacent data plus
an array behind a pointer), rewrite the cells to `GenProg.data_runs` with
`concretize_run_map` and apply `GenProg.data_layout_runs` — interval
conditions, closed by `lia` (worked example: `CheckScalarPtrResult.v`).

The trusted statement never required contiguity (`noninterferent_strong` takes a
`mem_layout` of blocks at arbitrary addresses).

## `cfg_instrs_verified_with_mem` / `cfg_instrs_safe_with_mem`

Memory-aware variants of the (deleted) register-only `cfg_instrs_verified` / `cfg_instrs_safe` (deleted); with `data_specs = []` they cover that case. The `ImplPre`
parameter also receives `interp_mem_with_public_memory μ1 μ2 data_specs` — they
exist because `ImplPre`'s Iris spatial context starts empty, so memory ownership
must be threaded through as a conjunct rather than framed from outside.

Their call patterns, implicit-argument asymmetry, and proof-body idioms are in the
**cfgver-endtoend-internals** skill (needed only when modifying the wiring lemmas).

## `cfg_instrs_endToEnd_with_memory`

Extension of `cfg_instrs_endToEnd` (→ **cfgver-endtoend** skill) for programs with data
memory. Requires:
- `data_specs : list mem_cell`
- `HpubMem : declare_public_memory μ1 μ2 (gen_public_addrs data_specs)`
- `HDataAddrs` mapping spec indices to concrete addresses (contiguous after instruction region)
- `ImplPre` now also takes `interp_mem_with_public_memory μ1 μ2 data_specs`

The length bound is `4 * |instrs| + 4 * |data_specs| < lenAddr` (combined).

It is a corollary of **`cfg_instrs_endToEnd_gen`**, the one core end-to-end
theorem: same shape, but `HLayout : data_layout_ok init_addr (length instrs)
data_specs` instead of `HDataAddrs`, and the length bound covers the code only.
Use `_gen` directly for data that is not contiguous after the code.
````

## .claude/skills/cfgver-new-example/SKILL.md (verbatim)

````markdown
---
name: cfgver-new-example
description: >
  Recipe for verifying a NEW program end to end in Katamaran CFGVer (the most
  common task): asm_to_ast.py from compiled assembly OR a hand-authored
  synthetic program/loop (e.g. a small-N spike), exit and fuel, contract via
  gen_contract, VC, end lemma. Trigger on "verify this program", "add an
  example", "prove X noninterferent", "write a synthetic version first", "add a
  loop that does Y", including terse follow-ups about code discussed earlier.
  NOT for one layer's details, or merely inspecting a proven lemma.
---

# Recipe: verifying a new example program end-to-end

Every existing example (`swap`, `countdown_mem`, `cmovznz4`, …) follows this shape —
**copy the closest analogue** in `Example/<Prog>.v` + `Example/<Prog>Result.v`
rather than starting from scratch. A new example gets **two** files:

| File | Holds | Requires |
|---|---|---|
| `Example/<Prog>.v` | instrs + specs (statement-relevant), parametric contract, `valid_<prog>_cfg_contract_param` VC | just `Example.Prelude` |
| `Example/<Prog>Result.v` | the end theorem(s) `<prog>_noninterferent[_param]` | `Example.Prelude` + `EndToEnd` + `Example.<Prog>` |

Both go in `_CoqProject` before `Results.v`, the `Result` file is added to
`Results.v`'s re-export list, and the end theorem names are added to the gate's
`AXIOM_CLEAN_THMS` list in `scripts/gate.sh`.

**Do not put the end theorem in `Example/<Prog>.v`.** It would drag `EndToEnd`
(and so `Adequacy`) into the example, serializing that ~85 s chain ahead of every
example instead of letting it build in their parallel shadow — ~40 s of wall time
per -j2 gate build. Only write a `_param` contract/VC; the concrete-base result
is a corollary (a sanity check at a fixed address, PLAN-spec-layer D20), so
a concrete-base VC is dead compile time.

1. **Instructions.** Translate the RV32I assembly (e.g. Compiler Explorer output of
   `clang -O2 -march=rv32i`) into a `list AST` with
   `case_study/RiscvPmp/CFGVer/tools/asm_to_ast.py` — it tags each entry with its
   source line for auditability. Don't hand-transcribe real compiled code.
   **Label resolution works only since 2026-08-03** (`modpow_win_full`, the first
   example translated from real compiled control flow): the directive regex was
   tested before the label regex, so every clang local label (`.LBB0_2:`) was
   eaten as a directive and every branch failed with "undefined label". If a
   listing's last label sits on the dropped `ret`, translate WITHOUT `--drop-ret`
   (so the label still resolves, to one-past-the-end) and delete the trailing
   `RISCV_JALR` entry by hand — a branch to one-past-the-end lands on the
   generator's fall-through exit.
   **Watch for full unrolling:** clang unrolls a loop whose bounds are
   compile-time constants, so a program compiled with its sizes baked in
   verifies nothing about loop control flow. Keep the bounds as runtime
   parameters (as the real source has them) and pin them to public constants in
   the CONTRACT instead.
   **Hand-authoring a synthetic program/loop instead** (no real source to
   translate — e.g. a small-N feasibility spike like `countdown`/
   `countdown_mem`/`key_schedule_loop2`, where a real compiler would just fully
   unroll a small trip count): the script's automatic label resolution is
   exactly what's missing, so this needs manual care — AST constructor field
   order, register aliases, and (the sharpest edge, wrong exactly once already)
   the backward-branch-immediate convention are all in
   **`cfgver/references/asm-vocabulary.md`**.
2. **Exit + fuel.** A generator contract has exactly one exit, the fall-through
   `init_addr + 4*|instrs|`; the end theorem states it as a literal
   (`noninterferent_strong init_addr instrs (init_addr + 4*N)%N …`). If control
   flow can leave elsewhere (e.g. a forward branch past the program), cut at the
   join point so there is one exit (`jump_if_zero` got a trailing `NOP` for
   this), or make it a segment (`gen_seg_contract`, one `target`).
   Fuel must exceed the number of instruction steps actually executed, **with
   slack** (tight fuel shows up as a bare `False` deep in the VC —
   → **cfgver-solve-vc**). **Scaling an EXISTING backward-branch loop example to a
   bigger trip count is NOT just a fuel-tuning exercise**: `vm_compute` itself
   can blow up exponentially in trip count (confirmed on `key_schedule_loop2`,
   N=2→8 already unfinished after minutes) — prove the loop by a loop VC
   instead (**cfgver-loop-vc**), and see **cfgver-scaling-diagnostics** before
   assuming more fuel/timeout will eventually get there.
3. **Contract.** `gen_contract init_addr reg_specs mem_specs instrs fl` (or
   `gen_contract_param reg_specs instrs fuel` — no load address: a parametric
   contract is closed, the bridge takes `init_addr`) — spec-triple formats and public/private/pinned semantics in
   **cfgver-gen-contract**. (Hand-written contracts instead: **cfgver-contracts**.)
4. **VC.** `Lemma valid_<prog>_cfg_contract : ValidCFGVerifierContract ….
   Proof. vm_compute. solve_vc. Qed.` — for a PARAMETRIC-base contract
   (`gen_contract_param`/`_rel`, the usual choice for a new example) add the
   symbolic-base fetch-residual closer:
   `Proof. intros; vm_compute; solve_vc; solve_symbase_fetch. Qed.` Residuals
   and debugging: **cfgver-solve-vc**.
5. **End lemma.** `<prog>_noninterferent : noninterferent_strong …`. Common case
   use the bridge **`gen_contract_noninterferent_param_simple`** (or
   `_rel_classed_simple` when there is data memory — see step 3's note on
   `gen_contract_rel_classed`, which is the default builder there): premises
   NoDup + length-bound (+ `HDataAddrs`/`Hbound` for `_rel*`) + the VC; it
   concludes at the fall-through exit and discharges the exit fact internally.
   Premise-by-premise table: **cfgver-gen-contract**. Gotcha: `HDataAddrs` needs a case
   split on *every* index of `mem_specs`, not just index 0.
6. **Axiom hygiene.** `Print Assumptions <prog>_noninterferent.` must show only
   `pure_decode` and `mmioenv` (the model's inherent parameters). Anything else —
   especially `functional_extensionality` — means a proof took a shortcut; fix it.

**If the program uses data memory:** the old generators want it contiguously
right after the code (the `countdown_mem` pattern). Since 2026-10-02 real
POINTER ARGUMENTS work: use `gen_prog_contract` with `DPtr x` data specs and
`GenProg.gen_prog_noninterferent` (worked example `Example/CheckScalar/
CheckScalarPtr*.v`; see **cfgver-gen-contract**). Loops over arrays: the `arrv`
chunk + ghost-lemma catalogue (**cfgver-arrays**), template
`Example/Muladd/MuladdParamLoopN.v`. Data-memory proof plumbing: **cfgver-memory**.
````
