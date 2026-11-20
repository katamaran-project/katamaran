---
name: cfgver-memory
description: >
  Katamaran CFGVer public-memory infrastructure and data-memory end-to-end. Use when a
  verified program reads or writes DATA MEMORY: the core end-to-end lemma
  cfg_instrs_endToEnd_gen (data anywhere, data_layout_ok),
  cfg_instrs_verified_with_mem / cfg_instrs_safe_with_mem, and the public-memory
  ownership predicates — mem_cell lists, declare_public_memory, gen_public_addrs,
  interp_mem_with_memory / interp_mem_with_public_memory, the something_memory
  equivalence, and instrsAndDataMemory_at (splitting raw memory into ptsto_instrs +
  data words). Extends the register-only cfgver-endtoend skill. NOT for the
  data specs written INSIDE the contract itself (DCell / DArr / DBytes,
  gen_data_at — use cfgver-gen-contract).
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

Note this body **ignores the list index** (and, in the public branch, `μ2`), so
Iris's `big_opL_permutation` can re-order the resource list freely and a
conversion depends only on the publicness bit, not the value slot. (The
classed-existential `ImplPre` that relied on this was removed with the older
generator family in PLAN-cleanup Phase 4.)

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

## `cfg_instrs_endToEnd_gen`

The one core end-to-end theorem for programs with data memory (its register-only
corollary `cfg_instrs_endToEnd` is in **cfgver-endtoend**). Beyond the register
premises it takes:
- `data_specs : list mem_cell`
- `HpubMem : declare_public_memory μ1 μ2 (gen_public_addrs data_specs)`
- `HLayout : data_layout_ok init_addr (length instrs) data_specs` (above;
  `Adequacy.contig_data_layout` for data contiguous after the code)
- `ImplPre` also receives `interp_mem_with_public_memory μ1 μ2 data_specs`

The length bound covers the code only. For a `gen_prog_contract`, the bridge
`GenProg.gen_prog_noninterferent` calls it for you with `data_specs :=
concretize_data ι (init_addr + doff) data` (→ **cfgver-gen-contract**).
(`cfg_instrs_endToEnd_with_memory`, its contiguous-data corollary with an
`HDataAddrs` premise, was removed in PLAN-cleanup Phase 4.)
