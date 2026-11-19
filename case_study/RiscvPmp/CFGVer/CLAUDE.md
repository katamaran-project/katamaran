# CFGVer directory notes

Facts that apply to *any* edit in this subtree, not just one task — kept
here (not in the `cfgver` hub skill) so they load unconditionally whenever
Claude touches a file under `case_study/RiscvPmp/CFGVer/`, with no chance of
a skill-routing miss. Task-specific detail (which sub-skill to read for
which layer) stays in the `cfgver` hub skill and its sub-skills.

## File layout and compilation order

Post 2026-07-17 split of the old monolithic `Examples.v`:

`Spec.v` → `Verifier.v` → `Tables.v` → `Contracts.v` → `GenSegment.v` →
then TWO INDEPENDENT BRANCHES that rejoin at
`Example/<Prog>Result.v` (`GenCompose.v` hangs off the heavy branch, after
`Adequacy.v`):

- **example branch (LIGHT, ~2.45 GB):** `Example/Prelude.v` →
  `Example/{MvSwap,Jumps,Countdown,SetX2,Cmovznz4,Precompute,KeyScheduleLoop}.v`
  (mutually independent, each just `Require Import …Example.Prelude`)
- **adequacy branch (HEAVY, ~3.9 GB):** `SpecIris.v` → `VerifierRel.v` →
  `TablesRel.v` → `Adequacy.v` → `EndToEnd.v`

→ `Example/<Prog>Result.v` (one per example; needs its example AND `EndToEnd`) →
`Results.v` (re-export shell only — no proofs; the merge gate's single build
target, so its closure is every result).

`Noninterference.v` sits outside both branches: it depends only on `Semantics` +
`RiscvPmp.Machine`, so it builds in parallel with everything above. `Layout.v` (the statement front-end) sits beside it and requires only it.

### Layering invariants (measurements and dead ends: `.claude/skills/cfgver/references/layering.md`)

- The LIGHT files (`Spec`, `Verifier`, `Tables`, `Contracts`, `GenSegment`,
  `Example/*`) never require Iris / `ShallowExecutor` /
  `MicroSail.Soundness`: that puts ~1.2 GB back on every example. Their heavy
  halves are `SpecIris`, `VerifierRel`, `TablesRel`.
- `Example/Prelude.v` never exports `EndToEnd` (it would serialise the ~85 s
  `Adequacy`→`EndToEnd` chain ahead of every example). End theorems therefore live
  in separate `Example/<Prog>Result.v` files — a deliberate trade, keep it.
- Judge layout changes on peak RSS, not wall time (wall time swings with cache state).

Two traps this created:
- `Tables.v` needs an explicit `Open Scope list_scope.` after its imports.
  `RiscvPmp.Sig` re-imports `ctx.notations`, whose `_ :: _` Binding notation
  hijacks list cons; the file only ever parsed by accident because
  `Import iris.proofmode.tactics.` came last. `Import ListNotations` last does
  NOT fix it — only opening the scope does.
- Names that moved to `VerifierRel` must be referenced as
  `Katamaran.RiscvPmp.CFGVer.VerifierRel.<name>` (`cexec_cfg_addr`,
  `cexec_triple_addr`, `itable_rel`, `etable_rel`, `ptsto_instrs`,
  `ptsto_instrs_lookup`, `rcfg_verification_condition`,
  `sound_exec_instruction`). `safeE` and `scfg_verification_condition` stayed in
  `Verifier`.


`Noninterference.v` is the trusted statement layer (step relations,
spec types, `regs_sat`/`mem_sat`/`in_range`, `noninterferent_strong`) and genuinely does not depend
on the verifier — it requires neither `CFGVer.Spec` nor `RiscvPmp.Sig`.

**When modifying a file, recompile it with `keep_vo=True` before compiling
files downstream of it** — otherwise `Cannot find a physical path bound to …`
errors on the dependents.

Besides the per-file skills below, three topic skills span files and are
gated by edit CONTENT (`skill-path-guard.sh`): **cfgver-loop-vc** (loop/block
VCs, self-calls), **cfgver-ghosts** (annotations, `havoc_regs`),
**cfgver-arrays** (`arrv`).

| File | Contents | Matching skill |
|------|----------|----------------|
| `Spec.v` | `Assembly` instruction-builder synonyms; CFGVer's own leakage-aware `Specification` instance (`secLeakvar`/`inv_leakage`-annotated contracts, distinct from `../Contracts.v`); the SYMBOLIC executor. Iris-free | cfgver-contracts |
| `SpecIris.v` | shallow executor + `RiscvPmpIrisInstanceWithContracts` (the Iris wiring split out of `Spec.v`) | cfgver-soundness |
| `Verifier.v` | `safeE`, `sexec_cfg_addr`, `scfg_verification_condition` (`Section Symbolic`); **and, since 2026-09-22, the `CFGVerifierContract` RECORD + `cfg_map` + `AnnotInstr`/`BlkAnnot`** — the record moved down from `Contracts.v` because `ai_block` carries a contract and `Contracts.v` requires this file (PLAN-contract-ast Phase 4). DATA only: the VC over it stays in `Contracts.v`. Iris-free | cfgver-executor, cfgver-contracts |
| `VerifierRel.v` | `cexec_cfg_addr` (`Shallow`), `rexec_cfg_addr` + `RefineCompat` instances + `itable_rel`/`etable_rel` (`Relational`), `ptsto_instrs` + `sound_exec_instruction` (`Soundness`) | cfgver-refinement, cfgver-rsolve, cfgver-soundness |
| `Noninterference.v` | the trusted KERNEL (PLAN-spec-layer): `val_spec`, `gpr` keys, `reg_spec`, `mem_block`/`mem_layout` (disjointness in the type), `val_sat`/`regs_sat`/`mem_sat` (what a spec says about two runs; addresses read as `Addr`), `clear_of_code` + `in_range` (both CONJUNCTS of the statement: overlap / wrap-around ⇒ unprovable, not vacuous), `noninterferent_strong`; `get_word_read_ram` (byte order = the machine's load). Requires only `Semantics`+`Machine` | cfgver-endtoend |
| `Layout.v` | the statement FRONT-END (D25): `region` (`Word`/`Array`/`Bytes`/`Gap`), `compile` (regions back to back → `mem_layout`, disjoint by shape), `fits`, `compile_clear`, `compile_in_range`. Requires only `Noninterference.v` | cfgver-endtoend |
| `SpecLists.v` | PROOF-SIDE list forms of the specs (NOT on the statement surface): `mem_cell`/`words_at`/`cells`, `gen_public_*`/`gen_init_*`, `declare_*`, and `regs_sat_declare`/`mem_sat_declare` taking the kernel's predicates to them. Light; requires only the kernel | cfgver-endtoend-internals |
| `Tables.v` | reg aliases, `instrs_of_list`, `table_of_list`/`exit_of_off` (the single exit term). Iris-free | cfgver-executor |
| `TablesRel.v` | the `itable_rel`/`etable_rel` faith lemmas (statements mention `Pred w`, hence Iris). Sole consumer: `EndToEnd.v` | cfgver-executor |
| `Contracts.v` | `cfg_vc` (the VC — was `ValidCFGVerifierContract` until 2026-09-22), `CFG_VC_triple`, `Valid_CFG_VC`, `minimal_pre`, `↦ᵣ`/`↦ₘ`, `solve_vc`. The RECORD itself now lives in `Verifier.v` (row above) | cfgver-contracts, cfgver-solve-vc |
| `GenSegment.v` | **LIGHT.** The SELF-CONTAINED segment/loop contract generator (`gen_seg_contract_at`, exit a TERM -- an offset, or a function's return address; `gen_seg_contract` is its offset abbreviation) (a segment is stated as if it were the whole program -- own code, own base, own load address, targets relative to itself; where it sits in a program is a composition fact, PLAN-self-contained-segments.md): `gen_seg_contract`, `SegSpec` (`MkSegSpec "q" (ExitOff t | ExitRet "r") …`, with `ss_contract`/`ss_blk`: THE way to state a block, PLAN-segspec), the Σ-generic `gen_reg_asn_at`/`gen_regs_at`, `seg_addr`; plus the leftovers of the removed older generator family (`GenContract.v`, PLAN-cleanup Phase 4): `gen_reg_asn`/`gen_pre` (the bridge's `gen_implpre` is stated over them), `param_val` (`PVConst`/`PVBaseOff`), `reg_spec_rel`/`mem_spec_rel`. Iris-free | cfgver-gen-contract(-internals) |
| `GenCompose.v` | **HEAVY.** Composition combinators: `contract_run(_w)` (a sealed contract run inside a larger AST program: placement + fit + AST containment), `seg_exit_table_ok` (the exit term is `seg_addr ia target`), `seg_vc_loop`, `blkValid_of_loop_blk` (any split block; takes `Hfix`), `blkValid_of_seg_at_blk` (a generated block, any exit term; `Hex` discharged by `hex_of_offset_exit`/`seg_exit_sync_pub`), and **`blkValid_of_spec`**, the one call-site lemma for a `SegSpec` (every block is valid by its loop VC) | cfgver-soundness |
| `Adequacy.v` | `myWP2_loop`, `create_resources`, `semWP2_*`, `sound_*_myWP2` | cfgver-soundness, cfgver-wp2 |
| `Validity.v` | **HEAVY, small.** `ValidCFGVerifierContract c` (sealed `∃ LV : list (AnnotInstrV blkValid), cfg_vc c (map eraseV LV) ∧ map aiv_instr LV = cfg_instrs c` -- blocks carry their own validity, since 2026-09-29), its intro/elim, `annotsValid_of_V`, `solve_valid`. The ONLY place annotations cross into the bridges: `EndToEnd.v` (re-exports it) and `GenCompose.v` both take it. Own file so those two siblings stay parallel (PLAN-valid-blk-annot Phase 4) | cfgver-endtoend, cfgver-soundness |
| `EndToEnd.v` | `cfg_instrs_endToEnd_gen` / `cfg_instrs_endToEnd`, `gen_implpre`, `gen_implpre_data`; the internal conclusion `ni_cells` (the bridge `gen_prog_noninterferent` lives in `GenProg.v`), and `ni_of_cells` turning it into `noninterferent_strong` given `clear_of_code` and the two `≡ₚ` correspondences; `perm_of_eq`/`solve_cells_eq`/`words_at_repeat` for proving those. The older `gen_contract_noninterferent*` bridges and the memory intro lemmas were removed in PLAN-cleanup Phase 4 (archive `cleanup-older-generator-family-2026-11-19.md`) | cfgver-endtoend(-internals), cfgver-memory |
| `Example/Prelude.v` | shared `Require Export`/`Import` preamble every example re-imports (no defs) | cfgver-new-example |
| `Example/<Prog>.v` | per-program instrs (statement-relevant) + the GENERATOR's spec lists (proof-side since PLAN-spec-layer), parametric contract, `valid_*_param` VC. Only the `_param` form exists — the concrete-base contracts/VCs were removed as dead in 2026-07-27 | cfgver-new-example |
| `Example/<Prog>Result.v` | that program's end-to-end `*_noninterferent[_param]` theorems over its OWN shallow `<x>_data : list region` / `<x>_regs` (`fits … → noninterferent_strong … (compile … <x>_data)`), the `≡ₚ` proof that these equal the generator's specs, and fixed-address SANITY-CHECK corollaries (trusted statement surface, gate-checked) | cfgver-endtoend |
| `Results.v` | re-export shell over the `<Prog>Result.v` files; no proofs | cfgver-endtoend |

## Importing CFGVer modules

Import, do not qualify (Emiel, 2026-10-15, PLAN-imports.md): no
`Katamaran.RiscvPmp.CFGVer.<File>.name` in code. The pattern is `main`'s:

1. one `From Katamaran Require Import …` block at the top listing the
   sibling files used (`RiscvPmp.CFGVer.Verifier`, `RiscvPmp.CFGVer.Tables`, …);
2. top-level `Import <instance>.` for the module instances the file works in
   (`Import RiscvPmpProgram.`);
3. notation modules imported locally, inside the `Section` that needs them;
4. a bare `Require` only for a module used for a handful of names, which are
   then written with a SHORT path: `Adequacy.v` requires `Contracts` this way
   (its assertion notations `↦ᵣ`/`↦ₘ` would clash with the Iris ones) and
   writes `Contracts.loop_post`.

The old rule (bare `Require` + full paths for `Verifier`) existed only for a
name clash with BlockVer, which is out of the build. Reviving BlockVer
alongside CFGVer would bring that clash back.
