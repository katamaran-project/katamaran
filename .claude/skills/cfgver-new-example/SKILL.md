---
name: cfgver-new-example
description: >
  Recipe for verifying a NEW program end to end in Katamaran CFGVer (the most
  common task): asm_to_ast.py from compiled assembly OR a hand-authored
  synthetic program/loop (e.g. a small-N spike), exit and fuel, contract via
  gen_prog_contract, VC, end lemma. Trigger on "verify this program", "add an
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
| `Example/<Prog>Result.v` | the end theorem(s) `<prog>_noninterferent[_param]` | `Example.Prelude` + `EndToEnd` + `GenProg` + `Example.<Prog>` |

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
3. **Contract.** `<prog>_regs_q : list (reg_spec_q ["p"∷ty_xlenbits])`,
   `<prog>_data_q : list (data_spec ["p"∷ty_xlenbits])` and
   `<prog>_cfg_contract_param := gen_prog_contract "p" _ <prog>_regs_q
   (asn.formula formula_true) doff <prog>_data_q <prog>_instrs fuel
   (asn.formula formula_true)`, `doff = 4 * length instrs`. No load address: a
   parametric contract is closed, the bridge takes `init_addr`. Register and
   data vocabulary (public/private/pinned, cells, arrays, bytes, pointers) in
   **cfgver-gen-contract**. (Hand-written contracts instead: **cfgver-contracts**.)
4. **VC.** `Lemma valid_<prog>_cfg_contract_param : cfg_vc
   <prog>_cfg_contract_param (cfg_instrs <prog>_cfg_contract_param).
   Proof. solve_param_vc. Qed.` (`solve_mb_vc` with arrays or pointer
   arguments). Residuals and debugging: **cfgver-solve-vc**.
5. **End lemma.** `<prog>_noninterferent_param : fits … → noninterferent_strong …`
   over the Result file's own shallow `<prog>_data : list region` and
   `<prog>_regs`: `ni_of_cells` plus ONE `GenProg.gen_prog_noninterferent`
   application, which concludes at the fall-through exit and discharges the
   exit fact internally. The full proof script, premise by premise, with its
   register-only and pointer variants: **cfgver-gen-contract**, "The end
   theorem". Fixed-address corollaries are sanity checks of `fits`.
6. **Axiom hygiene.** `Print Assumptions <prog>_noninterferent.` must show only
   `pure_decode` and `mmioenv` (the model's inherent parameters). Anything else —
   especially `functional_extensionality` — means a proof took a shortcut; fix it.

**If the program uses data memory:** data right after the code is `DCell`s
(the `countdown_mem`, `cmovznz4` pattern); real POINTER ARGUMENTS are `DPtr x`
data specs (worked example `Example/CheckScalar/CheckScalarPtr*.v`; see
**cfgver-gen-contract**). Loops over arrays: the `arrv`
chunk + ghost-lemma catalogue (**cfgver-arrays**), template
`Example/Muladd/MuladdParamLoopN.v`. Data-memory proof plumbing: **cfgver-memory**.
