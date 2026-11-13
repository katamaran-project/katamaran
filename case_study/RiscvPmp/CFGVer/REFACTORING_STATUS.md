# CFGVer Refactoring Status & Next Steps

Updated 2026-11-12 after completing VerifierRel split.

---

## ✅ Completed Refactors

### 1. GenSegment.v — Register Conversion Lemmas (REVERTED 2026-11-13)
- **Attempt:** aea980c4 replaced `reg_reduce`'s `rewrite ?rc_*` chain with `simp only [...]`.
- **It never compiled:** Equations' `simp` does not accept `only`
  ("The reference only was not found", GenSegment.v:401); `dsimp only` and a
  parenthesised form fail too. aea980c4 was committed without a build.
- **Reverted** to the rewrite chain in 926a6756. Net change: none.

### 2. VerifierRel.v — Table Machinery Extraction (DONE 2026-11-12)
- **Change:** Moved table definitions & lemmas to TablesRel.v
- **What moved:**
  - Four core definitions: `itable_rel`, `itable_relW`, `wtable_rel`, `etable_rel`
  - Helper lemma: `peval_eqb_inst` (marked TODO)
  - Table soundness lemmas: `is_head_lookup`, `lookup_instr_sound`, `is_exit_sound`
  - Accessor lemmas: `forgetting_*` and `persist_*` for table persistence
  - Iris predicates: `lookup_instr_sound_repₚ`, `is_exit_sound_repₚ`
- **What stayed in VerifierRel:**
  - Refinement-specific block lemmas (`blk_code_in_*_sound`) that depend on concrete concepts
- **Impact:** Consolidates table layer; resolves explicit TODOs at lines 618 & 669
- **Compilation:** both files compile; but fec87fb9 left `Adequacy.v` without the
  `TablesRel` import (`itable_rel` not found, line 1941). Fixed in ad6bef62.
- **Commit:** fec87fb9 — "VerifierRel.v refactor -- consolidate table relations to TablesRel.v"

---

## 🔄 Next Opportunities (Priority Order)

### QUICK WINS (< 1 day each)

#### GenCompose.v — Block-Validity Lemma Unification (~2-3 hours)
**Status:** `hex_of_offset_exit` extracted (ad6bef62); the full unification is `plans/PLAN-segspec.md` (proposal)
**Problem:** Six related block-validity lemmas accumulate 80% duplicated proofs:
- `blkValid_of_loop_blk` — base case
- `blkValid_of_loop_contract` — contract variant
- `blkValid_of_seg_at` — with explicit exit
- `blkValid_of_loop_seg` — segment-specific
- `blkValid_of_seg_at_blk` — split block + segment
- `blkValid_of_loop_seg_blk` — split block + segment + exit

**Proposal:** Factor common proof spine into `Local Lemma` helpers, or define a generic `blkValid_of_loop_generic` with parameter variants as corollaries.

**Cost:** 2-3 hours. Safe refactoring (lemmas proved once, reused across Example/*Result.v files).

**Why:** Reduces code duplication, improves readability, sets precedent for other lemma families.

---

### POSSIBLE LONGER REFACTORS (2-3 days)

#### Verifier.v — Mixed Concerns Separation (~2-3 days, low priority)
**Status:** Documented but deferred
**Problem:** Mixed concerns after growth from BlockVer (838 → 2471 L):
- Section Symbolic: `safeE`, `sexec_cfg_addr`, `scfg_verification_condition`
- CFGVerifierContract record + annotation machinery
- Helper lemmas & solver directives

**Constraint:** `CFGVerifierContract` is here (not in Contracts.v) due to circular-dependency requirement.

**Proposal:** Extract annotation machinery (`AnnotInstr`, `BlkAnnot`) to `Annotations.v` if circular dependency allows.

**Cost:** 2-3 days, but doesn't solve a performance or correctness problem. **Not urgent.**

---

### ✅ NO CLEANUP NEEDED

#### EndToEnd.v (2610 L)
- Grew 47x (55 → 2610 L), but now **stable** and well-organized
- Recent commits show ±50 L changes, not 100s (healthy size)
- Well-structured: adequacy bridge, VC↔WP, refinement, noninterference
- **Leave as-is.** Growth was discovering the soundness chain, not bloat.

---

## Beyond Cleanup: Possible Simplifications

Once the above refactors are done, consider these deeper optimizations:

### 1. Table Machinery Simplification (Phase 2)
**After:** VerifierRel split is complete ✅
**Goal:** Unify `itable_rel` and `itable_relW` via a single parameterized definition
**Rationale:** Currently itable_relW is "DERIVED" from itable_rel + wtable_rel + word refinement. Direct parameterization could reduce indirection.
**Cost:** 1-2 days of careful refactoring (modifies faithfulness proof pattern)

### 2. Table Faith Lemmas Generalization
**In:** TablesRel.v (after consolidation)
**Opportunity:** The five faith lemmas (`itable_faith_weaken`, `itable_faith_of_list_aux`, etc.) may share a common proof structure.
**Rationale:** Could reduce from 5 lemmas → 1 generic + specializations
**Cost:** 2-3 hours; medium risk (foundational lemmas)

### 3. Block-Validity Corollary Deduplication
**In:** GenCompose.v + Example/*Result.v
**Opportunity:** After unifying block-validity lemmas, check if Result files have duplicate instantiation patterns
**Rationale:** Example files may re-prove the same specializations
**Cost:** 1-2 hours; depends on GenCompose refactor

### 4. Solver Rule Consolidation
**In:** Symbolic/Solver.v (outside CFGVer)
**Observation:** `combined_solver` and `solver_generic` may have refactorable common structure
**Cost:** 2-3 days; requires deep understanding of solver architecture
**Priority:** Low (not blocking any current work)

---

## Metrics & Tracking

| Task | Status | Commit | Date | Duration |
|------|--------|--------|------|----------|
| GenSegment rc_* consolidation | ❌ REVERTED (never compiled) | aea980c4 → 926a6756 | 2026-11-13 | — |
| VerifierRel table split | ✅ DONE (Adequacy import fixed later) | fec87fb9, ad6bef62 | 2026-11-12 | 2-3 hours |
| GenCompose `hex_of_offset_exit` extraction | ✅ DONE | ad6bef62 | 2026-11-13 | ~1.5 hours |
| Block-validity dedup | 📋 PROPOSAL under review | plans/PLAN-segspec.md | 2026-11-13 | — |
| Verifier annotation extraction | 📋 READY | — | — | ~2-3 days |

---

## How to Use This Document

- **For next quick win:** Start with GenCompose.v (see "QUICK WINS" section)
- **For research:** Section "Beyond Cleanup" documents deeper optimization opportunities
- **For prioritization:** Files are ordered by urgency and impact
- **For verification:** Each completed refactor links to its commit

---

## Notes for Future Sessions

1. **VerifierRel import order:** After the split, VerifierRel imports TablesRel. Compilation order is TablesRel → VerifierRel (no circular dependency).
2. **Table layer is now consolidated:** All table machinery in one place (TablesRel.v), making future refactors safer.
3. **peval_eqb_inst TODO:** Moved with table defs; consider moving to PartialEvaluation.v in Phase 2 if it becomes a bottleneck.
4. **Lemma variants:** Watch for accumulation of similar lemmas (like block-validity). Use GenCompose unification as a template for similar patterns elsewhere.
5. **Block-validity dedup (2026-11-13):** the first survey here ("28 Result files, 20+ calls to `blkValid_of_seg`") was WRONG: there is no `blkValid_of_seg`, and it counted untracked ZZ probes. Tracked call sites: 7 `blkValid_of_loop_seg`, 5 `_loop_seg_blk`, 4 `_seg_at`, in 7 files; 52 light `gen_seg_contract(_at) (term_var "q") (term_var "q")` constructions in 21 files. Design proposal: `plans/PLAN-segspec.md`.
6. **Build state (2026-11-13):** NOT settled. `EndToEnd.vo` missing (only `.vos`), `GenSegment.vo` older than its source, `CountdownRecResult.vo` deleted, the other Result `.vo`s predate `GenCompose.vo`.
