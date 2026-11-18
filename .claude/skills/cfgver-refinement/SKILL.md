---
name: cfgver-refinement
description: >
  Katamaran CFGVer refinement layer — the concrete (shallow) executor cexec_cfg_addr
  that is refined by the symbolic term-table executor sexec_cfg_addr, the
  RefineCompat relation structure, and the rexec_cfg_addr relational-correctness
  lemma (under itable_rel/etable_rel table-faithfulness premises). Use when reading
  or extending the relational layer, proving a new relational (ℛ⟦⟧) lemma, or
  understanding why the concrete mirror exists at all. NOT for driving or debugging
  the rsolve tactic itself — failures, hangs, memory blowups, missing instances —
  that is cfgver-rsolve. NOT for the symbolic executor's own semantics
  (cfgver-executor).
---

# CFGVer refinement: the concrete mirror + relational correctness

Proof apparatus, not decision logic. `cexec_cfg_addr` (`VerifierRel.v`, Shallow
section) is the concrete `CHeapSpec` executor over a gmap (`instrs !! v`);
`sexec_cfg_addr` (`Verifier.v`) is the symbolic executor over a term table
(**cfgver-executor**). History of this layer:
`.claude/archive/skill-history-cfgver-refinement-2026-11-10.md`.

```
symbolic VC  --(refinement: rexec_cfg_addr, this skill)-->  concrete execution
             --(Iris soundness: cfgver-soundness)-------->  myWP2_loop / leakage
```

## Where the two executors agree and where they diverge

| Decision point | `sexec_cfg_addr` (symbolic) | `cexec_cfg_addr` (concrete) |
|---|---|---|
| fuel | `O` → `error` | identical |
| pc probe | none | `ty.RVToOption apc`: both worlds must agree on the pc (`None` → `error`) |
| stop | DECIDES: `if negb first && is_exit exits apc then pure apc` | ANGELIC: `angelic_binary (if negb first && exit_hit cexit v then pure apc else error) …` |
| self-call (loop VC) | DECIDES: `is_head tbl apc` (not at `first`) fires the loop's own block, then a demonic nextpc | ANGELIC second disjunct: `cexec_block_at b fx v`, `error` if `first` |
| dispatch | `lookup_instr tbl apc` (peval/`Term_eqb`) → (word term, `ai`) | `instrs !! v` → `ai`; the word is `words v` (a TOTAL function) |
| block | rigid match on `ai_block ai` | identical (the same `ai`, by `itable_rel`) |
| step | `chunk_gc`, ghosts, `sexec_instruction`, ghosts, recurse with persisted `tbl`/`exits` | `cchunk_gc`, `cexec_ghosts`, `cexec_instruction … (SyncVal (words v))`, ghosts, recurse |

**Why the asymmetry is sound.** `is_exit_sound` and the `is_head` test hold one
way only (`is_exit ex apc = true -> etable_rel cexit ex ι -> ∃ v, inst apc ι =
SyncVal v ∧ cexit = SyncVal v`). So the symbolic side may be strictly MORE
decisive than the concrete one, which only makes the VC stronger. The concrete
side keeps both angelic choices. `first` forbids stopping or self-calling at the
entry step, because the entry always takes a machine step (`Adequacy.v`).

**Mirror** fuel, the block match and the recursive step. **Don't mirror**
symbolic-only bookkeeping: world-indexed binds (`⟨θ⟩`), `persist_itableW`/
`persist_etable` threading, path conditions, `amsg` payloads (concrete errors are
bare `error`).

The pc probe has no symbolic counterpart: it is a requirement of the two-world
model, discharged by case analysis inside the proof. So `rexec_cfg_addr` cannot
be one `RefineCompat` instance; its cases are case analysis, then `rsolve`.

Above the executors sits `cexec_triple_addr`: demonic Σ/pc intro → ASSUME
`itable_faith`/`etable_faith` at the chosen valuation → `produce req` → run →
`consume ens`. `run` performs **no leakcheck**. The guard makes the triple hold
vacuously except at the one valuation the end-to-end proof discharges it at.

## `RefineCompat` — the relation structure

```coq
Class RefineCompat (R : 𝕊 w -> C -> Prop) (c : C) (w : World) (s : 𝕊 w) ... :=
  MkRefineCompat { refine_compat : R s c }.
```

Key instances in `VerifierRel.v`: `refine_compat_angelic_binary`,
`refine_compat_cfg_verification_condition`. The driving tactic is `rsolve`
(**cfgver-rsolve**). The SAME-LOOKING `refine_*`/`ℛ⟦⟧` names one layer down, in
the generic `SPureSpec`/`CPureSpec` monad (`theories/Refinement/Monads.v`), are
**core-monads**, not this skill.

## `rexec_cfg_addr`

Proved by `induction` on fuel (`rexF0` / `rexFS` carry the cases), given
`itable_relW instrs words tbl` and `etable_rel cexit ex`
(`:= fun ι => ∃ v, inst ex ι = SyncVal v ∧ cexit = SyncVal v`;
`etable_faith_exit_of_off` in `TablesRel.v` proves it for `exit_of_off p off`).

- The symbolic side is always ONE branch, so each case walks into the concrete
  nested disjunction with `refine_angelic_binary_left`/`_right` (`rprop_left`/
  `rprop_right` one level down): stop = left; self-call = right, left;
  dispatch = right, right. Then `rsolve`, with the IH posed as a LOCAL
  `RefineCompat` instance (a hypothesis of class type is an instance) and
  `rexec_block_chk_sep` likewise (its `words` is in neither executor, so it
  cannot be a global instance). `rexF_close` closes what is left: the threaded
  hypotheses transported along the run's worlds (PLAN-cleanup Phase 3).
  `rprop_and` supplies a concrete-only conjunct (the block's `blk_code_in`
  fact, via `blk_code_in_sound_repₚ` in `rexec_block_chk`).
- `rexec_block`'s exit-pc goal closes with `refine_inst_subst` +
  `refine_inst_persist` (`AT := Sub _`).
- **Keep the cases explicitly selected.** A positional script once shifted every
  later block by one goal when one case stopped closing, and surfaced as an
  unresolvable evar far from the cause.

**`itable_relW` vs `itable_rel`:**

- `itable_rel instrs tbl`: the Σ-level, WORD-FREE guard (every key instantiates
  to a `SyncVal` address the gmap maps the same way). What `cexec_triple_addr`
  assumes, the faith lemmas prove, and `EndToEnd.v` discharges.
- `itable_relW instrs words tbl`: the loop-carried relation over the fused
  `SInstrTableW`, adding `inst x ι = SyncVal (words v)` per entry. DERIVED at the
  entry point by `itable_relW_zip` from `itable_rel` + `wtable_rel` + the
  words' refinement. `wtable_rel` is boundary-only, never threaded.

Prefer `itable_relW_zip_pred` over `iStopProof` at the call site: `iStopProof`
folds the whole persistent context into one conjunction, so its intro pattern
breaks when an unrelated hypothesis appears.

`destruct (lookup_instr …)` / `instrs !! v` matches that silently fail to reduce
and stall `refine_bind`: **gmap-pitfalls**.
