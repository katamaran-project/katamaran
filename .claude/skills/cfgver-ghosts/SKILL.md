---
name: cfgver-ghosts
description: >
  Katamaran CFGVer ghost annotations: AnnotInstr (ai_ghost_before / ai_instr /
  ai_ghost_after / ai_block), Annot (AnnotDebugBreak, AnnotLemmaInvocation,
  AnnotCLemma), the CLem catalogue's plumbing (clem_lemma, clemSem),
  sexec_ghost / cexec_ghost / rexec_ghosts / sound_cexec_ghosts, havoc_regs,
  the AST → AnnotInstr coercions, strip / strip_length / fmap_instrs_of_list.
  Name-only; gated by content in the skill-path guard.
---

# CFGVer ghost annotations

Part of the **cfgver-executor** hub. The arrv lemmas themselves are
**cfgver-arrays**. History: `.claude/archive/skill-history-cfgver-executor-2026-11-10.md`,
"Ghost annotations (AnnotInstr)".

## Shape (`Verifier.v`)

```coq
Inductive Annot := AnnotDebugBreak
                 | AnnotLemmaInvocation {Δ} (l : 𝑳 Δ) (es : NamedEnv (Exp [ctx]) Δ)
                 | AnnotCLemma (k : CLem).          (* CFGVer-local catalogue *)
Record AnnotInstr := { ai_ghost_before : list Annot; ai_instr : AST;
                       ai_ghost_after : list Annot; ai_block : option BlkAnnot }.
strip : list AnnotInstr -> list AST := map ai_instr
```

- `AnnotInstr` is a PRODUCT. **Don't** make it a sum (`AnnotAST | AnnotGhost`):
  that was reverted at 13eb91e0, because a sum can hold a ghost with no
  instruction, which made `lookup_instr` return the ghost forever.
- Ghosts are a `list Annot`, not an `option`: two ghosts on one instruction is a
  real case.
- Annotations are TOOL INPUT. `cfg_instrs` is a `list AST`, and the VC is
  `cfg_vc c a` with `strip a = cfg_instrs c` as a bridge premise
  (cfgver-contracts).

## Interpretation

`sexec_ghost a {w : World} : SHeapSpec Unit w` is an ordinary action, bound in
`step_after_drop` as `sexec_before ai ;; sexec_instruction ;; ghosts_after`,
where `sexec_before ai := sexec_ghosts (ai_ghost_before ai) ;; auto_open
(ai_instr ai)` (PLAN-arrv-auto D3, 2026-11-10). `auto_open` adds a
`take_first` before a LOAD/STORE (cfgver-arrays, "Auto-open").

**Concrete mirror of the AUTOMATIC ghosts** (D6a, 2026-11-11). It is not
literal, because the concrete side has no syntactic heap to recompute the
choice from:

- `VerifierRel.cauto_ghosts := fun Φ h => ∃ gs, cexec_ghosts gs Φ h` is an
  ANGELIC ghost list.
- `cexec_before ai` runs the annotated ghosts, then `cauto_ghosts`.
- `cauto_close self` runs `cauto_ghosts` for `Some`, and nothing for `None`.

Refinement (`rauto_open`/`rauto_close`/`rexec_before`) instantiates `gs` with
the list the symbolic side emitted. That is possible because every emitted CLem
is a closed value.

Soundness: `Adequacy.sound_cauto_ghosts` takes the witness. Call it, and
`sound_cexec_before`/`sound_cauto_close`, with `@`, because `Φ`/`h` are
implicit.
Ghosts run AFTER `chunk_gc`, so a debug break dumps the post-GC heap.

| `Annot` | symbolic | concrete | soundness |
|---|---|---|---|
| `AnnotDebugBreak` | `debug (heap dump) (pure tt)` | identity | trivial |
| `AnnotLemmaInvocation l es` | `call_lemma (RiscvPmpCFGVerifSpec.LEnv l) (seval_exps [env] es)` | `call_lemma` | `call_lemma_sound` + `lemSemCFGVerif` |
| `AnnotCLemma k` | `call_lemma (clem_lemma k) [env]` | the same | `SpecIris.clemSem` |

- **Both sides move together or neither does.** A real concrete ghost with a
  stubbed symbolic one is unsound by construction: an `error` refines anything,
  `pure tt` does not. That was reverted on 2026-08-21.
- Refinement: `VerifierRel.rexec_ghosts`, an induction over the list. Soundness:
  `Adequacy.sound_cexec_ghosts`, which fires on the before-ghosts and again on
  the after-ghosts, each time handing back a NEW heap.
- A CLem has no program arguments. Its logic variables are bound ANGELICALLY by
  the array chunk's consume, which comes first (`consume_chunk_angelic`); the
  cell next to it is then matched precisely.
- `havoc_regs regs : Lem ctx.nil` (`Machine.v`) has the same `∃hv, r ↦ hv` pre
  and post. It forgets a register's accumulated term (`br_divrem`: 10.7×/trip →
  flat). A havoced value is possibly-secret, so don't havoc a counter or a base
  pointer. Read `diagnostics/havoc-abstraction-payoff.md` §5b/§5c before using
  it.

## Gotchas

- **Qualify `LEnv`** as `RiscvPmpCFGVerifSpec.LEnv` in `Verifier.v`. The
  functor does not re-export its Specification. Check with `make` or a
  position-mode `rocq_start`, not `vos`.
- **`sexec_ghost(s)` takes an implicit `{w : World}`, not `⊢`.** A niladic
  `⊢` action does not get its world supplied when used bare in a bind
  (`chunk_gc` is the precedent).
- **Don't** turn ghosts into a `Box -> Box` transformer. A bound `debug` IS a
  wrapping one (`ghost_binds_nil` holds by `reflexivity`), so the transformer
  bought nothing and broke tail position. It was reverted on 2026-08-21.
- **Don't** give ghosts their own concrete channel by analogy with `words`.
  Ghosts share the AST's origin, so `cexec_cfg_addr` takes a `gmap _ AnnotInstr`.
- Ghosts on an instruction carrying `ai_block` never run (cfgver-loop-vc).
- Develop ghost-refinement changes in `Example/ZZGhostRefineProbe.v`, not in
  `VerifierRel.v`, which pet cannot open.

## Coercions (`Verifier.v`, deliberately NOT `Local`)

- `AST_AnnotInstr : AST -> AnnotInstr` coerces per element inside a fresh `[...]`
  literal. It needs the companion `Local Arguments List.cons {_} & _ _.`.
- `list_AST_AnnotInstr := List.map AST_AnnotInstr` coerces a whole list that is
  already elaborated (`cmovznz4_instrs`). It is a `list >-> list` coercion that
  is not an identity, hence the `ambiguous-paths` warning; Coq may insert it
  where you did not intend.
  - Symptom when it does not fire (for `ptsto_instrs` / `itable_rel`): "Cannot
    infer the implicit parameter M of fmap".

## The `strip` boundary

Memory speaks `AST`; the executor speaks `AnnotInstr`.

- `strip_length : length (strip l) = length l`. Provide BOTH forms
  (`Hleninstrs_s`, `Hlen_s`, `HDataAddrs_s` in `EndToEnd.v`). Normalising
  everything to one form only moves the stranded goal; this was tried twice.
- `fmap_instrs_of_list : f <$> instrs_of_list b l = instrs_of_list b (map f l)`
  (`Tables.v`) bridges `instrs_of_list b (strip l)` and `ai_instr <$>
  instrs_of_list b l`. It needs `unfold strip` first.
- `instrs_of_list` is polymorphic. Don't add an `annots_of_list` or a
  monomorphic wrapper; the wrapper would break `cbn [instrs_of_list]`.
