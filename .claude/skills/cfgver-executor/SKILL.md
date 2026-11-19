---
name: cfgver-executor
description: >
  Katamaran CFGVer symbolic executor and VC construction (hub for Verifier.v,
  Tables.v, TablesRel.v): sexec_cfg_addr over the term-keyed instruction
  table, the per-step exit test, errors on a pc that matches no table key,
  ptsto_instrs, scfg_verification_condition; also why backward-branch loop
  VCs once scaled badly with trip count (a leaked encodes_instr chunk, fixed
  by chunk GC). NOT for a VC that finishes but leaves False (cfgver-solve-vc),
  the concrete mirror / rsolve (cfgver-refinement), or the soundness chain
  (cfgver-soundness).
---

# CFGVer symbolic executor & VC (hub)

The decision layer: what the symbolic executor computes and how the VC is built
from it. The concrete mirror `cexec_cfg_addr` and the proofs relating the two are
**cfgver-refinement**. History of every rule below:
`.claude/archive/skill-history-cfgver-executor-2026-11-10.md` (the whole
pre-split skill, verbatim).

## Topic skills (load the one your edit touches; hooks enforce it)

| topic | skill |
|---|---|
| loop VC, the self-call at the head, `is_head`, `cfg_vc_loop`, `blockSound_of_loop_vc`, blocks (`ai_block`, `blk_code_in`, `AnnotInstrV`) | **cfgver-loop-vc** |
| ghost annotations: `Annot`, `CLem`, `sexec_ghost`/`cexec_ghost`, the `AST → AnnotInstr` coercions, `strip` | **cfgver-ghosts** |
| the `arrv` chunk and the `clem_arrv_*` catalogue | **cfgver-arrays** |
| what a loop or VC costs, and why | **cfgver-scaling-diagnostics** |

## Where things are

| file | holds |
|---|---|
| `Verifier.v` (Iris-free) | the `CFGVerifierContract` record, `AnnotInstr`/`BlkAnnot`/`SelfCall`, `SInstrTable(W)`, `lookup_instr`/`is_exit`/`is_head`, `sexec_block(_at/_chk)`, `step_after_drop`, `sexec_cfg_addr`, `sexec_triple_addr`, `scfg_verification_condition`, `scfg_loop_verification_condition`, `self_of_blk` |
| `Tables.v` | `instrs_of_list` (gmap by absolute pc, POLYMORPHIC in the element type), `table_of_list p off` (term-keyed), `exit_of_off` |
| `TablesRel.v` | the `itable_rel`/`etable_rel` faith lemmas (sole consumer `EndToEnd.v`) |
| `Contracts.v` | `cfg_vc`, `cfg_vc_loop` over these (**cfgver-contracts**, **cfgver-loop-vc**) |

## The step: `sexec_cfg_addr fuel self first`

```coq
⊢ Sub Σ0 -> SInstrTableW -> SExitTable -> STerm pc -> STerm nextpc -> SHeapSpec (STerm pc)
O    => error "out of fuel"
S n' => if negb first && is_exit exits apc then pure apc else
        match (if negb first && is_head tbl apc then self else None) with
        | Some sc => sexec_block_at (sc_blk sc) (subst (sc_fix sc) trans) apc ;;   (* self-call, cfgver-loop-vc *)
                     demonic np ;; recurse
        | None => match lookup_instr tbl apc with
          | None         => error "no instruction key matches this pc term"
          | Some (wd, ai) => match ai_block ai with
            | Some b => sexec_block_chk tbl b apc ;; demonic np ;; recurse          (* a block fires *)
            | None   => chunk_gc ;;
                        step_after_drop: ghosts_before ;; sexec_instruction ;; ghosts_after ;; recurse
```

- **Dispatch is syntactic**: `Term_eqb (peval apc) (peval key)`, so the pc never
  has to be concrete (`p + 8` matches key `p + 8`; `256 + 8` folds to `264`).
  `lookup_instr` returns the word AND the `AnnotInstr` from one lookup, so they
  cannot disagree. `tbl`/`exits`/`trans` are recursion arguments, persisted each
  step (`persist_itableW`/`persist_etable`).
- **A declared exit STOPS; there is no `angelic_binary`** (2026-09-07). The
  concrete side keeps its angelic exit/execute choice; that is sound because
  `is_exit_sound` runs one way only (cfgver-refinement).
- **`first` (the entry step never stops) is not removable**: a segment whose exit
  is its own start (`exit_of_off base 0` against `asn_init_pc base`) visits the
  address twice with the same pc term. Without it, `pbody 0` fails with residual
  `v = v + 0xffffffff`. Cost: a contract cannot pass THROUGH its own exit.
- **The nextpc after a block is DEMONIC**, by necessity. Passing `apc'` would be
  the "nextpc = pc" strengthening `exec_instruction_prologue` rejects.
- `step_after_drop` is the core step hoisted out of `sexec_cfg_addr`. The
  dead-variable drop it once followed was removed in PLAN-cleanup Phase 3
  (archive `cleanup-dropk-2026-11-19.md`); the name stayed.
- **Don't** reinstate the angelic exit: its exit arm was dead on every non-exit
  step (1.21× on every program), and it made cost depend on slack fuel (archive,
  "A declared exit STOPS"; `diagnostics/table-entry-cost.md` §3d).

## Tables

| type | shape | used by |
|---|---|---|
| `SInstrTable` | `list (Term _ ty_xlenbits * AnnotInstr)` | contracts, `itable_rel`, faith lemmas |
| `SInstrTableW` | `list (Term _ ty_xlenbits * Term _ ty_word * AnnotInstr)` | the executor only |

The word column exists because the word cannot be derived (`pure_decode` is an
axiom with no injectivity). `sexec_triple_addr` introduces all words at once as
ONE variable of `words_ctx n` (a `bv (words_width n)`), sliced per address by
`words_of_slice`; `zip_words` attaches them.

- Always write the ALIAS, never a spelled-out tuple: two signatures that spelled
  it out silently missed a new column (`rexec_triple_addr` in `VerifierRel.v`
  still does).
- `words_width (S n)` must stay definitionally `word + words_width n`, or the
  slices fail to typecheck against `uop.bvtake`.
- Don't de-nest `words_of_slice`: its K(K+3)/2 nodes cost −0.07% when ablated.
- Don't make a word a `term_val` of an opaque `bv`: `Term_eqb` on it runs out of
  memory under `vm_compute` and `native_compute`.
- Refinement: `env_of_words` concatenates plain `bv`, wrapped in `SyncVal` once.
  A `RelVal` concatenation is wrong (`NonSyncVal a a` when sliced back).

## The triple and the VC

`sexec_triple_addr self req tbl exits fuel ens`:
1. `demonic_ctx (Σ ▻▻ words_ctx n)`, then `demonic "a"`, then `demonic "np"` (the
   run's ONLY nextpc variable).
2. `produce req`.
3. Run with `first = true`.
4. `consume ens` with `"an" ↦` the stop pc.

There is no leakcheck: whatever the heap holds after `ens` is dropped.
- `scfg_verification_condition req tbl exits fuel ens` runs it with
  `self = None`. Call it with `(Σ := [ctx])` explicit, since Coq cannot infer it.
- `scfg_loop_verification_condition b …` runs it with
  `Some (self_of_blk b)` (cfgver-loop-vc).

`ens` is the contract's `cfg_postcondition`, which has been REAL since
2026-09-03. `cfg_vc` consumes it at the exit; it is what makes segments
composable.

## `ptsto_instrs`

`ptsto_instrs_w words instrs := [∗ map] a ↦ i ∈ instrs, interp_ptsto_instr (SyncVal
a) (SyncVal (words a)) (SyncVal i)`. `ptsto_instrs` quantifies the word away; the
chain threads `_w` for a FIXED `words` and repacks only at the boundary. Access one
instruction with `ptsto_instrs_lookup words instrs v Hlk`.

## Loop scaling: settled, do not re-diagnose

- Execution-driven `|wctx|` growth has been zero since 2026-08-01. Don't
  re-diagnose it on a loop.
- The driver was a leaked `encodes_instr` CHUNK, now collected by `chunk_gc`. It
  is a different object from the removed `encoded_instr` VARIABLE.
- `Qed` re-runs the executor (the VM cast), so `Qed ≈ vm_compute`. Attack
  `vm_compute`, not the proof term.
- Register-term duplication (k reads per trip ⇒ k^trips) is real but does not
  dominate at practical trip counts. Don't reach for hash-consing on its
  strength.
- Never quote a scaling exponent from one doubling.

Full record: the archive's "Backward-branch loops" section,
`diagnostics/*.md`, **cfgver-scaling-diagnostics**.

Why a term-keyed table at all (parametric base): the "PARAMETRIC-BASE SUPPORT —
READING GUIDE" comment in `Verifier.v` (its `GenContract.v` twin went with
that file, PLAN-cleanup Phase 4; archive
`.claude/archive/cleanup-older-generator-family-2026-11-19.md`).
