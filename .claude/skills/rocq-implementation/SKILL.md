---
name: rocq-implementation
description: >
  Entry point for WRITING, REPAIRING or UNDERSTANDING a Rocq proof script in
  this repo — load BEFORE the first attempt: proof bodies, a failed tactic (lia
  "Cannot find witness", "Wrong bullet", "found no subterm"), any Iris
  proof-mode failure (iApply, iFrame, iMod…), bv/gmap/relational goals, a new
  peval or solver case, mid-proof reference questions (what `NonSyncVal vl vr`
  means, where a framework lemma lives). Sole route to the name-only tier-2
  skills. NOT for what to verify (cfgver-new-example), VC discharge
  (cfgver-solve-vc), secret-data False (secret-data-walls), or slow/killed
  compiles (rocq-timeout-triage).
---

# Writing and repairing Rocq proofs in this repo

Two jobs: iterate on proof scripts at the right cost (§1), and route you to the
skill that already documents the trap you are about to hit (§2). Incidents
behind every rule: `.claude/archive/skill-history-rocq-implementation-2026-11-10.md`.

## 1. Iterate with rocq-mcp, not with `coqc`

A rocq-mcp check costs ~30–100 ms; a rebuild of a heavy file costs minutes.

### The rule

> **Never run `coqc`/`make` on a file you just edited unless the immediately
> preceding action interactively verified the part you changed.**

The relapse always happens at the WIRING step (a binder name, a tactic name),
which feels like plumbing and is not. One confirming compile at the end is
sanctioned; a second consecutive one is the smell. `.claude/hooks/coqc-guard.sh`
enforces this by timestamps. It false-positives on files stale from a merge or a
fresh worktree: raise that with Emiel, do not work around it.

**How much to rebuild once the change is right is `phase-check`'s question**
(changed files, users of changed names, sentinels, `-vos` for the rest; the full
closure only at the merge).

```
rocq_compile_file(file, mode="vos")                # statements only
rocq_compile_file(file, mode="full", keep_vo=True) # proofs; downstream can Require it
```

### `vos` skips proofs, except in a section with variables

`-vos` runs a proof body anyway when the enclosing section has `Context` /
`Variable` binders and no `Proof using`.

| where | `vos` runs proofs? |
|---|---|
| `VerifierRel.v` `Section Soundness`, `Adequacy.v` (`Context {Σ} {GS}`) | **yes** |
| `VerifierRel.v` `Section Shallow` / `Relational`, file top level, plain `Module` | **no** |

So a tactic failure from a `vos` sweep means a sectioned file, and a run of green
`vos` sweeps proves nothing about the others.

### `Solver.v` cannot go through `rocq_compile_file`

It drops `_CoqProject`'s `-arg "-w all"`, so `#[export] Notation dlist_secLeak`
becomes a hard error ("does not support this attribute: export") on a line you
never touched. Use `make -f Makefile.coq theories/Symbolic/Solver.vo` (~5–6 min).
Suspect this whenever an error points at code outside your diff.

### Tool setup facts

- rocq-mcp runs from `~/src/rocq-mcp` (branch `local-coherence`, patches
  `b98208f`: a failing preamble command is an ERROR; `75b474d`: cleanup deletes
  only artifacts this call created). If a preamble's bad `Require` comes back as
  an empty success, or a `make` `.vo` vanishes after a `rocq_compile_file`, the
  patch is not running.
- There are no dune files, and `ROCQ_DUNE_BUILD=0` is set. If a result mentions
  `_build/default` or `dune_build_warning`, `dune-project` came back from an
  upstream merge: keep the deletion.
- `make` (or `coqc` for a `ZZ*` probe) is the oracle for "does it compile";
  rocq-mcp is for checking.

### Choosing a mode

- **File mode** (`rocq_start(file=…, theorem=…)`) is the default for CFGVer files.
  Its replay is coq-lsp-resilient: an earlier failing definition is DROPPED and
  surfaces later as "reference … not found" for a name plainly in the source. If
  you see that, compile with `make` to see the real error.
- **Preamble mode** (`rocq_start(preamble=…)`, then `rocq_check`) is for what
  file mode cannot reach: a `theories/` file whose prefix replay exceeds the 300 s
  cap (`Solver.v` past ~line 2380), a file pet OOMs on (`VerifierRel.v`,
  `Adequacy.v`), or a shape question. A `rocq_start(theorem=…)` timeout is a fact
  about that one mode, not about rocq-mcp.
- **Keep a preamble to `Require`/`Import` lines plus the one lemma under test.**
  Pasting a file's definitions in makes a drifting second copy. A whole day of
  "verified" lemmas once turned out never to have been checked this way.

### A module functor is not an exemption: ask the SHAPE question

Most of `theories/` lives in functors a preamble cannot instantiate cheaply. If
the failure is about shape (a tactic that will not apply, an evar, a bullet, a
context problem, "does this stay transparent across the module boundary"),
restate it over abstract parameters (`Context (Formula : Type) …`) and it
reproduces in ~100 ms. The worked IPM example and its `Persistent`/`BiAffine`
side conditions are in **iris-proofmode**.

When `cbn`/`unfold` stalls on a term you can prove equal by `reflexivity` (a
class-method-then-Fixpoint dispatch, e.g. `instpred` → `instpred_formula`), use
`change OLD with NEW in H`, which is full conversion, instead of more `cbn`.

To see a goal's exact shape without guessing, temporarily make the body
`match goal with |- ?G => idtac "ZZ:" G end. admit.` + `Admitted.`, run `coqc`
in the background, and kill it once `ZZ:` prints. That, and the one confirming
compile, are the legitimate uses of `coqc`.

### Reading rocq-mcp results correctly

- **Check each `Qed.` landed.** Nested `Proof`s are allowed here, so a missing
  `Qed.` does not error: the next `Lemma` opens a nested proof. Look for
  "X is defined" in `feedback`.
- **`rocq_start(theorem=X)` replays the prefix vos-style.** Reaching line 900 says
  nothing about the proofs before it.
- **`state not found`** means the session expired (`ROCQ_MAX_STATES` is the
  default). Restart.
- **A rebuilt `.vo` is invisible to an open session.** Coq does not reload a
  loaded library, so a lemma you just added reads as "No object of basename …".
  Always edit → rebuild → `rocq_start(…, force_restart=True)`. Treat
  `rocq_compile_file`'s "N interactive session(s) … stale dependency state" line
  as that instruction.
- **"makes inconsistent assumptions over library …"** has two causes needing
  opposite fixes:

  | reported by | cause | fix |
  |---|---|---|
  | rocq-mcp | stale **pet** (disk is fine, timestamps prove nothing) | `force_restart=True` |
  | `coqc` / `make` | stale **`.vo`** on a sibling DAG branch, after building one file directly | rebuild the real target's closure, not the single file |

- **A tool failure is not evidence about the file.** Before concluding a file
  cannot be worked interactively, restart pet and `Check` something.

## 2. Route to the skill that already knows the trap

The skills below are **tier 2**: they are listed without descriptions and do not
compete for the initial routing decision, so this table is how you reach them.
Load one when its trigger matches — including *before* your first attempt where
noted, since several of these traps are invisible in the goal statement and only
announce themselves as a confusing failure ten minutes later.

| Load | When |
|---|---|
| **bv-pitfalls** | Any bitvector goal. Load **proactively, before the first attempt** at a new `bv` inequality/monotonicity proof — not only after one fails. Covers `lia` choking on 2^32-sized literals (`bv.exp2 xlenbits`); `Cannot find witness` when the bound you need is *already in context* (`cbn` unfolds `bv.unsigned` in the goal to `Z.of_N (bv.bin a)` while `bv.unsigned_bounds` keeps it folded, so `lia` sees two unrelated atoms — fix with `unfold bv.unsigned in *`); a blanket `cbn` unfolding the width index `xlenbits` into unary Peano so bv-indexed lemmas stop matching syntactically (`cbn -[xlenbits]`); `bv.of_N_add`'s orientation (it *collapses* a sum of two `of_N`s, it does not expand one); and `bv.finite.elem_of_enum` (there is no `all_spec`). |
| **rocq-pitfalls** | A generic tactic error with no Katamaran flavour: bullet discipline ("Wrong bullet"), non-failure-atomic combos like `try (eapply L; eauto)` leaving stray goals, SSReflect `rewrite` syntax surprises, the goal-printing debug settings, open notations hijacking `+`/`-`/`*`/`=` so a plain `N`/`Z` goal type-errors against `Term` (fix with an explicit `%N`/`%Z`), and `injection H as ->` picking the wrong rewrite direction. |
| **iris-proofmode** | Separation-logic proof mode: `iApply`/`iExact`/`iFrame`/`iMod`/`iDestruct`/`iIntros` failures, wands and separating conjunction, fancy updates, persistent vs spatial hypotheses, `big_sepM`/`big_sepL`. |
| **relval-model** | `SyncVal` or `NonSyncVal` appears in your goal or definition and you need to know what it denotes — the relational value model and its homomorphic lifting. |
| **relval-rewrite-over-secrets** | **Before** proving any `peval` case, solver rule, or `Term` rewrite that could touch secret data. If both sides are pure terms the rewrite is automatically sound relationally with **no** `NonSyncVal` case analysis — worth knowing before you build one. |
| **core-solver** | `Symbolic/Solver.v`: how an `assert` is discharged or a branch refuted against the path condition (`solver_generic`'s three stages, `combined_solver`), the linear bv rules S1/S2/S3, `ResimpSecLeak`, and **the recipe for AUTHORING A NEW SOLVER RULE** with the iteration order that keeps you off ~6-minute rebuilds. Path-gated on `Solver.v`. |
| **core-monads** | The generic `SPureSpec`/`SHeapSpec` monad, `sexec`, and the `refine_<combinator>` lemmas: choice combinators, construction-time pruning, the niladic `{w : World}` rule, and why symbolic execution gets slow (term duplication, not forking). Path-gated on `Monads.v` / `SymbolicExecutor.v` / `Refinement/Monads.v`. |
| **cfgver-rsolve** | `rsolve` fails, hangs, dies in a `Qed`, or eats multiple GB; a `RefineCompat` instance is missing and must be written. |
| **pred-modalities** | `assuming`, `knowing`, `forgetting`, `unconditionally`/`□ᵣ`, `sub_acc`, `Acc`/`⊒`, `sub_shift`/`sub_single`/`sub_wk1`, `repₚ`/`eqₚ`, or a bare `Pred w` is in your goal and you need to know what it MEANS — the layer under every refinement proof. Load it **before** touching `Worlds.v`/`UnifLogic.v`, and especially when a refinement hypothesis looks strong but proves nothing, or a `RefineCompat`/`rsolve` step stalls on a hypothesis you cannot use: the usual cause is a modality gone VACUOUS because the step's substitution pinned a variable and the fibre is empty, which is invisible in the goal text. Carries the one-line translation (`forgetting`/`knowing`/`assuming` = `f*`/`∃_f`/`∀_f`, with `knowing ⊣ forgetting ⊣ assuming` proved in the file), why substitution runs backwards on valuations, and the position-mode recipe for checking any of it (pet OOMs on `Refinement/Monads.v`; use `Propositions.v:2723`). |
| **cfgver-wp2** | `semWP2_unfold`/`semWP2_fix` and binary adequacy mechanics — an unreduced match after `rewrite semWP2_unfold`, `env.drop_cat` terms, an `iMod` that cannot eliminate an `inl`/`inr` modality. |
| **cfgver-gen-contract-internals** | Only when **modifying or extending the contract generator itself** (`gen_reg_asn`, `gen_pre`, `gen_implpre`, `declare_public_registers`). Merely *using* `gen_contract` is `cfgver-gen-contract`, tier 1. |
| **cfgver-endtoend-internals** | Only when **modifying the wiring lemmas themselves** (`cfg_instrs_endToEnd`, `cfg_instrs_verified`/`_safe`, the `_with_mem` variants). Merely *using* the wiring is `cfgver-endtoend`, tier 1. |

Not a skill but the same reflex: **`references/peval-mask-algebra.md`** (in this
skill's directory) before adding a `peval` rule or a new `BinOp`/`UnOp`
constructor. It holds the branchless-mask canonical forms (`uop.expand`,
`bop.coalesce`), the five-file plumbing table for a new constructor, and the
traps that make a `peval` rule silently do nothing. Keep this paragraph BELOW the
table: placed between rows it splits the table in two when rendered.

### These are tier 1 — do not wait for this skill

They keep their own descriptions and should fire on their own. If you are here
and one of them is what you actually need, go straight there:

- **cfgver** — the CFGVer hub, for multi-layer or unclear requests
- **cfgver-new-example** — verifying a new program end-to-end (the most common task)
- **cfgver-solve-vc** — discharging a VC: `vm_compute` + `solve_vc`, residuals, bare `False`
- **secret-data-walls** — why a VC over secret data collapses to `False`; the `NonSyncVal ⇒ False` boundary
- **gmap-pitfalls** — `gmap` lookups that will not reduce; stdpp's Zify rewrite breaking `lia`
- **rocq-timeout-triage** — anything running far past its own history, or an actual timeout
- **rocq-compile-oom** (name-only, reached from **rocq-timeout-triage** Step 0) — a compile silently *killed* (`Terminated`/`Error 143`, no Coq error)

## DON'Ts

- Don't give the tier-2 skills their descriptions back to "simplify" routing:
  that arrangement had ten skills competing on overlapping keywords, and none
  fired (2026-07-28, archive "Why this skill exists").
- Don't trust a green `rocq_compile_file` over `make` if dune mode is back: it
  once reported success on a file `make` rejected (archive, "used to report
  SUCCESS").
- Don't spend rebuilds narrowing a module-transparency question: four ~6-minute
  `Solver.v` builds once went to what a 100 ms snippet answered (archive,
  "`try_bvadd_cancel_spec`" incident).
