# CFGVer layering: measurements, rationale, dead ends

Moved verbatim from `case_study/RiscvPmp/CFGVer/CLAUDE.md` on 2026-11-04 (slimming, PLAN-context-economy); that file keeps a 3-bullet summary. Read before changing which file requires what.

### The light/heavy split (2026-07-27) — DON'T UNDO IT

Every `coqc` process pays a peak-RSS floor. Measured layer costs (bare-`Require`
probes, peak RSS — the only metric worth tuning on here, see below):

| layer | RSS | marginal |
|---|---|---|
| `Semantics` + `Machine` + `Sig` | 1.96 GB | — (55%, irreducible) |
| `+ CFGVer.Spec` (executor instantiation) | 2.32 | **+0.36** |
| `+ Verifier` | 2.32 | +0.00 |
| `+ Contracts` + `GenContract` | 2.32 | +0.00 |
| `+ EndToEnd` (Iris chain) | 3.56 | **+1.24** |

**`Iris` is 3.4x heavier than the whole symbolic verifier layer** — the recurring
intuition that the symbolic executor is the expensive part is measured false.
**`Verifier`/`Contracts`/`GenContract` cost +0.00 on top of `Spec`**, so no split
among those three can move the number. And the executor cannot be dropped by any
file except `Noninterference.v`: every other file names `ValidCFGVerifierContract`
or a generator (`gen_prog_contract`) in a *statement*, whose type must typecheck, so its
closure is mandatory whether or not `vm_compute` reduces it.

Hence the split below targets Iris, not the executor — three files were split so
that the Iris model and the shallow/refine/soundness stack stay OFF the example
path:

| light (no Iris) | heavy (Iris) | boundary |
|---|---|---|
| `Spec.v` — `Assembly`, `Specification` instance, symbolic executor | `SpecIris.v` — shallow executor, `RiscvPmpIrisInstanceWithContracts` | old line 863 |
| `Verifier.v` — `safeE`, `Section Symbolic` | `VerifierRel.v` — `Shallow`, `Relational`, `Soundness` | old `Section Relational` |
| `Tables.v` — reg aliases, list/table builders | `TablesRel.v` — the 5 `itable_rel`/`etable_rel` faith lemmas | old line 175 |

Result: `Contracts.v`, `GenContract.v` (since removed), `Example/Prelude.v` and every
`Example/*.v` dropped 3.6 GB → ~2.46 GB. **Adding an Iris (or `ShallowExecutor`
/ `MicroSail.Soundness`) require to any light file silently puts ~1.2 GB back on
all seven examples**, which is what bounds the gate's `-j`.

**Judge changes here on peak RSS, not wall time.** A full rebuild appeared to
regress ~11% after this split (404 s → 448 s), which prompted a hunt for a DAG
fix. That hunt came up empty and the premise did not survive checking: wall
times on this box swing with `.vo` page-cache state (an *unchanged*
`TablesRel.v` measured 22/43/32 s on three consecutive runs — see
**rocq-timeout-triage** Step 1b). The split was KEPT, on the strength of the RSS
numbers above, which are deterministic. Don't re-open the wall-time question
without user-CPU or back-to-back measurements.


**Keep the two branches independent.** `Example/Prelude.v` deliberately stops at
`GenSegment` (was `GenContract`, removed in PLAN-cleanup Phase 4) and must NOT Export `EndToEnd`: the `Adequacy`→`EndToEnd` chain
costs ~85 s, and today it builds in the parallel shadow of the examples. Making
any `Example/*.v` require `EndToEnd` — e.g. to host its own end-to-end theorem —
serializes those 85 s ahead of every example instead of alongside them. (The
argument here is structural — it lengthens the critical path — not a wall-time
measurement; see the RSS caveat above before quoting any second count.) That is
exactly why the end theorems live in separate
`<Prog>Result.v` files rather than in the examples themselves.

**The one-file-per-program `Result` layout is a DELIBERATE trade — don't merge it
back.** Measured (2026-07-27): each `Example/<Prog>Result.v` is ~5-8 s and 3.26 GB
of which essentially 100% is `Require` load — the proofs are two `apply`s and a
`cbn; lia`. So on a *full* rebuild the 7 files cost ~35 s more CPU than a single
merged `Results.v` would, and merging was considered on those grounds. It was
rejected because the split is what makes a PER-PROGRAM BUILD TARGET possible:
`make Example/Cmovznz4Result.vo` pulls in only Cmovznz4 plus the heavy chain,
whereas a merged `Results.v` requires all seven examples, so checking any single
end theorem would mean building ~224 s of unrelated example VCs. Iteration on one
program beats full-rebuild CPU here. (The 0.80 GB of Iris each Result file carries
but never mentions is real waste — it is inherited transitively through
`EndToEnd` — but it is not recoverable by rearranging files; see the dead-ends
section and `theories/CLAUDE.md` on why `Require` transitivity bounds this.)

### Dead ends — do not retry (2026-07-27)

- **Splitting `SpecIris.v`'s four `Include`s into separate files.** Three
  reasons, any one fatal: (1) `ShallowSoundness.Soundness` takes an
  `(Import HOAR : ProgramLogicOn …)` parameter that `SpecIris.v` never passes —
  the preceding `Include` makes the *ambient* module satisfy it, which is
  precisely why all four live in one module; (2) `VerifierRel` needs both halves
  anyway (`Section Relational` uses the Iris instance, `Section Soundness` uses
  `sound_cexec`/`sound_stm`/`contractsSound`), so the files would stay serial;
  (3) the four `Include`s are only **~4 s of `SpecIris`'s 62 s** — the cost is
  the eight Iris body lemmas (`read_ram_sound`'s `Qed.` alone is 11.7 s).
- **Merging the heavy files to save file-load tax.** `TablesRel` and `Adequacy`
  are siblings (neither requires the other), so `TablesRel` already builds in
  `Adequacy`'s shadow at `-j≥2`. The real heavy path is
  `Spec → SpecIris → VerifierRel → Adequacy → EndToEnd`, and its cost is genuine
  proof work — `rsolve` at `VerifierRel:198` (9.4 s), `consume_sound` at
  `VerifierRel:706` (6.4 s) — that no file arrangement touches.

