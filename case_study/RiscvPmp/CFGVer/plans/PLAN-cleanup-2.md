# PLAN-cleanup-2: proofs and abstractions in the code that survives PLAN-cleanup

Written 2026-11-17 by Fable from a READ-ONLY survey. Started 2026-11-20 (see HANDOFF).
Nothing in this plan was compiled: another agent was working in the tree
(PLAN-rsa Phase 4), so every "saves N lines" is an estimate and every proof
change is a proposal that still has to be tried.

`PLAN-cleanup.md` (the first plan) deletes dead code: the dead-variable drop,
the older `gen_contract_*` family, superseded generations, twinned examples.
This plan is about what is LEFT: repeated proof text, lemmas that exist twice,
helpers that live in the wrong file, and comments that record history.

## HANDOFF

- State (2026-11-20): STARTED on branch `issue/cleanup-2`, created from
  KatamaranRel 1ba8c689. PLAN-cleanup is merged there (2caf492f), and the
  `.vo` files in the main tree are fresh. The four §6 questions are answered
  (see §6). Phases B-F ran as parallel workers plus one build, GREEN at
  f2c7bd8d (details below). Emiel chose "open steps first"; they are done
  through 309c5bf4 (see "Open steps" below). The MERGE waits on Emiel.
- Start condition (met): PLAN-cleanup is merged. Line numbers below are those of
  2026-11-17 on `issue/rsa-muladd` at 436ac946; PLAN-cleanup moves most of
  them. Find every site again by the NAME given, not by the line.
- Phase A (2026-11-20, worker run, WRAPPED UP early at Emiel's request; the
  rest of the plan runs as three parallel workers split by file, with ONE full
  compile at the end). Status per step:
  - DONE: A1 (all listed ranges plus one extra commented lemma attempt in the
    union case of Solver.v), A2 (7 `Search` sites), A3 (the four unused
    definitions; `tools/reach.py` does not exist), A5 (PartialEvaluation.v,
    12 commented-out ranges found by content), A6 (Propositions.v: TODO and the
    two commented-out blocks archived, Emiel Q1), A10 (Contracts.v
    `with_regidx` block; `unfold_asn_regidx_pts` no longer there).
  - PARTLY DONE (conservative trims of dated history / measurements / stale
    statements only): A4 (Solver.v: S2 CHOICE paragraph, resimp COST
    paragraph), A7 (Verifier.v: AnnotLemmaInvocation spike comment, deleted
    entry-points history, BlkAnnot header, exec_instruction_prologue np
    rationale), A8 (Adequacy.v: duplicate ALIASES comment, retraction sentence,
    annotsValid history; Validity.v history parenthetical).
  - NOT STARTED: A9 addition (ZZ citations in non-probe files).
  - KEPT as ambiguous (live design rationale; plan line numbers no longer
    match): Verifier.v `first` block in sexec_cfg_addr (~60 lines),
    SInstrTableW comment, BlkContract header (IT DOES HAVE A CODE FIELD),
    exec_instruction_prologue remainder, Solver.v `per-address access bounds`
    and `PLAN-bv-arith-solver REVISION` blocks, PartialEvaluation rationale
    runs, Adequacy.v CHUNK GC / WHAT A BLOCK PROMISES / THE LOOP RULE /
    PLACEMENT PREMISE comments, Propositions.v other commented-out
    pattern_match blocks (outside A6), Solver.v commented defs near
    peval_formula_relop_neg. The A7 "REWRITE" rows (stale reading guide) were
    not found in the current Verifier.v.
  - Verified: Solver.vo built green after A1-A4 only (make -j1, before the
    A5-A10 edits). A5-A10 and the later A4/A7/A8 trims are NOT compiled: the
    chain build was killed by the coordinator; the single final compile of the
    plan checks them. All Phase A edits are comments, commented-out code, four
    unused Solver.v definitions (rv_crush2, eq_term_relval_eq,
    simplify_eq_{binop,unop}_default_spec') and stray Search commands.
  - Removed text verbatim: `.claude/archive/cleanup2-phaseA-2026-11-20.md`.
- Phases B-F (2026-11-20, 8 parallel blind-edit workers W1-W8 split by file,
  merged 1239aa35, then ONE build, Emiel's call): **GREEN.** `make -k -j1`
  on `Results.vo` + the 9 out-of-closure RSA files (RsaMemcpy/Memset/
  Memmove, RsaSpikeSb/Arrv/Nest/NestValid, RsaMontymul, RsaMontymulOuter)
  exits 0; every `*Result.v` built (7 of them through `rocq_compile_file`
  while coqc-guard's rate limit was up, the rest by make).
  - DONE (compiled): B1, B2, B3, B4, B5; C1, C2, C3, C5, C4 part
    (`solve_blocks_disjoint`, one `data_layout_cons` family); D2, D4 part,
    D5; E4 (itable/etable/wtable); F2, F3, F4, F7, F8 part (`contract_setup`
    inlined).
  - Build fixes (each the blind edit's only error in its file): 46f68822
    (D2 Ltacs take the late-bound names; D4 `iIntros` patterns), 56a2256f
    (E4 `forgetting_rnenv_inst` type annotations), 48ca3180 (Adequacy
    `rewrite <-`, ssr `rewrite -(` does not parse there), 3ae88b44
    (`contract_unseal`'s `c`/`pbase` are implicit), f2c7bd8d (`gen_prog_ni`
    passes only `ni_of_cells`' premises).
  - Risks flagged by workers, now CLEARED by the build: C5's `≡ₚ` cells goal
    (CheckScalarParam/MuladdParam green), C2's `eq_refl` with ghosts, W7's
    VCClose ordering, F4's `arrv_open` names.
  - NOT DONE (skipped by the workers, still open): D1, D3, E3, B6, F1, F5
    (needs B2, now green), F6, C6; D4's bind lemma; C4's Hfit lemma; E4
    `words_rel_of_faith_forget`; F8 leftovers `blocksSound_of_map`,
    `blockFaithful_of_seg_at`; A9; the A4/A7/A8 ranges KEPT above.
  - Leftovers to tidy: `Example/Muladd/MuladdParamClose.v` is a
    `Require Export` shim over VCClose (C1) with qualified Notations; the
    skills cfgver-memory, cfgver-endtoend, cfgver-endtoend-internals,
    cfgver-soundness still name `cfg_instrs_safe_with_mem` (B4 removed it;
    cfgver-soundness's description too, so via skill-routing-maintenance).
  - Not cleaned up yet (ask Emiel): worker worktrees under
    `.claude/worktrees/*`, agent-af2f23b0400d974df, branch
    worktree-agent-a02eb8bedfcfbfb6f, the W1-W8 worker branches.
- Open steps (2026-11-20, one at a time, each checked interactively, Emiel's
  "open steps first"; scope "F1 + inline F8 only"):
  - DONE: F5 Htrip half 338c0148 (`htrip_of_vc`; the rewrite-chain half goes
    to PLAN-triple-shape); F6 586760be (`in_range_at_of_N`,
    `inst_snoc_inv`); D1+D3 81d0fd38 (Solver.v `simplify_eq_val_spec_gen`,
    `rv_close`); F1 33ed8d95 (`sound_exec_cfg_addr_myWP2` arm by arm:
    `exec_stop/self/block/instr_sound` + `exec_sound_all`, statement
    unchanged); F8 2ff2f998 (`blocksSound_of_map` inlined into
    `contract_run`); skills 7a6bc07e (`cfg_instrs_safe_with_mem` gone from 4
    skills); shim 309c5bf4 (MuladdParamClose's qualified Notations removed,
    13 sites unqualified).
  - SKIPPED by Emiel's decision: D4's bind lemma, C4's Hfit lemma, E4's
    `words_rel_of_faith_forget`; `blockFaithful_of_seg_at` KEPT. Also not
    done: C6, E3, B6, A9, the A4/A7/A8 KEPT ranges.
  - Built GREEN after Solver.v: the chain through Adequacy.vo (904.9 s,
    7.58 GB), GenSegment/Validity/GenCompose/EndToEnd, and the sentinels
    under the watchdog (user s): LoopI 39.1, CSL2 12.1, Cmovznz4 16.8,
    RsaCcopy 50.6, CountdownRecResult 19.3, Countdown 7.5, LoopN 7.7,
    RsaMemcpy 16.1 — all at their last recorded baselines (LoopI 40.5,
    RsaCcopy 51.8 with Fail controls). NOT rebuilt: the remaining
    Results.vo closure (incl. MuladdParamResult, RsaSpikeSub{,2}Result,
    touched by the shim commit, Locate-checked only) and the 9
    out-of-closure RSA files: the merge gate builds the closure; the RSA
    files need an explicit build (phase-check list).
- Next step: the MERGE into KatamaranRel (`--no-ff`, the gate builds
  Results.vo's closure, ~35-40 min; comprehension check with Emiel first),
  plus an explicit build of the 9 out-of-closure RSA files. Waits on Emiel.
  Not pushed.

## 1. What the survey found, in one page

Five readers each read one layer; I read `theories/Refinement/Monads.v`
L1824–2290 and `Propositions.v` `psafe_safe` myself and spot-checked the
readers' main claims by grep and by reading. "CHECKED" below means I
re-ran the grep or read the lines; "READER" means only the reader saw it.

1. **There is no large structural win left in the executor, its concrete
   mirror, or the Iris layer.** The two ideas that looked biggest are
   rejected (§5): one executor instead of `sexec_cfg_addr` + `cexec_cfg_addr`,
   and table-driven `clem_arrv_*` lemmas.
2. **The largest single item is comments and commented-out code**, about
   900–1,100 lines over `Verifier.v`, `Adequacy.v`, `Solver.v`,
   `PartialEvaluation.v`, `Propositions.v`. Mechanical.
3. **The example files hold the shared VC closers.** `solve_mb_vc`,
   `mb_search`, `rv_leaf`, `bv_lin` and about 15 generic bitvector lemmas are
   defined in `Example/Muladd/MuladdParamClose.v`; 45 non-probe files import
   it (CHECKED). `Example/Rsa/RsaCcopy.v` has a near-copy of the whole family.
4. **Six heavy `*Result.v` files still use a hand-written annotation list**
   with its own `_erase`/`_code` lemmas (16 `_erase` lemmas, CHECKED) where
   the newer files get both by `eq_refl`.
5. **Proof duplication proper** is real but moderate: about 90 lines in
   `Solver.v` (`*_val_spec` twins, CHECKED by `diff`: 2 differing hunks in 94
   lines), about 50 in the `plus` case of `simplify_eq_spec`, about 80–100 in
   the consume scheduler of `Refinement/Monads.v`, about 100 in the end
   theorems of the newer examples.
6. **After the drop is gone, `rexec_triple_addr` and the two `rcfg_*` lemmas
   can probably go back to `rsolve`.** This is the one place where Emiel's
   "use rsolve properly" suspicion is confirmed by the source: a comment at
   `VerifierRel.v` L2839 says the proof "was a bare `rsolve`" until the
   `OmegaIndep` premise came in.

Estimated total: 1,700–2,100 lines, of which about 1,100 mechanical.

## 2. Who executes what

Same convention as PLAN-cleanup §3.

| Tag | Meaning |
|---|---|
| [Haiku] | Editing only, from an exact list of ranges or an exact before/after text. Runs no build. |
| [Sonnet] | Deletions, moves, comment triage, sweeps over many files, driving Haiku, running the builds for a step whose proofs do not change. |
| [Opus] | Any step where a proof script or a lemma statement must be designed or changed. |

Rules for every step (they repeat PLAN-cleanup's, because a fresh session
reads this file alone):

- Load `rocq-implementation` before the first `.v` edit; the hooks deny
  otherwise. One Bash call is an edit OR a guarded command, never both.
- Never run `make`/`coqc` on a just-edited file unless the change was checked
  interactively first (rocq-mcp). `Solver.v` cannot go through
  `rocq_compile_file`; use `make -f Makefile.coq theories/Symbolic/Solver.vo`.
- Build with `-j1`. How much to rebuild after a step: the `phase-check`
  skill. The full gate runs once, at the end, after asking Emiel.
- Removed text goes verbatim to `.claude/archive/<topic>-<date>.md`, with a
  one-line pointer left at the site when the text explained a live design
  choice.
- Commits: `WIP (LLM): …`, `git add -u` plus named new files, never
  `git add -A`. Never push or merge into `main`.
- No trusted statement changes: `Noninterference.v`, `Layout.v`, the
  statements in `Example/*Result.v`, the `*_instrs` lists. A step that would
  need one stops and asks.
- **Stop conditions, all steps:** (1) a proof that the step said "does not
  change" fails: stop, report the goal, do not repair it by hand; (2) a VC
  takes more than 1.5× its baseline CPU time or memory: kill it and report;
  (3) the step needs more than twice its estimated effort: report and ask.

## 3. Phases

Order: A (no proof changes) → B (small merges) → C (examples) → D
(`theories/` proofs) → E (after the drop removal) → F (Iris layer). A–D are
independent of each other; E needs PLAN-cleanup Phase 3; C2/C4 need
PLAN-cleanup Phase 4 and Phase 6 step 2.

This plan REPLACES PLAN-cleanup Phase 6 steps 3 and 5 (they named the same
merges without locations). Phase 6 steps 1, 2, 4 and 6 stay there.

### Phase A — comments, commented-out code, dead definitions (no proof changes)

Every step: [Sonnet] reads each range and classifies it KEEP / TRIM /
ARCHIVE, writes the exact line list, [Haiku] applies it, [Sonnet] rebuilds
the file (comment-only edits cannot break a proof, but a mis-cut `*)` can).

**A1. `theories/Symbolic/Solver.v` — commented-out code, about 220 lines.**
Ranges (CHECKED that the first and last lines are comment lines):
L2232–2357 (126), L2391–2412 (22), L4922–4954 (33), L5042–5060 (19),
L5065–5068, L1603–1610. Archive verbatim, no pointer needed.

**A2. `Solver.v` — stray `Search` commands in live proofs.** L176, L192,
L1809, L1844, L1854, L1918, L2798 (CHECKED; L2411 and L2420 are inside
comments and go with A1). Delete the `Search …` sentence only; on L1809,
L1844, L1854 it shares a line with tactics that stay.

**A3. `Solver.v` — unused definitions, about 60 lines.** One mention each in
all of `theories/` and `case_study/` outside probes (CHECKED): `rv_crush2`
(L1566–1580), `simplify_eq_binop_default_spec'` (L1419),
`simplify_eq_unop_default_spec'` (L1439), `eq_term_relval_eq` (L1242).
`rv_crush_if` is LIVE. Run `tools/reach.py` on the file first; it may list
more.

**A4. `Solver.v` — dated history blocks, about 250 lines (READER, the
classification is a guess).** Candidates: L2846–2880, L3350–3362, L4051–4080,
L5071–5096, L5252–5274. Keep the sentence that says why the rule exists;
archive measurements and revision logs.

**A5. `theories/Symbolic/PartialEvaluation.v` — commented-out code outside
the block PLAN-cleanup already removes (L2017–2346), about 100 lines
(READER).** L762–783, L1827–1833, L2897–2910, L3287–3300. The runs at
L840–869, L1298–1323, L1341–1366, L1699–1721, L2581–2603 are rationale:
KEEP.

**A6. `theories/Symbolic/Propositions.v` `psafe_safe` (L2907–3134).** About
125 of its 226 lines are a commented-out older proof (L2928–2935,
L3011–3131; CHECKED by reading; from commit 3280b064, 2025-11-28, so
pre-LLM). The TODO at L2906 ("Two false goals admitted") is stale: the proof
ends in `Qed`. Archive the block, delete the TODO. This is upstream-era
text: **ask Emiel before archiving** (§6 Q1).

**A7. `Verifier.v` — 1,195 of 2,495 lines are comment-only (READER count).
Target: remove 250–350.** Per block:

| Lines | Verdict |
|---|---|
| L1–46 | KEEP |
| L711–748 | KEEP about 10 lines; "written three times" story → archive |
| L828–870 | STALE reading guide (names `Examples.v`, `refine_guard`): REWRITE, [Opus] or Emiel |
| L967–1008 | KEEP, trimmed |
| L1009–1070 | drop essay → archive, pointer to `plans/PLAN-lvar-drop.md` (goes with PLAN-cleanup Phase 3 if not already done there) |
| L1470–1500 | stale ("angelic_binary between exit/execute", "PHASE 3 dead code") → delete with the drop |
| L1739–1783 | `trans` rationale: REWRITE, not delete (`trans` is still used by the self-call's `sc_fix`); "SPIKE 2" → archive |
| L1795–1835 | KEEP |
| L1933–2008 | KEEP about 40 lines (`first`, soundness, self-call rationale); the "replaced angelic_binary on 2026-09-07" story and the 74.2M-word measurement → archive |
| L2314–2351 | KEEP (holds the "do not retry `term_val words`" trap) |

**A8. `Adequacy.v` — 628 comment lines (READER). Target: remove 100–150.**
Candidates: L2201–2219, L2274–2291, L1492–1508, L2411–2424, L1875–1880,
L1866–1871, L1967–1977, L2023–2027, L1996–2013, L964–967, L919–921; the
5-line "ALIASES" comment exists three times (L1934–1938, L2093–2097,
L2357–2361): keep one. `Validity.v` L125–132.

**A9. Example files.** Covered by PLAN-cleanup Phase 6 step 4. One addition:
non-probe files cite untracked `ZZ*` probes (CHECKED: 14 files, e.g.
`RsaMontymulFn.v`'s header cites `ZZMontymulFnEqs.v`). When a probe is
archived, replace the citation by the archive path or delete it.

**A10. `Contracts.v` (CFGVer).** Commented `with_regidx` block L813–819:
delete. `unfold_asn_regidx_pts` (L829): 2 mentions in the repo (CHECKED),
probably its definition and a comment; delete if `reach.py` agrees.

Check for Phase A: each edited file builds; `git diff --stat` shows only
deletions and comment edits, except A2/A3.

### Phase B — small merges, statement-neutral

**B1. [Sonnet] `Adequacy.v` `span_to_run` / `run_to_span` (L2236–2256).**
Character-identical proofs (CHECKED). One lemma stating `⊣⊢`; users L2324,
L2350; the same three tactics are inlined again at L2337–2338. About 10
lines.

**B2. [Sonnet] `VerifierRel.v` `rcfg_verification_condition` /
`rcfg_loop_verification_condition` (L2827–2869).** Identical bodies (CHECKED
by reading); they differ in `self` (`None` / `Some (self_of_blk b)`) and the
context. One lemma over `self`, the two names kept as one-line corollaries
(they are named in `CFGVer/CLAUDE.md`). About 20 lines. Do it AFTER Phase E
step E1, which changes the body.

**B3. [Sonnet, try; Opus if it fails] `VerifierRel.v` `mono_*`.** 12
`Monotonic (MHeapSpec eq)` instances (L159–161, L171–173, L461–517, about 55
lines). No other CFGVer file mentions `Monotonic` or `mono_c` (CHECKED).
They are INSTANCES, so a typeclass search may still use them: delete them,
build `VerifierRel.vo` then `Adequacy.vo`. If either fails, restore and
record which lemma needed them. Check the `Import (hints) CStoreSpec.` at
L461 too.

**B4. [Sonnet] `EndToEnd.v` `cfg_instrs_safe_with_mem` (L195–228).** A
wrapper with the premises of `cfg_instrs_verified_with_mem` (L106) and one
user, `cfg_instrs_endToEnd_gen` (CHECKED: 2 mentions). Inline it. About 35
lines. Two skills name it (`cfgver-memory`, `cfgver-endtoend-internals`):
fix them in the same commit.

**B5. [Opus] `theories/Symbolic/Solver.v` contradiction lemmas
(L5112–5150).** `formula_propeq_neq_contra` and its primed twin have the
same proof with the premise's arguments swapped; likewise
`formula_neq_propeq_contra`. Derive each primed lemma from the unprimed one
by commutativity. About 12 lines. Only user: `formula_refuted_by_spec`
(L5175).

**B6. [Sonnet] `Adequacy.v` `later_if` (2 uses) and `pure_keep` (3 uses:
L1801, L2317, L2320).** Inline only if the call sites do not get longer;
otherwise leave. Low value; skip under time pressure.

**B7. The end-to-end theorem twins (PLAN-cleanup v1 named `EndToEnd.v`
L1306, L1387, L1436; v2 dropped the item).** Checked now: there is nothing
to merge. `cfg_instrs_endToEnd` (L1387) and `cfg_instrs_endToEnd_with_memory`
(L1436) are already `refine (@cfg_instrs_endToEnd_gen …)` wrappers (L1421,
L1478). `cfg_instrs_endToEnd` has users outside the older family
(`CountdownRecResult`, `PaddedLoopResult`, `GenCompose`; READER), so
PLAN-cleanup Phase 4 must KEEP it. `_with_memory` is used only at
`EndToEnd.v` L1901 and L2014, both in the older `gen_contract_noninterferent*`
bridges: it dies with them in PLAN-cleanup Phase 4.

### Phase C — the examples

**C1. [Sonnet moves, Opus decides the split] Move the shared closers out of
an example file.** `Example/Muladd/MuladdParamClose.v` (387 lines) holds
`bv_lin` (L172), `rv_leaf` (L255), `mb_search` (L354), `solve_mb_vc` (L376)
and the generic lemmas `unsigned_shiftl_c`, `unsigned_shiftr_c`,
`unsigned_land_ones`, `sext_id32`, `ult_Z`, `ule_Z`, `Z_ult`, `Z_ule`,
`rv_eq_of_proj`, `SyncVal_inj`, `rv_bvadd_solve*`. Proposal:

- a new LIGHT file `CFGVer/VCClose.v` (after `Contracts.v`) with the
  tactics; `MuladdParamClose.v` becomes `Require Export` of it for one
  commit, then the 45 importers are rewritten ([Haiku], exact list from
  `command grep -rl`);
- the pure bitvector lemmas go to `theories/Bitvector.v` only if Emiel wants
  them upstream (§6 Q2); otherwise they stay in `VCClose.v`.

No VC term changes, so no VC should change cost; check three VCs
(`MuladdParamLoopN`, `RsaMemcpy`, `RsaMontymul`) against baseline anyway.
Saves no lines; it removes a wrong dependency.

**C2. [Opus first file, Sonnet the rest] Old-style heavy files: use
`withBlksV` and `eq_refl`.** Six files build `X_annotV` with a hand-written
`List.map (fun '(i, ins) => … if Nat.eqb i N …) (combine (seq …) instrs)`
and then prove `X_erase` and `X_code` by the same 4- and 5-line scripts:
`RsaSpikeSubResult.v` (L69–160), `RsaSpikeSub2Result.v` (L74–130),
`RsaCcopyGateResult.v` (L64–145), `MuladdParamResult.v` (L112–190),
`CheckScalarParamResult.v` (L66–120), `CheckScalarPtrResult.v` (L65–77).
The newer files (`RsaMuladdValid.v`, `RsaTmontValid.v`) write
`withBlksV (blkAt i B B_valid …) annot` and pass `eq_refl eq_refl`.
`RsaMontymulValid.v` and `RsaSpikeNestValid.v` are in between: `withBlksV`
but still `_erase`/`_code` lemmas by `reflexivity` (L105–168; L88, L105),
which the `eq_refl` arguments make redundant.

Needs PLAN-cleanup Phase 6 step 2 (`Example/BlkHelpers.v`). Pilot on
`CheckScalarPtrResult.v` (smallest). UNVERIFIED: that `eq_refl` type-checks
when the annotation list has non-empty ghosts (`tail_before i` /
`tail_after i`). If the pilot's `eq_refl` does not check within a minute,
keep `_erase` as a `reflexivity` lemma and convert only the list. About 120
lines over the six, about 30 more in the two in-between files.

**C3. [Sonnet, Haiku edits] Identical definitions defined several times
(CHECKED by grep).** To `Example/Prelude.v` (light, no proofs):

| Name | Copies |
|---|---|
| `cl (k : CLem) : Annot := AnnotCLemma k` | 7 non-probe files |
| `t_end` (`a + n` form) | `RsaMemmove.v` L55, `RsaCcopy.v` L185, `RsaMemcpy.v` L47, `RsaMemset.v` L41. `RsaSpikeSub.v` L114 has ANOTHER body under the same name: rename that one first (`t_end_sub`) |
| `asn_in_range` | `MuladdParam.v` L24, `MuladdParamTail.v` L27, `MuladdParamLoopD.v` L49 |
| `t_off` | `MuladdParam.v` L21, `MuladdParamTail.v` L24, `MuladdParamLoopD.v` L33 (READER) |
| `k_mask31` | `MuladdParamLoopI/K/M.v` L8, `MuladdParamTail.v` L55 (READER) |

The definitions are transparent and `vm_compute` unfolds them, so VCs do not
change. Stop if an `Import` order makes a name ambiguous. About 40 lines.

**C4. [Opus] Layout and disjointness helpers out of the Result files.**

- Four `blocks_disjoint` proofs: `sub_call_disjoint`
  (`RsaSpikeSubResult.v` L171), `cc_disjoint` (`RsaCcopyGateResult.v` L152),
  `check_scalar_ptr_disjoint` (`CheckScalarPtrResult.v` L93),
  `sub2_call_disjoint` (`RsaSpikeSub2Result.v` L133). The last one's script
  (`FOP_cons`, `repeat (first […])`) is general: make it a tactic
  `solve_blocks_disjoint` next to `ni_of_cells`.
- `data_layout_cell_cons` (`RsaSpikeSubResult.v` L223, 25 lines) and
  `data_layout_cons` + `cell_sep_runs` (`RsaCcopyGateResult.v` L206–231) are
  alpha-variants: one copy, in `GenProg.v`.
- The `Hfit` block at the start of each end theorem (8–10 lines, 4 files):
  one lemma.

About 60 lines. Proofs of end theorems change, statements do not.

**C5. [Opus] A wrapper for the newer bridge.** `gen_prog_noninterferent`
(`GenProg.v` L112–179) has 6 users. In all six, five premises are discharged
by the same text (READER): `Hp` by `reflexivity`, `Hsync` by
`repeat constructor`, `HND` by `apply Prelude.nodup_fixed. reflexivity`,
`Hlen` by `lia`, `valid` by `exact X_valid`; and each then applies
`ni_of_cells` with the same four side goals. Proposal: `gen_prog_ni`, which
takes decidable premises as `= true` hypotheses closed by `eq_refl`, and
concludes `noninterferent_strong` directly; plus a tactic
`solve_data_layout` for `HLayout`. About 15 lines × 6 files, and the end
theorems become readable. A Result file costs about 7 GB to build: pilot on
`CheckScalarPtrResult.v`, then one at a time.

Do C4 and C5 in the same pass over each file: both rewrite the same proof.

**C6. [Opus, only with measurements] One closer with the leaf as a
parameter.** `RsaCcopy.v` L45–155 copies the closer family (`bv_lin_cc`,
`rv_leaf_core`, `rv_leaf_cc`, `mb_search_cc`, `solve_cc_vc`, `solve_cc_all`;
about 110 lines); `RsaMuladdM.v` L131–137 has `solve_msM_vc`. Each copy
exists because the stock leaf was too slow or split too many cases there
(the files say so). Proposal: `mb_search` and `solve_mb_vc` take the leaf
tactic as an argument; the two files pass theirs. Removes `mb_search_cc`
and `solve_cc_vc` (about 25 lines), NOT the leaves. HIGH risk for a small
gain: measure every affected VC before and after; skip if C1 was enough.

**C7. Not planned, recorded:** sharing the RSA register lists and the
`ms_limbs` pre/post shape (about 50 lines) changes VC terms of the 4–10 GB
VCs; normalising the 50 negative controls' spelling
(`Fail solve_mb_vc` / `Fail solve [solve_mb_vc]`) saves nothing. See §5.

### Phase D — proofs in `theories/`

`Solver.v` takes 5–6 minutes per build and cannot be opened interactively
past about L2380. Develop each helper lemma in preamble mode over abstract
parameters first (`rocq-implementation` §1), then one build.

**D1. [Opus] `Solver.v` `simplify_eq_val_spec` (L1283–1376) and
`simplify_propeq_val_spec` (L1965–2056).** 94 lines each; `diff` shows two
hunks: the statement (`dlist_eq` / `dlist_propeq`) and one sub-case
(`pose proof eq_term_val_eq; crushPredEntails3; congruence` against
`inversion H0. congruence`) (CHECKED). One lemma over an arbitrary
`dlist_eq` with the two facts the sub-case needs as hypotheses, instantiated
twice. Keep both names, and keep the `#[local] Opaque` and `Hint Resolve`
lines after each (L1377–1378): `arw` depends on them. If the generic
statement makes `arw` stop firing, fall back to a local `Ltac` holding the
shared 90 lines. About 90 lines.

**D2. [Opus] `simplify_eq_spec`, `plus` case (L1611–1686).** Six copies of
an 11-line block (`destruct (Term_eqb_relval_spec …)`, `apply secLeakT_spec
in H1`, `specialize (fromEntails0 ι Hwco I)`, `rv_crush`). One helper lemma
with the `secLeakT` fact and the IH as premises. The `and`/`or` cases
(L1704–1739) and the four `inl`/`inr` cases (L1804–1835) are near twins of
each other: same treatment if D2's lemma shape carries over. About 50 + 25
lines.

**D3. [Sonnet, after D2] A local tactic for the closer.**
`constructor; intros ι _; cbn; destruct inst, inst; split; intro H;
rv_crush` in variants: `rv_crush` 30×, `destruct inst, inst` 31× in the
file. One `Ltac`, about 20 sites, about 30 lines. Each site is checked by
the build only, so do them in one edit and one build; revert the sites that
fail rather than adapting the tactic per site.

**D4. [Opus] `theories/Refinement/Monads.v`, the consume scheduler
(L1824–2290, written 2026-11-15).** CHECKED by reading:

- the side goal `{ unfold CHeapSpec.assert_formula, CHeapSpec.lift_purespec,
  CPureSpec.assert_formula, CPureSpec.assert_pathcondition. cbn. tauto. }`
  occurs 5×: one lemma (weakening of `assert_formula`);
- `iPoseProof (refine_four with "HΦ") as "HΦ"` occurs 19× in the file, each
  time after the same prologue (`iIntros (w1 θ1) "!> %cag1 %r Hag1 %h1 %sh1
  Hh1". destruct r …. cbn [RSat RAgOut snd].`): one bind lemma for the
  agenda relation `RAgOut`;
- in `refine_consume'` (L2138–2253) the `chunk` arm (L2164–2172) and the
  `chunk_angelic` arm (L2173–2181) are identical, and the `or` arm holds two
  symmetric copies (L2219–2230).

About 80–100 of 440 lines. pet runs out of memory on this file: develop in
position mode from `Propositions.v` or over abstract parameters
(`pred-modalities` has the recipe). This code is two days old and was
written under time pressure; it is the best candidate for a real second
look, not only a shortening.

**D5. [Sonnet] `PartialEvaluation.v` small twins:** `peval_plus_sound` /
`peval_minus_sound` (L1878–1898), `peval_and_sound` / `peval_or_sound`
(L1855–1876). About 20 lines. Low value; do only if the file is being
rebuilt anyway.

Sentinels after D1–D4 (the `phase-check` set for a solver change): the
solver's own file, `Refinement/Monads.vo`, then three VCs
(`Countdown`, `MuladdParamLoopN`, `RsaMemcpy`) compared against baseline
time. D1–D3 change proofs only, so VC terms cannot change; the comparison
is a guard against an accidental `Hint`/`Opaque` change.

### Phase E — after PLAN-cleanup Phase 3 (the drop is gone)

Read PLAN-cleanup Phase 3's porting rule first (2026-11-18): main's
`solve_related` may replace `rsolve` later. It reuses instances but not the
Iris proof mode, so in E1–E3 an instance beats a proof-mode `Hint Extern` or
a hand script for `rsolve`'s leftovers.

**E1. DONE 2026-11-19 in PLAN-cleanup Phase 3** (with step 4 there):
`rexec_triple_addr` goes through `rsolve` except the executor bind
(`rexec_cfg_addr` applied with its premises); `refine_compat_exec_triple_addr` is restored and the `rcfg_*` lemmas are
`unfold …; rsolve`. `rbind_at`, `guard_reduce`, `rprop_guard`,
`refine_four5`, `omega_indep_*`, `OmegaIndep` are gone (archived in
`.claude/archive/cleanup-dropk-2026-11-19.md`). `refine_guard` is KEPT: the
guard bind of `rexec_triple_addr` still uses it. Original text:

**E1. [Opus] `VerifierRel.v` `rexec_triple_addr` (L2714–2811) back to
`rsolve`.** With the drop removed, these should have no users:
`rbind_at`, `guard_reduce`, `rprop_guard`, `refine_guard`, `refine_four5`,
`omega_indep_block`, and the `OmegaIndep` premise. The TODO at L2764 and the
comment at L2839 both say the `RefineCompat` instance
(`refine_compat_exec_triple_addr`) was removed only because it could not
carry that premise. Restore the instance; `rcfg_verification_condition`
then goes back to `unfold …; rsolve`. PLAN-cleanup Phase 3 already plans
"`rsolve` on `rexFS`"; this is the same job one lemma up, do them together.
About 70–100 lines. UNVERIFIED (nothing compiled). Load `cfgver-rsolve`
first. Stop if `rsolve` runs for more than 2 minutes or 6 GB.

**E2. DONE (vanished) 2026-11-19:** `rexFS` is now case analysis then
`rsolve` per arm, with the leftovers closed by one small `Ltac rexF_close`;
there is no shared tail left to factor. Original text:

**E2. [Opus] `rexFS` shared tails.** The block arm (L1963–1976), the
self-call arm (L2017–2030) and the instruction arm (L1883–1907) end in the
same about 14 lines. If E1's `rsolve` attempt on `rexFS` succeeds they
disappear; if it does not, factor the tail into one lemma. The comments at
L1812–1827 describe an `Acc`-associativity trap: read them first. About 30
lines.

**E3. [Opus, optional] `rexec_block_at` (L774).** Mostly `rsolve`; four value
goals are closed by hand at L795–800 (`refine_inst_persist`,
`refine_inst_subst`, `refine_namedenv_cat`). A `RefineCompat` instance, or a
`Hint Extern` whose pattern is the `RefineCompat` class (NOT an
`envs_entails` goal: that would not port to `solve_related`), might make the
proof one line. Main already has the first two as instances/hints:
`refine_compat_inst_persist`, `refine_compat_inst_subst` (UnifLogic.v
L1958, L1971). GUESS.

**E4. [Opus, optional] The `*_rel_of_faith_forget` family:**
`itable_rel_of_faith_forget` / `etable_rel_of_faith_forget` (L2309–2348),
`wtable_rel_of_faith_forget` / `words_rel_of_faith_forget` (L2646, L2669).
Possibly one lemma "forgetting of a predicate closed under substitution".
GUESS; about 30 lines.

### Phase F — the Iris layer (`Adequacy.v`, `SpecIris.v`)

Both files are sectioned with `Context {Σ} {GS}`, so `-vos` RUNS their
proofs and pet cannot open them. Each step is one edit, one full build of
the file (`Adequacy.vo` about 85 s with its chain).

**F1. [Opus] `sound_exec_cfg_addr_myWP2` (`Adequacy.v` L1738–1919, 180
lines, one user at L2020).** Structure: fuel zero (L1763), three-way split
(L1769), stop arm (L1770–1784), self-call arm (L1785–1813), execute arm
(L1814–1915) with a block branch (L1824–1864) and an instruction branch
(L1865–1915). State each arm as its own lemma taking the induction
hypothesis as a premise. The self-call tail (L1808–1813) and the block tail
(L1855–1864) are the same text and become one lemma. Saves about 15 lines;
the gain is that the main soundness proof becomes readable arm by arm.

**F2. [Opus] The sync `intro_ptstomem_word` lemmas.**
`intro_ptstomem_word` (L788–814) and `intro_ptstomem_word2` (L859–881)
repeat their `_nonsync` twins (L816, L883); the only in-build user of the
sync forms is `intro_ptsto_instr` (L923; other users are in BlockVer files,
which are out of the build, CHECKED). Derive the sync forms from the
nonsync ones with `ptstomem_sync_is_nonsync` (L783), or re-derive L923 and
delete them. About 40 lines.

**F3. [Sonnet, build-checked] A notation for the left/right points-to.**
`@pointsto … memGS2_memGS_left/right` is spelled out 26 times, all in
`Adequacy.v` (CHECKED). A `Local Notation` pair. About 30 lines; purely
textual but `iFrame`/`iApply` patterns must still match, so it is one edit
and one build, reverted whole if it fails.

**F4. [Opus] `SpecIris.v` `clem_arrv_*_sound` (L571–1410).** A prologue
tactic for the shared opening: `intros ι. destruct_syminstance ι.` (30×),
the three `destruct a as [a a']; destruct n …; destruct e …` (17×),
`cbn -[interp_arrv …]` (21×), `arrv_sync "Harr". pdup.` (14×; the `Local
Ltac` at L404–408 already does part of it). Propose `clem_open` and
`arrv_open`, with the introduced names passed explicitly. About 45 lines.

**F5. [Opus] The `Htrip` discharge.** Three copies (`Adequacy.v`
L2122–2134, which PLAN-cleanup deletes; L2182–2191; L2390–2402), differing
in `self` and in which `rcfg_*` lemma they call. After B2 there is one
`rcfg` lemma, so one `Htrip` lemma. About 10 lines. Also the 25-line rewrite
chain at L1994–2017 (`wp_demonic_ctx`, `env.drop_cat`, `env_take_cat`,
`words_of_env_of_words`, `cws_of_bv_spec`, `wtable_rel_cws_of`) could be one
pure lemma; `PLAN-triple-shape.md` Phase 4 deletes `words_ctx` and
`words_of_env`, which removes most of that chain. If PLAN-triple-shape is
going to run, skip this half.

**F6. [Opus] `gen_implpre_data` (`EndToEnd.v` L2449–2608, 160 lines).** A
7-way case split on `data_spec`. The three single-cell cases (L2472–2514)
share a range side goal and the IH application; the two array cases repeat a
preamble (L2517–2528, L2561–2576). Two helper lemmas, about 25–30 lines
(READER).

**F7. [Opus, ask first] `cfg_instrs_verified_with_mem` (`EndToEnd.v` L106)
and `GenCompose.contract_setup` (L151–189)** both unseal the contract and
build the same three facts (`ValidCFGVerifierContract_elim`,
`itable_faith_of_list`, `blocksSound_of_annotsValid`). The shared part could
move to `Validity.v`. That touches the layering (`EndToEnd` and `GenCompose`
are parallel siblings by design): §6 Q3.

**F8. [Sonnet] After PLAN-cleanup: single-user lemmas in `GenCompose.v`.**
`contract_run_w` and `blkValid_of_loop_contract` have 2 mentions each in the
repo (CHECKED); `blkValid_of_seg_at_blk`, `blkValid_of_loop_blk`,
`solve_step_pre/_post` are said to have one user each (READER). Run
`reach.py` after PLAN-cleanup Phase 2 and inline what has one user, unless
a skill presents the lemma as an entry point (`cfgver-loop-vc` names
`blkValid_of_loop_blk` and `blkValid_of_loop_contract`: keep those two or
update the skill).

## 4. Summary table

| Step | Where | Lines (est.) | Model | Risk |
|---|---|---|---|---|
| A1–A5 | Solver, peval comments and dead code | 600–650 | Sonnet + Haiku | none |
| A6 | `psafe_safe` | 125 | Haiku, after Q1 | none |
| A7–A8 | Verifier, Adequacy comments | 350–500 | Sonnet + Haiku; 2 rewrites Opus | none |
| B1–B6 | small merges | 130 | Sonnet (B5 Opus) | low |
| C1 | closers to `VCClose.v` | 0 | Sonnet | low |
| C2 | `withBlksV` + `eq_refl` | 150 | Opus pilot, Sonnet | low–medium |
| C3 | duplicate definitions | 40 | Sonnet + Haiku | low |
| C4–C5 | end-theorem helpers, `gen_prog_ni` | 150 | Opus | medium (7 GB files) |
| C6 | parametrised closer | 25 | Opus | high |
| D1–D3 | Solver proofs | 195 | Opus (D3 Sonnet) | low |
| D4 | consume scheduler | 80–100 | Opus | medium |
| E1–E2 | `rexec_triple_addr`, `rexFS` | 100–130 | Opus | medium, unverified |
| F1–F6 | Iris layer | 165 | Opus (F3 Sonnet) | low–medium |

If only part is done: A (all of it), then C1, C2, C3, D1, E1. That is about
two thirds of the lines and the two items that change how the code reads
(closers in the right place; the refinement proof back on `rsolve`).

## 5. Considered and rejected

- **One executor instead of two** (`sexec_cfg_addr`, `Verifier.v`
  L1836–2105; `cexec_cfg_addr`, `VerifierRel.v` L282–459). They differ in
  more than the monad: world threading and persistence of 6–7 carried
  arguments; the instruction lookup (syntactic `Term_eqb` after `peval`
  against a `gmap` lookup); a deterministic `if is_exit … else if is_head`
  against a three-arm angelic choice; auto-ghosts (computed from the heap
  against `∃ gs`); the self-call's fixed parameters; the block check. The
  whole concrete section is 211 code lines; a shared interface would cost
  about as much, and the VC's term shape under `vm_compute` is
  cost-critical. Upstream does the same thing twice too:
  `theories/MicroSail/SymbolicExecutor.v` L437 `exec_aux` and its shallow
  counterpart.
- **Table-driven `clem_arrv_*` lemmas.** Each lemma is declared in four
  places (constructor `Verifier.v` L118–190, `clem_lemma` arm L245–390,
  `_sound` in `SpecIris.v`, `clemSem` dispatch L1412–1427). The light/heavy
  split forces the first two apart from the last two; a table would not
  remove any of the four.
- **Bundling the persisted arguments in `sexec_cfg_addr`** (the stanza
  repeated at `Verifier.v` L1909–1913, L2022–2026, L2063–2067, L2094–2101).
  Changes the VC term.
- **Merging `simplify_eq` and `simplify_propeq`** (`Solver.v` L1175, L1187).
  The fixpoints already share their helpers; they diverge in seven arms. A
  merged fixpoint saves about 15 lines and needs a case table.
  `simplify_eq_spec` (355 lines) is NOT a twin of `simplify_propeq_spec`
  (about 110 real lines after A1).
- **Merging `peval_bvdrop_*` with `peval_bvtake_*`.** Duals, not twins.
- **Splitting the `lin_*`/`rng_*` solvers out of `Solver.v`.** Possible, but
  it changes `Module Type GenericSolverOn`; no line is saved.
- **Sharing RSA register lists and the `ms_limbs` pre/post shape**, a
  `mkSeg` notation for the three-line SegSpec triple, a shared tactic for
  negative controls. VC-term risk on the most expensive VCs, or no saving.
- **`gen_prog_contract` as a `SegSpec`.** It is already defined through
  `gen_seg_contract` (`GenSegment.v` L2471–2483, CHECKED). Going further
  changes the VC terms of six programs and the proof of
  `gen_prog_noninterferent`. Conceptually the cleanest unification on the
  list; not a cleanup. §6 Q4.

## 6. Questions for Emiel

- **Q1.** `psafe_safe`'s commented-out proof (A6) predates the LLM work.
  Archive it, or leave upstream-era text alone?
- **Q2.** The generic bitvector lemmas in `MuladdParamClose.v` (C1): into
  `theories/Bitvector.v`, or keep them in CFGVer?
- **Q3.** F7 moves shared setup into `Validity.v`. Acceptable for the
  layering, or leave the duplication?
- **Q4.** `gen_prog_contract` as a `SegSpec` (one way to state a contract
  instead of two): a separate plan after PLAN-triple-shape, or drop it?

None of these blocks Phases A–D.

**Answers (Emiel, 2026-11-20):**
- **Q1:** archive the commented-out block, and delete the stale TODO
  "Two false goals admitted" (step A6).
- **Q2:** move the general lemmas into `theories/Bitvector.v` (step C1).
  Emiel notes that Steven's work may soon make this move obsolete, so keep
  it a plain move and do not reorganise Bitvector.v around it.
- **Q3:** the F7 move into `Validity.v` is accepted. F7 no longer needs to
  ask first.
- **Q4:** yes, `gen_prog_contract` as a `SegSpec` becomes its own plan,
  after PLAN-triple-shape. It is OUT of this plan's scope.

## 7. What is NOT verified

- Nothing was compiled. No "saves N lines" figure was measured.
- "No other user" claims are token greps over `*.v`, excluding `ZZ*`
  probes. They do not see typeclass resolution (B3), `Hint` databases (D1),
  or notations.
- E1/E2 (back to `rsolve`) rest on two source comments, not on an attempt.
- C2: that `eq_refl` type-checks for annotation lists with ghosts.
- C5: the six premise discharges were read by a reader, not by me.
- Reader-only (I did not re-read): A4, A5, the comment classifications in
  A7 and A8, C4's "alpha-variant" claim, D2's "six copies", F4's counts
  except `destruct_syminstance` (30, CHECKED), F6.
- Not surveyed at all: `Tables.v`, `TablesRel.v`, `SpecLists.v`,
  `GenContract.v`, `Layout.v`/`Noninterference.v` bodies, `Contracts.v`
  L1–660 proofs; `Adequacy.v` L1–750 and L1000–1693; `SpecIris.v` L1–480;
  `VerifierRel.v` L1–102, L2363–2466, L2515–2700, L2884–3032; `Verifier.v`
  L1–700 and L1130–1430; `Solver.v` L2500–3125, L3200–3825, L4080–4470,
  L5019–5372; `PartialEvaluation.v` L540–1000 and L3067–3310; the rest of
  `theories/` beyond the files named here.
- A caveat on the survey's own metric: a first proof-length script counted
  comments and definitions before a `Qed` as proof. `mono_cchunk_gc`,
  `strip_length`, `gc_binds_heap`, `pure_keep`, `asn_canon_interp_ext`,
  `peval_binop_sound` looked like 100–450-line proofs and are 1–3 lines.
  Do not reuse those figures.
