# PLAN-cleanup: remove the code that accumulated since June 2026

Status: DRAFT v2, 2026-11-16. NOT started. Nothing was compiled to write it
(another agent was using the tree). Line figures come from
`tools/reach.py` (§0) unless marked (est.).

> **HANDOFF (2026-11-19). STARTED; Phases 0-5 done; Phase 6 steps 1, 2, 4 DONE (see "PHASE 6" bullets below); Phase 6 step 6 (closure restore) is IN PROGRESS and STOPPED by the watchdog (see the CLOSURE bullet); NEXT: Emiel's call on BearSSLModpowFull.v, then `make -j1 -f Makefile.coq TIMED=1 case_study/RiscvPmp/CFGVer/Results.vo case_study/RiscvPmp/CFGVer/GenCompose.vo` again (resumes where it stopped), then STOP; step 7 (merge gate + merge into KatamaranRel) waits for Emiel. Steps 3 and 5 are SKIPPED: PLAN-cleanup-2.md replaces them.**
> - PHASE 6 (2026-11-19, phase-worker). Step 1 `81c81133`: `Example/HeavyPrelude.v` (new, in `_CoqProject` after Prelude.v; Makefile.coq regenerated) replaces the 26-line Iris import block in 17 heavy files (the 2 Composed-style variants carried an extra `Set Implicit Arguments.`, kept in the file); the `Require`-only libs stay Require-only. Step 2 `151d9a94`: `Example/BlkHelpers.v` (new): `liftV`, `map_snd_combine_seq`, `withBlksV`/`noBlk`/`blkAt`, imported after HeavyPrelude by 10 files (the 4 users of withBlksV via RsaMontymulValid too); `withBlkV` in RsaSpikeNestValid left (a different shape). Both: `-vos` of every touched file green (proofs NOT yet run: step 6 checks them; the .vo's of the tree are stale until then, rocq-mcp full compile reports 'inconsistent assumptions' meanwhile). Step 4: A9 (ZZ citations in 13 example files reworded or pointed at `orphaned-probes-2026-11-18.md`; Rsa/ZZ* untracked probes of other work untouched) + 4 history comments (RsaSpikeNest, Cmovznz4, Jumps, CountdownComposed) archived in `.claude/archive/cleanup-example-comments-2026-11-19.md`; `-vos` of the 17 changed files green. Example comments were otherwise already light (grep for history markers found nothing else). Steps 3 and 5 NOT done (replaced by PLAN-cleanup-2.md).
> - CLOSURE RESTORE (step 6) STUCK at file 87 of the closure: `make -j1 -f Makefile.coq TIMED=1 …Results.vo …GenCompose.vo` under a per-file watchdog (kill if user CPU > max(1.5x, +10 s) of `theories/plans/relval-pair-baseline/rsa-final-per-file.tsv`, none: 900 s; and tree RSS > 12 GB; script `wd6.sh`, logs `closure.log`, `closure_wd.log` in the session scratchpad). All of theories/ and the CFGVer chain up to `Example/BearSSLModpowResult.vo` built green (2264 s wall, 2010 s user, peak RSS 7.55 GB, up to and including the killed file). KILLED: `Example/BearSSLModpowFull.v` at user 39.78 s vs baseline 26.05 s (limit 39.08 s = 1.5x); an unwatched run of the same file measured 39.81 s user, 5.63 GB, so it is ~1.53x. This is the 1.93x VC slowdown Emiel ACCEPTED (2026-11-19, 'accept the slowdown', named BearSSLModpowFull), which the pilot measured at 1.35x for the Example+Result pair; but the worker was not allowed to relax the per-file limit, so it stops. OPTIONS for Emiel: (a) allow 2x for this one file (and rerun make, which resumes); (b) accept 1.53x as within the decision and rerun with that file's limit raised; (c) group secret words (DArr / grouped gen_prog_contract) first. Recommendation: (a). The remaining closure after it (KeyScheduleLoop, Cmovznz4 family, Rsa, Muladd, Results) is unbuilt; its peak RSS/time must be added to this bullet when it completes.
> - EMIEL'S DECISION on the pilot (2026-11-19): "Just accept the slowdown for now." The 1.64x cmovznz4 VC (12 secret words as 12 existentials) is ACCEPTED, also for KeyScheduleLoop and BearSSLModpowFull. Step 3 does not stop on a VC over 1.5x for that cause; it still records old vs new VC time per program (table in "Pilot result"). Still STOP if a whole file's compile passes 1.5x its old CPU or peak RSS grows >~1 GB. Possible later optimisation: group secret words (DArr, or a grouped entry in gen_prog_contract).
> - Step 3 order: Jumps, SetX2, MvSwap, Precompute, BearSSLModpow, InvMixColumns, KeyScheduleLoop, BearSSLModpowFull, BearSSLCheckScalarLoop1 (STOP before the last if a twin of CheckScalarParamLoop1).
> - Step 3 progress: Jumps (ba23cb4e), SetX2, MvSwap (mv_nonzero_start_ex hand-written MkCFGVerifierContract, was gen_contract 256), Precompute done: each Example .vo ~7.1-8.1 s / 4.7 GB (load floor 7.0), Result .vo ~12.5 s / 7.16 GB, statements identical. BearSSLModpow done (VC 0.14+0.14 both). InvMixColumns done (both VCs ratio 1.00). KeyScheduleLoop done (VC 1.07x). BearSSLModpowFull done: VC 1.93x (accepted per Emiel); both files together 65.8 s vs 48.7 s old = 1.35x (under the 1.5x line), peak RSS 7.17 GB unchanged.
> - Emiel decided the design questions (§2). v2 was written by Fable so that
>   Opus / Sonnet / Haiku can execute it: each step names its model (§3).
> - The start condition is met: `issue/rsa-muladd` (PLAN-rsa through 5d; 5e
>   shelved, `RsaPrecomp.v` deliberately NOT in `_CoqProject`) was merged
>   into `KatamaranRel` as `028d2eaa`, local only, not pushed. Pre-merge
>   checks: hole scan clean; Iris sentinel `RsaSpikeSubResult.vok` green
>   (18.7 s, 7.5 GB).
> - Branch `issue/cleanup` from `028d2eaa`, in the MAIN tree
>   (`~/Documents/katamaran`), whose `.vo`s are current. Line numbers in
>   this plan are of `436ac946`: find sites by name.
> - No full closure build without asking Emiel (memory: merge gate
>   disabled, ask before a full build). Individual files and the sentinel
>   set are fine, -j1, with an RSS watchdog (compile-cutoff rule).
> - Do not touch the uncommitted ZZ probes of other work (Rsa/ZZPrecomp*,
>   ZZMontymul*, ZZArrvOfBytesAl) or `PLAN-triple-shape.md`.
> - Phase 0 DONE (baseline tables in §0a and §0b below; tree green on the
>   sentinels via the -vok route, reach.py output unchanged vs 87d3bcdf).
> - Phase 1 DONE: 8 orphaned probes (ZZLoop{I,K,M}Arr are in Example/Muladd,
>   not Rsa) archived verbatim in `.claude/archive/orphaned-probes-2026-11-18.md`
>   and deleted; none were in `_CoqProject` (no -vos needed, no build run);
>   archive pointers added to 5 diagnostics/plan docs. Left as is:
>   `Muladd/MuladdParamInstrs.v` header comment still names ZZMuladdFullN2.v
>   (comment only; fix when that file is next edited, e.g. Phase 3/4).
>   Other plans (PLAN-muladd-full, -composed) name the probes as history.
> - Phase 2 DONE: dead declarations in the 15 framework files removed by
>   reach.py to a fixed point (239 names minus the Keep list), plus a manual
>   cut of GenSegment scaffolding and orphan comments in GenSegment/GenCompose;
>   all archived verbatim in `.claude/archive/cleanup-framework-dead-2026-11-18.md`
>   (source ranges at `c3ec08b0`). LoopSpec and `gen_contract_rel` removed.
>   `#[local] Existing Instance asn.sub_assertion` in GenCompose went too (still
>   compiles). Kept with a `TESTS:` comment in Verifier.v: ghost_binds_nil, the
>   table self-tests. Phase check green: `.vo` of the whole framework chain +
>   GenProg/Validity/SpecLists (389 s user, 8.1 GB peak), five sentinels `-vok`
>   green. Closure restore is NOT per phase any more: ONE at the end of Phase 6.
>   After wc -l: Verifier 2466, VerifierRel 2924, EndToEnd 2508, GenCompose 580,
>   GenSegment 951, GenContract 838, Spec 969, SpecIris 1448, Adequacy 2130,
>   Contracts 840, Tables 350, TablesRel 377, GenProg 267, Validity 192,
>   SpecLists 160.
>   NOT done in Phase 2: history-comment pruning in Verifier.v, VerifierRel.v,
>   SpecIris.v, Adequacy.v (only orphans of deleted code removed); still-stale
>   skill DESCRIPTIONS (gated by skill-routing-maintenance): cfgver-gen-contract
>   and cfgver-endtoend mention `gen_contract_rel`; cfgver-memory names
>   `instrsAndDataMemory`; cfgver-soundness names the old adequacy lemma.
>   Fold both into Phase 3 or let Emiel route them.
> - Phase 3 DONE (2026-11-19). Steps 1-5 committed `9f35d3fa`: the drop (`drop_*`, `find_dead`,
>   `var_dead`, `cext_*`, `gc_binds_heap`) out of Verifier.v; `cdrop_dead`,
>   the Factors/WitnessBlind/dbundle/OmegaIndep cluster, `refine_gc_heap`,
>   `rbind_at`, `guard_reduce`, `rprop_guard`, `refine_four5` out of
>   VerifierRel.v; all archived verbatim (ranges at `545a9d47`) in
>   `.claude/archive/cleanup-dropk-2026-11-19.md`. `option_convoy` and
>   `refine_guard` KEPT (still used). `rexF0`/`rexFS` reproved by the
>   INSTANCE route on the first attempt (no hand fallback): new
>   `refine_compat_exec_before`, `refine_compat_block_at`,
>   `refine_compat_auto_close`, the IH and the block-check posed as local
>   `RefineCompat` instances, then `rsolve`; leftovers closed by one small
>   `Ltac rexF_close` (proof-mode: forgetting_trans/iModIntro/
>   refine_inst_persist) -- the hand-closed part the porting rule asks to keep
>   few. PLAN-cleanup-2 E1 done with step 4: `rexec_triple_addr` by `rsolve`
>   except the executor bind (`rexec_cfg_addr` applied with its premises),
>   `refine_compat_exec_triple_addr` restored, `rcfg_*` are `unfold; rsolve`;
>   E2 vanished. Step 5: Adequacy.v needed no change. Build of the chain
>   Verifier → … → VerifierRel → Contracts → Adequacy: green, 302 s user,
>   8.07 GB peak (VerifierRel alone ~135 s; E1's rsolve not RSS-attributed
>   separately, the file peaks at 7.9 GB, mostly load floor). No .v user of
>   any removed name outside the two files (grep). Skill BODIES fixed:
>   cfgver-executor, cfgver-refinement, core-monads, cfgver-scaling-diagnostics.
> - Phase 3 step 6 DONE `72c83bb4`: `-vos` of the Results closure + all five
>   sentinels `-vok` green, times/RSS within noise of §0a (table under Phase 3).
> - Phase 3 decision 1 DONE (separate commit "history comments"): history
>   blocks of Verifier.v, VerifierRel.v, SpecIris.v (~70 lines of
>   commented-out code), Adequacy.v moved verbatim to
>   `.claude/archive/cleanup-history-comments-2026-11-19.md` (ranges at
>   `9f35d3fa`). Explanatory comments kept. Checked COMMENT-ONLY: the
>   comment-stripped code of all four files is identical to `9f35d3fa` (no
>   rebuild run). Consequence: those four sources are now newer than their
>   `.vo`s, so the next `make` rebuilds Verifier → … → Adequacy (~300 s user,
>   8.1 GB) and the `-vos` of everything downstream.
> - ZZ probe of this phase, untracked and gitignored, kept for Emiel to
>   delete: `Example/ZZRexecRsolveProbe.v` (+ .vo/.vos/.vok/.glob); it was
>   where rexF0/rexFS/rexec_triple_addr were developed (pet OOMs on
>   VerifierRel.v); everything in it is now in VerifierRel.v.
> - Not done in Phase 3: `Muladd/MuladdParamInstrs.v`'s header still names
>   ZZMuladdFullN2.v (file not edited this phase).
> - Open for Emiel (skill DESCRIPTIONS, gated; bodies are current since
>   Phase 4 step 5). Each description below names code that no longer exists:
>   - cfgver-gen-contract: the whole description (gen_contract,
>     gen_contract_param / gen_contract_rel, mem_full_spec, param_val /
>     PVBaseOff, gen_contract_noninterferent(_param/_rel), the "discharge
>     valid_contract FIRST" gotcha). The body is now the `gen_prog_contract`
>     guide (reg_spec_q, data specs, `solve_param_vc`, the end-theorem recipe).
>   - cfgver-gen-contract-internals: gen_mem_asn / gen_mem_pre, "For USING
>     gen_contract".
>   - cfgver-endtoend: "ImplPre … with its gen_contract patterns",
>     gen_contract_param / gen_contract_rel*, gen_contract_noninterferent_param
>     / _rel* bridge, "_with_mem / _with_memory variants".
>   - cfgver-endtoend-internals: cfg_instrs_endToEnd_with_memory, the
>     "_with_mem call pattern".
>   - cfgver-memory: cfg_instrs_endToEnd_with_memory, `mem_spec`,
>     `instrsAndDataMemory` (only `_at` exists), gen_mem_pre / mem_full_spec.
>   - cfgver-new-example: "contract via gen_contract".
>   - cfgver-contracts (L14): "the gen_contract generator's spec lists".
>   - cfgver-soundness (L8): gen_contract_noninterferent_param, and the old
>     adequacy lemma (`adequacy_gen_RiscVNStepsExitCond`, only `_strong`
>     exists).
>   - cfgver hub: the module-map ROW for cfgver-gen-contract is fixed (body);
>     its description's routing text is still fine.
>   Historical mentions left on purpose (measurement/diagnostic records):
>   cfgver/references/layering.md L15 table, cfgver-scaling-diagnostics L43,
>   reading-quiz/references/dpdgraph-reading-list.md L50.
> - Phase 4 step 0 DONE (2026-11-19): `BearSSLCheckScalar{,Result}.v` and
>   `BearSSLMuladd{,Result}.v` archived verbatim (as of `e8f2cd43`) in
>   `.claude/archive/cleanup-twinned-examples-2026-11-19.md` and deleted
>   (with their .vo/.vos/.vok/.glob); 4 `_CoqProject` lines, 2 `Results.v`
>   exports, 2 `gate.sh` AXIOM_CLEAN_THMS entries (`muladd_q_…_param`,
>   `check_scalar_noninterferent_param`; the fixed-address ones were not
>   listed) removed; `Makefile.coq` regenerated. Comment fixes: EQ/NOT
>   bodies copied into `BearSSLModpow.v`, `BearSSLModpowFull.v` L28/L51,
>   `BearSSLModpowResult.v` + `BearSSLCheckScalarLoop1Result.v` now point
>   to `Results.v` for the Result-split rationale, `peval-mask-algebra.md`
>   notes where `check_scalar_instrs` lived. All four edited example files
>   checked COMMENT-ONLY (comment-stripped code identical to `e8f2cd43`); no
>   build run for step 0. Consequence: those four files are newer than
>   their `.vo`s, so the closure restore rebuilds them (incl. the
>   `BearSSLModpowFull` VC). Finding for step 3: `BearSSLCheckScalarLoop1`'s
>   loop (`lbu; addi 1; or; bne`) is the SAME source loop as
>   `CheckScalar/CheckScalarParamLoop1.l1_instrs` with a different register
>   allocation (A0/A1/A2/A3 vs A5/A4/A2/A6), not a literal fragment: Emiel
>   decides at step 3 whether that counts as a twin.
> - Phase 4 steps 1-2 DONE: pilot committed `71adfff4` (Countdown both
>   forms + Cmovznz4 on `gen_prog_contract` / `gen_prog_noninterferent`;
>   the 4 files build green, -j1, peak 7.17 GB). Result statements
>   byte-identical (statement-only diff empty), `*_instrs` unchanged. Cost
>   table, the 1.64x finding with options (a)/(b)/(c) and the RECIPE for
>   step 3: "Pilot result" under Phase 4 below. Not run: `Results.vos`
>   (Results.v is the only other requirer of the four files and only
>   re-exports; statements unchanged).
> - ZZ probes of the pilot, untracked and gitignored, kept for Emiel to
>   delete: `Example/ZZPilotGP.v`, `ZZPilotGPResult.v` (the pilot proofs
>   against copies of the contracts), `ZZPilotVCTime.v`, `ZZPilotVCTime2.v`
>   (old vs new cmovznz4 VC timed in one process; reusable for step 3's
>   measurements), with their .vo/.vos/.vok/.glob.
> - EMIEL'S DECISION (2026-11-19): BearSSLCheckScalarLoop1 IS a twin of
>   `CheckScalar/CheckScalarParamLoop1` (same source loop, other registers):
>   DELETED as in step 0. `BearSSLCheckScalarLoop1{,Result}.v` archived verbatim
>   (as of `c839f185`) in `.claude/archive/cleanup-twin-checkscalarloop1-2026-11-19.md`
>   and deleted (+ .vo/.vos/.vok/.glob/.aux); 2 `_CoqProject` lines, 1 `Results.v`
>   export, gate.sh entry `check_scalar_loop1_noninterferent_param` removed;
>   archive pointers in `diagnostics/byte-classed-block-payoff.md` and
>   `check-scalar-combined-cost-drivers.md`; `.claude/TODO.md` list fixed. The
>   comment in `gen_contract_rel_bytes` (GenContract.v) naming it goes with step 4.
>   It was the last `gen_contract_rel_bytes` user. No build run (pure deletion;
>   Results.v only re-exports; the `-vos` of the closure in step 4's phase check
>   covers it).
> - Phase 4 step 4 DONE (2026-11-19). reach.py over EndToEnd/GenContract/
>   TablesRel/SpecLists/Adequacy (after step 3): EndToEnd 59 dead (1516 of 2508
>   lines), GenContract 42 dead (723 of 838). Deleted: all of GenContract.v
>   (`git rm`; `_CoqProject` line gone) and EndToEnd.v's older family (memory
>   intro lemmas, `declare_init_mem_*`, `gen_implpre_mem*`,
>   `cfg_instrs_endToEnd_with_memory`, `gen_pre_rel_concretize`…, the
>   `gen_contract_noninterferent_u/_param/_param_simple/_rel_classed_simple/
>   _rel_bytes_simple` bridges): EndToEnd.v 2508 → 1009 lines. Archive (whole
>   GenContract.v at `a7c4701b` + the three EndToEnd ranges):
>   `.claude/archive/cleanup-older-generator-family-2026-11-19.md`. KEPT in
>   EndToEnd: `gen_implpre`, `cfg_instrs_endToEnd_gen`, `cfg_instrs_endToEnd`,
>   `ni_cells`, `ni_of_cells`, `perm_of_eq`, `solve_cells_eq`,
>   `words_at_repeat`, Section DataImplPre. The five still-live GenContract
>   names moved to the top of GenSegment.v §1: `gen_reg_asn`, `gen_pre`
>   (gen_implpre is stated over them), `param_val` (`PVConst`/`PVBaseOff`),
>   `reg_spec_rel`, `mem_spec_rel` (users: `Muladd/MuladdParamInstrs.v`'s
>   `zzmuladdfulln2_*_specs_rel`, a Phase 6 candidate). GenContract's
>   `Set Implicit Arguments` did NOT leak (tested: `Test Implicit Arguments`
>   is off after `Require Import GenContract`), so the `Local Unset Implicit
>   Arguments` lines in GenSegment.v and GenCompose.v went too. 22 requirers
>   fixed: line dropped where GenSegment was already required, else
>   GenContract → GenSegment (Validity, Results, Example/Prelude [Export,
>   LIGHT], Swap/Countdown/TwoLoopsComposedResult). CFGVer/CLAUDE.md
>   (order, layering list, table rows), root CLAUDE.md layering line, and
>   comment refs in GenCompose/SetX2/Precompute/MvSwap/JumpsResult fixed;
>   skill BODIES fixed outside step 5's six: cfgver-contracts,
>   cfgver-executor, cfgver-solve-vc, cfgver-soundness, cfgver hub row,
>   cfgver/references/layering.md, rocq-compile-oom.
>   Framework chain GenSegment → Prelude → Validity → EndToEnd → GenCompose →
>   GenProg green (rocq-mcp full, keep_vo; EndToEnd's slowest sentence 4.8 s).
>   reach.py rerun over the 14 framework files: no dead old-family code left.
>   Remaining dead (NOT old family, left in place, candidates for Phase 5/6):
>   TablesRel `persist_itableW_refl`/`persist_etable_refl` (orphaned by
>   Phase 3; editing TablesRel forces the ~300 s chain), Contracts
>   `is_head_table_of_list`/`DebugCFGVerifierContract`, Spec asm synonyms
>   ADD/SUB/JALR/RET/MULH/MULHSU + `linted_cenv(ex)` +
>   `ValidContractWithFuelDebug`/`valid_contract_with_fuel_debug`, Tables
>   LW/SW/LBU, Verifier's kept TESTS block, VerifierRel `option_convoy`
>   (token false-positive: used inside the file, check before deleting).
>   DEFERRED TO PHASE 5 (it rebuilds the chain anyway): comment-only mentions
>   of GenContract.v in Spec.v L42, Contracts.v L37/L797, Verifier.v
>   L840/869/1061/1809-1813, VerifierRel.v L41, SpecIris.v L38. Historical
>   mentions (`it was gen_contract_rel_classed`…) in BearSSLModpowFull,
>   Cmovznz4, KeyScheduleLoop, MvSwap, JumpsResult stay. Hooks NOT edited
>   (Emiel's): `skill-path-guard.sh` L164 (dead `GenContract.v` case), L165,
>   L183 messages; `.claude/hooks/README.md` L83.
> - Phase 4 step 5 DONE (2026-11-19): bodies of cfgver-gen-contract,
>   cfgver-gen-contract-internals, cfgver-endtoend, cfgver-endtoend-internals,
>   cfgver-memory, cfgver-new-example rewritten for the single family
>   (gen_prog_contract → gen_prog_noninterferent → ni_of_cells; the end-theorem
>   recipe is the step-3 RECIPE). Frontmatter untouched (git diff shows no
>   `description:`/`name:` line). All six files as of `b6e4f5ee` archived
>   verbatim in `.claude/archive/cleanup-skills-generator-family-2026-11-19.md`.
>   Remaining removed-name hits in the bodies are explicit "removed in
>   PLAN-cleanup Phase 4" history notes.
> - Phase 4 step 6 DONE (2026-11-19): `-vos` closure (Results + six
>   Rsa*Valid, 1124.6 s, 7.46 GB) and `-vok` of 26 files (changed files,
>   users of removed names, all five sentinels) green; sentinels within noise
>   of §0a except Cmovznz4 1.16x (the accepted step-3 VC slowdown). Table
>   under "Step 6 result" at the end of the Phase 4 section.
> - NEXT: Phase 5 (`theories/`), from its step list below. Its step that
>   rebuilds the chain also takes the DEFERRED comment-only GenContract.v
>   mentions listed above (Spec, Contracts, Verifier, VerifierRel, SpecIris).
>   "Open for Emiel" (descriptions, hooks) stays open; not a worker's job.
> - PHASE 5 (2026-11-19, phase-worker). Compile rule from Emiel replaces "restored ONCE (ask Emiel first)":
>   per-file builds while editing (make -j1 / rocq-mcp keep_vo), then ONE pre-approved phase check
>   (-vos of everything downstream; -vok of changed theories files, users of removed names, the 5
>   sentinels). Full closure restore stays at Phase 6's last step. Watchdog script: session scratchpad
>   `wmake.sh LOG targets…` (make -j1 -f Makefile.coq under /usr/bin/time, kills the tree past 12 GB).
>   - Step 1 DONE: unquantify port reverted. `theories/Symbolic/GenOccursCheck.v` (`git rm`, NOT
>     Syntax/ as the plan said) + `_CoqProject` line; Makefile.coq regenerated. Base.v, Messages.v
>     (the `GOC` functor param), Formulas.v, OccursCheck.v = `git show c5437a16` reversed (clean);
>     TypeDecl.v `inhabit`, Chunks.v port block, Propositions.v `Section Unquantify` cut by hand
>     (context drift only). In-section later additions went with the port: `uq_angelicv_pub`/
>     `uq_demonicv_pub` (0b20ebd3), `uq_dropk` (3cdaf029). ONE later dependent: dropk's
>     `occurs_check_laws_const` (OccursCheck.v, 3cdaf029) needed the port's `OccursCheck_Const`;
>     both are Phase 5 targets, so it went in step 1 (no live user; build green without it).
>     `occurs_check_laws_chunk` (Chunks.v, dropk-era) is KEPT (plan lists Chunks.v:210 as a
>     comment site; generic instance). Archive: `.claude/archive/cleanup-unquantify-port-2026-11-19.md`.
>     Built: `make theories/Symbolic/Propositions.vo theories/Base.vo` green (157 s user, 3.2 GB).
>     Everything downstream of TypeDecl.v is now stale (expected; phase check at the end).
>   - Step 2 DONE: `SymProp.dropk` + plumbing, PExt (Symbolic/Monads.v), CExt (same), SExt
>     (+ cext_*/sext_sexec, SymbolicExecutor.v), `wdrop`/`acc_forget`/`acc_drop` (Worlds.v), every
>     dropk arm/bullet (Propositions/Shallow Monads/Refinement Monads/replay). Nothing outside them
>     used any removed name (grep). psafe_safe: 14 -> 13 `_` in its SymProp_ind refine; goal
>     selectors `12, 13:` unchanged (dropk's goal 11 had been closed in its own block). Chunks.v
>     `occurs_check_laws_chunk` comment rewritten. Archive:
>     `.claude/archive/cleanup-dropk-plumbing-2026-11-19.md` (39 ranges, anchored). Skills:
>     pred-modalities §7 note; PLAN-dropk.md marked SUPERSEDED. ZZ probes ZZArrvSplit/ZZArrvTagged/
>     CheckScalar/ZZArrvInteract: dropk arm deleted (they are TRACKED; committed in step 2's fe1f6c0a). Built:
>     `make SymbolicExecutor.vo Refinement/Monads.vo` green (636 s user, 4.5 GB; Solver.v incl.).
>     `grep -rnw "dropk|acc_drop|wdrop" theories case_study` empty.
>   - Step 3 DONE: PartialEvaluation.v: the 26 `selftest_*` (with their header comments and
>     `zz*` local notations) moved, in order, into `Section SelfTests` at the end of
>     `Section WithLCtx` under a "tests, nothing uses them" comment; the commented-out lines in
>     and after `peval_bvadd_sound` (302) deleted, archived in
>     `.claude/archive/cleanup-peval-comments-2026-11-19.md`. `make PartialEvaluation.vo` green
>     (42 s, 0.9 GB); downstream unbuilt.
>   - Step 4 DONE (partial, by the plan's "skip what does not close in two attempts"):
>     PartialEvaluation.v `peval_plus_sound`/`peval_minus_sound` share a local `int_binop_close`
>     Ltac (funelim + it). The Solver.v merges were SKIPPED: Solver.v definitions cannot be checked
>     interactively (theories/CLAUDE.md "Editing Symbolic/Solver.v"), so every attempt costs a ~6 min
>     make, for ~25 lines of dedup. `Solver.v:4047` comment ("de Bruijn level … S2 below,
>     SolverLin.v") looks accurate; what the plan calls stale there is unidentified -> left.
>   - Step 5 DONE: Bitvector.v `lxor_app`, `lxor_ones_r`, `mulx_raw_sound_gen_landswap` deleted
>     (unused, `command grep -rnw` over theories + case_study); "Three more orderings" comment ->
>     "Two". Archive `.claude/archive/cleanup-bitvector-unused-2026-11-19.md`. `mulx_raw_sound_gen2`
>     is also unused but NOT in the plan's list -> left, reported. `make PartialEvaluation.vo`
>     (Bitvector.v rebuilt first; checks steps 4+5) green, 61 s user, 0.9 GB; downstream unbuilt.
>   - Step 6 DONE: precheck `Admitted|Admit Obligations` over the 56 `_CoqProject`-listed
>     theories files = empty (Worlds.v:354, BinaryAdequacy.v:781 are inside comments).
>     `scripts/gate.sh` step (2) gained a SECOND, holes-only scan over those files (read from
>     `_CoqProject` at gate time); the CFGVer scan is unchanged. Holes-only because the CFGVer
>     regex's `Parameter|Axiom` part hits ~50 legitimate Module Type `Parameter`s in theories/
>     plus `Axiom undefined` (Shallow/Monads.v:1572, Module CStatistics, upstream; left to the
>     Print Assumptions pass) -- reported to Emiel. Tested standalone: PASS on 56 files;
>     negative control (list + Iris/LaterBinaryWp.v) FAILS at its L1083 `Admitted.`.
>     branch-workflow SKILL.md (body, not description) updated.
>   - PHASE CHECK GREEN (on 037523f2 + this HANDOFF). (a) ONE `make -j1` of `-vos`: Results,
>     GenCompose, the six Rsa*Valid, the 5 sentinels (155 files incl. 42 theories): 2478 s user,
>     7.59 GB peak, exit 0 (no from-scratch baseline existed; Phase 4's 1124.6 s covered the CFGVer
>     part only -- take 2478 s as the reference for a theories-wide -vos). (b) `.vok` each alone
>     under the 12 GB watchdog (never fired), all exit 0: Base 8.0 s, Messages 0.9, Formulas 5.0,
>     OccursCheck 1.5, Chunks 5.6, Propositions 17.6, Worlds 30.7, Symbolic/Monads 12.3,
>     Shallow/Monads 11.6, Refinement/Monads 147.0 (3.4 GB), SymbolicExecutor 17.5; Bitvector,
>     TypeDecl, PartialEvaluation full `.vo` from step 5's build. No removed name had a user outside
>     theories/ (grep), so no further users. Sentinels (user s Phase 4 -> now, peak GB):
>     CheckScalarParamLoop2 12.2 -> 12.1 (4.47), Cmovznz4 17.3 -> 16.8 (4.60), MuladdParamLoopI
>     38.8 -> 38.3 (5.09), RsaCcopy 50.3 -> 50.6 (5.18), RsaSpikeSubResult 18.6 -> 18.1 (6.97).
>     Comment-only CFGVer files (Spec/SpecIris/Verifier/VerifierRel/Contracts) compiled by (a).
>     NOT built: theories/Symbolic/Solver.v `.vok` (unchanged source), files outside the -vos
>     targets' closure (Phase 6's closure restore covers them), the tracked ZZ probes.
>   - GenContract.v comment fold-in (deferred from Phase 4) DONE, comments only: Spec.v, SpecIris.v,
>     VerifierRel.v, Verifier.v (light-layering mentions -> GenSegment.v; GenProg.v is HEAVY), Contracts.v
>     L37/L797, Verifier.v L839-841 (removed `gen_contract_*` names -> `gen_prog_contract`/
>     `gen_prog_noninterferent`), Verifier.v L1809-1813 (says the file was removed).
> - Step 3 ZZ probes (untracked, gitignored, for Emiel to delete): Example/ZZVCJumps.v,
>   ZZVCPre.v, ZZVCMod.v, ZZVCImc.v, ZZVCKs.v, ZZVCFull.v (+ .vo etc.). Helper scripts
>   (VC timing probe generator, RSS watchdog make) live in the session scratchpad only.
>   Statement check = comment-stripped Lemma/Definition heads of each *Result.v vs 17296116: identical for all 8.
>   Note for step 4: BearSSLModpowFull / KeyScheduleLoop were the last `_rel_classed` users with Cmovznz4/Countdown; MvSwap's `mv_nonzero_start_ex` was the last `gen_contract` (fixed-address) user outside GenContract itself (hand-written now).

## 0. The tool: `tools/reach.py`

```
python3 case_study/RiscvPmp/CFGVer/tools/reach.py [--roots a,b] FILE.v …
```

It analyses the given files JOINTLY and prints every declaration in them
whose name no other file of `_CoqProject` mentions (transitively). Read its
header: it is a token heuristic. Three rules follow from that.

1. Every name it prints still gets a `command grep -rw <name>` over all
   `.v` files, `.claude/`, both `CLAUDE.md`s and `plans/` before deletion.
2. A declaration's printed span runs to the next declaration, so it can
   include a comment block, a `Section`/`End` line or an `Ltac`. Read the
   span; delete only the declaration (and comments that are about it).
3. To ask "what dies once X is gone", pass X's users as extra FILEs
   (Phase 4 does this).

The joint run on the 15 framework files (re-run 2026-11-18 at `186c0455`, Phase 0;
identical to the 2026-11-16 run at `87d3bcdf`, i.e. the RSA merge touched none of
them). Invocation: `python3 case_study/RiscvPmp/CFGVer/tools/reach.py` on
`GenCompose GenSegment Adequacy VerifierRel Verifier EndToEnd Contracts Tables
GenContract Spec TablesRel SpecIris GenProg Validity SpecLists` (all `.v` under
`case_study/RiscvPmp/CFGVer/`):

| File | dead decls | dead lines / total |
|---|---|---|
| `GenCompose.v` | 71 | 1,908 / 2,478 |
| `GenSegment.v` | 119 | 1,537 / 2,484 |
| `Adequacy.v` | 19 | 401 / 2,478 |
| `VerifierRel.v` | 8 | 155 / 3,032 |
| `Verifier.v` | 16 | 141 / 2,494 |
| `EndToEnd.v` | 3 | 139 / 2,610 |
| `Contracts.v`, `Tables.v` | 4, 5 | 80, 80 |
| `GenContract.v`, `Spec.v`, `TablesRel.v`, `SpecIris.v` | 2, 13, 3, 1 | 58, 55, 34, 25 |
| `GenProg.v`, `Validity.v`, `SpecLists.v` | 0 | 0 |

### 0a. Baseline: sentinel timings (Phase 0, 2026-11-18, commit `186c0455`)

Route: `make -j1 -f Makefile.coq case_study/RiscvPmp/CFGVer/<file>.vok` after
deleting the stale `.vok` (deps' `.vo`/`.vos` current, so only the file itself
is checked, plus a `-vos` of `CheckScalarParamLoop1.v` that Loop2 needed).
Measured with `/usr/bin/time` (user+sys CPU, wall, peak RSS of the make tree),
one file at a time, RSS watchdog 12 GB (never triggered). All five green, no
errors (only the known notation-prefix warning). Later phases compare against
THIS table, same route. A real `.vo` of `RsaCcopy.v` (~21 min, 9.6 GB) was NOT
rebuilt; `-vok` is the phase-check route.

| Sentinel (family) | user s | sys s | wall s | peak RSS GB |
|---|---|---|---|---|
| `Example/CheckScalar/CheckScalarParamLoop2.v` (byte-array loops; incl. Loop1 `-vos`) | 19.5 | 7.3 | 26.9 | 4.76 |
| `Example/Cmovznz4.v` (flat, parametric base) | 15.0 | 3.7 | 18.7 | 4.82 |
| `Example/Muladd/MuladdParamLoopI.v` (muladd loops) | 38.1 | 4.1 | 42.2 | 5.39 |
| `Example/Rsa/RsaCcopy.v` (RSA/arrv, header phase) | 51.2 | 4.1 | 55.3 | 5.51 |
| `Example/Rsa/RsaSpikeSubResult.v` (Iris side, end to end) | 18.6 | 5.6 | 24.2 | 7.46 |

Kill threshold for a later phase: 1.5x the user-s column.

### 0b. "Before" line counts (`wc -l`, commit `186c0455`)

| File (CFGVer/) | lines |
|---|---|
| `Verifier.v` | 2,494 |
| `VerifierRel.v` | 3,032 |
| `EndToEnd.v` | 2,610 |
| `GenCompose.v` | 2,478 |
| `GenSegment.v` | 2,484 |
| `Adequacy.v` | 2,478 |
| `SpecIris.v` | 1,452 |
| `Spec.v` | 979 |
| `GenContract.v` | 860 |
| `Contracts.v` | 849 |
| `TablesRel.v` | 411 |
| `Tables.v` | 409 |
| `GenProg.v` | 267 |
| `Validity.v` | 192 |
| `SpecLists.v` | 160 |
| 15 files total | 21,155 |
| all `CFGVer/**/*.v` excl. `ZZ*` | 42,961 (of which in `_CoqProject`: 40,227) |
| all `theories/**/*.v` excl. `ZZ*` | 55,451 (of which in `_CoqProject`: 48,511) |

## 1. What the survey found

Baseline for "before": commit `89142500` (2026-06-16, the last commit before
the first LLM commit `a71bc67b`). Net growth since: about 36,100 lines under
`case_study/RiscvPmp/CFGVer`, about 8,000 in `theories/`.

Emiel's hypothesis (use `rsolve` properly, merge helper-lemma zoos) holds
only in part:

- `rsolve` is already used wherever it applies in `VerifierRel.v`. The one
  large hand proof (`rexFS`, about 185 lines) is blocked by a disabled
  feature, the dead-variable drop (Phase 3).
- The largest zoo is that feature's own lemmas, in CFGVer AND in
  `theories/`.
- The rest of the bulk is superseded generations that no built file
  reaches, and history comments. Genuine lemma-family merges are the
  smallest category.

| Item | Lines | Phase |
|---|---|---|
| Dead declarations in the framework files (table in §0) | ~4,600 | 2 |
| History comments (`Verifier.v` 48% comment lines, `VerifierRel.v` 31%, examples ~40%) | 1,500–2,500 (est.) | 2, 6 |
| The drop in CFGVer (`Verifier.v`, `VerifierRel.v`) | 1,000–1,250 (est.) | 3 |
| The older contract-generator family (`EndToEnd.v` 1,619, `GenContract.v` 745) | 2,364 | 4 |
| The drop's support in `theories/` (`PExt`/`CExt`/`SExt`, about 700; `dropk`, about 300 est.) | ~1,000 | 5 |
| Two older examples with a newer twin (decision 10) | ~500 (est.) | 4 |
| The throwaway unquantify port (`GenOccursCheck.v` 1,261 + about 250 elsewhere) | ~1,500 | 5 |
| Other `theories/` items | ~900 (est.) | 5 |
| Six orphaned `ZZ*` probes + `ZZMuladdFullN2/N4` | ~1,400 | 1 |
| Lemma-family merges and shared example preludes | 800–1,200 (est.) | 6 |

Total: roughly 15,000 lines.

## 2. Decisions (Emiel, 2026-11-16)

1. **Remove the dead-variable drop**, then retry `rexFS` and
   `rexec_triple_addr` with plain `rsolve`.
2. **Retire the older contract-generator family** by migrating its
   examples to the newer one (13 use it; 2 are deleted instead, decision 10).
3. **Remove the throwaway unquantify port** from `theories/`.
4. **Archive verbatim.** Every removed block goes to
   `.claude/archive/cleanup-<topic>-<date>.md`, with source file, line range
   and the last commit that contained it.
5. **Gate:** add `theories/` to the merge gate's proof-hole scan.
6. **`selftest_*` lemmas stay**, clearly marked as tests, in a separate
   section or file.
7. **`ZZMuladdFullN2/N4`: archive.**
8. **BlockVer is never coming back.** Code kept only for it goes.
9. **Drop `SymProp.dropk`** from `theories/` too (Phase 5 step 2).
10. **Delete the older examples that have a newer twin**, instead of
    migrating them: `BearSSLCheckScalar` (16 straight-line instructions; the
    whole function is `CheckScalar/CheckScalarParam` and `…Ptr`) and
    `BearSSLMuladd` (12 instructions, the `q` fragment; the whole function is
    `Muladd/MuladdParam`). This removes four end theorems from the trusted
    surface (Phase 4 step 0).

Not in this plan (high risk, little size): one definition for the symbolic
and concrete executors over an abstract monad; folding the `words` column
into `instrs` (`Adequacy.v:1339–1345` depends on it). The 3-line license
block in 47 example files stays.

## 3. Phases

### Who executes what

| Model | Use it for |
|---|---|
| **Haiku** | EDITING ONLY, from an exact list written by the driving session: deleting listed declarations, moving listed comment blocks to the archive, replacing an import block. It never builds and never decides what is dead. The driving session reviews the diff and builds (memory `project_haiku_editing`). |
| **Sonnet** | Driving a deletion phase end to end (run `reach.py`, grep each name, edit, phase check), the doc sweeps, the example migrations AFTER the pilot, the shared preludes. |
| **Opus** | Any step where a proof that stays must change or a statement is designed: Phase 3 steps 3–5, the Phase 4 pilot and bridge removal, Phase 5 steps 2 and 4, Phase 6 step 5. |

Each step below carries its model in brackets. A weaker model that meets
one of the STOP conditions reports to Emiel; it does not improvise.

### Rules for every phase

- One branch `issue/cleanup`; one commit per step, `WIP (LLM): …`.
- Deletion follows §0's three rules.
- Checks follow the `phase-check` skill: full proof check of the edited
  files, `-vos` for their users, the sentinel set.
- Per phase: the phase check only. ONE full closure restore at the end of
  the plan, before the merge (Emiel, 2026-11-18; pre-approved, -j1, RSS
  watchdog, stop on failure or >1.5x baseline).
- Docs travel with code (§4), in the same commit.
- A phase that would change the statement surface (`Noninterference.v`,
  `Layout.v`, `Example/*Result.v` statements, `*_instrs`) STOPS and asks.
  No phase is meant to.
- STOP and report after two failed attempts at the same proof.

### Phase 0 — baseline [Sonnet]

1. Confirm PLAN-rsa Phase 4 has landed and the tree is green. Record time
   and peak memory of the sentinel files: the comparison for every later
   phase.
2. Re-run `reach.py` as in §0 (the tree will have moved); replace §0's
   table. Record `wc -l` per file as the "before" table.

### Phase 1 — orphaned probes (no build) [Haiku edits, Sonnet drives]

Archive, then delete: `Example/Rsa/ZZLoopIArr.v`, `ZZLoopKArr.v`,
`ZZLoopMArr.v`, `ZZArrvAmbig.v`, `ZZArrvAmbigSwap.v`,
`theories/diagnostics/ZZEnvLookupProbe.v`, `Example/ZZMuladdFullN2.v`,
`Example/ZZMuladdFullN4.v`. Keep the probes the skills cite:
`ZZArrvCatalogue`, `ZZArrvWords`, `ZZArrvInteract`, `ZZArrvCost`,
`ZZArrvPubTake`, `ZZArrvTagged`, `ZZArrvSplit`. Do not touch the
uncommitted probes of other work (`ZZArrvOfBytesAl`, `ZZMontymulFn*`).

### Phase 2 — dead code and history comments in the framework files

Deletion only; no statement or proof that stays is edited.

1. [Sonnet] Take `reach.py`'s list (§0). Delete everything on it EXCEPT:

   | Keep | Why |
   |---|---|
   | `Contracts.v` `DebugCFGVerifierContract`; `Spec.v` `ValidContractWithFuelDebug`, `valid_contract_with_fuel_debug` | debugging tools the skills teach (`cfgver-solve-vc`) |
   | `Spec.v` `ADD`, `SUB`, `JALR`, `RET`, `MULH`, `MULHSU`; `Tables.v` `LW`, `SW` | the instruction-builder vocabulary, for future programs |
   | `Spec.v` `linted_cenv`, `linted_cenvex` | checks that run when the file compiles |
   | `Verifier.v` 1431–1500 (`instrA` … `blk_code_in_miss`), `ghost_binds_nil`; `Contracts.v` `is_head_table_of_list` | tests of the definitions: keep, under a comment `(* TESTS: no other file uses these *)` |

   Everything else on the list goes, including (decision 8) the BlockVer-only
   lemmas of `Adequacy.v`: `pcOutOfInstrs` … `mem_sync_app` (289–340), the
   `semWP2_lockstep` chain and `adequacy_gen_RiscVNStepsExitCond` (446–613),
   `instrsMemory`, `instrsAndDataMemory`, `pc*_WP2_loop`.
   `gen_contract_rel`, `gen_contract_noninterferent_rel` and
   `…_u_simple` go here too (their only users were the archived
   `ZZMuladdFullN2/N4`).
   In `GenCompose.v` 14 declarations stay (the closure of
   `blkValid_of_spec`, `contract_run`, `seg_exit_table_ok`); in
   `GenSegment.v` the dead ranges are 154–320, 731–1118, 1174–1366,
   1372–1985, 1993–2006, 2014–2028, 2036–2141, 2196–2235 (at `87d3bcdf`).
   `LoopSpec` (1119–1173) prints as live but only the dead ranges use it:
   grep it, and delete it if so.
2. [Sonnet decides, Haiku may edit] Comments, in the same files: move
   HISTORY (what was tried, phase logs, "used to live here", measurements of
   abandoned variants, duplicated headers) to the archive. Keep what explains
   the code as it is: invariants, why a proof is not `rsolve`, traps, DON'Ts.
   When unsure, keep. Known blocks: `Verifier.v` 1933–2008, 2031–2057;
   `VerifierRel.v` 246–256, 750–773, 2069–2093, 2137–2144, 2690–2713,
   2904–2943; `SpecIris.v` about 70 lines of commented-out code. (The
   comments about the drop go in Phase 3.)
3. [Sonnet] Phase check.

Exit check: no VC script changed; sentinels within noise of the baseline.
STOP if a deletion makes a kept file fail: the name was reached through an
instance or a tactic; restore it and note it here.

### Phase 3 — remove the dead-variable drop; `rsolve` on `rexFS`

The drop is `drop_dead drop_fuel …` in `sexec_cfg_addr`
(`Verifier.v:2086–2101`) with `Definition drop_fuel : nat := 0.`
(`Verifier.v:1737`). Checked by reading (2026-11-16): `drop_dead O` is
`SHeapSpec.pure tt`, and the bind continues at `acc_refl`. So removing it
changes no behaviour. Whether the `vm_compute`d VC is syntactically the
same is the exit check.

Porting rule (Emiel, 2026-11-18): `rsolve` may later be replaced by main's
`solve_related` (origin/main f54d83fb, `theories/Symbolic/UnifLogic.v`). It
uses the same idea: peel applications, close each pair of constants with a
`Related`/`RelatedFrom` instance. A `RefineCompat` instance becomes a
`RelatedFrom` mechanically. What does NOT port: `solve_related` does not
use the Iris proof mode (goals `Γ ⊢ P`, hypotheses are Rocq hypotheses
`H : Γ ⊢ Q`), so `Hint Extern`s on `envs_entails` and `iApply`/`iFrame`
scripts that close `rsolve`'s leftovers would be rewritten. So: close what
you can with an INSTANCE (`RefineCompat`, or a `Hint Extern` whose pattern
is the `RefineCompat` class, not the proof-mode goal), and keep hand-closed
leftovers few. The concrete mirror ops will need `Typeclasses Opaque` at
port time; nothing to do now.

1. [Opus] `Verifier.v`: remove `drop_candidate`, `find_dead`, `drop_dead`,
   `drop_fuel` and their comments (about L1484–1737), and the bind at the
   call site, so that `step_after_drop` receives `tr0`, `tb0`, … directly
   (its name can stay). Remove the `PExt`/`CExt`/`SExt` lemmas at
   L2111–2287. The `trans` argument STAYS: the self-call uses it
   (`subst (sc_fix sc) trans`).
2. [Opus] `VerifierRel.v`: remove `cdrop_dead` (L168), `mono_cdrop_dead`
   (L171), its use in `cexec_cfg_addr` (L450), and the drop cluster
   L816–1700 (`Factors`, `WitnessBlind`, `dbundle*`, `OmegaIndep`,
   `rdrop_*`, `factors_*`) EXCEPT `rexec_block_chk`'s helpers and
   `option_convoy`. Run `reach.py` on the two files afterwards: anything
   newly dead goes too.
3. [Opus] Reprove `rexFS` (L1716). First attempt: plain `rsolve`, with a
   `RefineCompat` instance for the block and self-call arms if needed.
   Load `cfgver-rsolve` first. Develop in a `ZZ` probe file in the style of
   `Example/ZZGhostRefineProbe.v`, not in `VerifierRel.v` (the interactive
   server cannot open it). FALLBACK after two bounded attempts: the current
   hand proof with the `Factors` steps deleted; that still removes the
   lemmas. The fallback is the proof-mode-heavy shape that ports worst to
   `solve_related` (porting rule above): use it only after the instance
   route has really failed, and say so in the HANDOFF. Then update the
   comment at L1834–1840.
4. [Opus] Retry `rexec_triple_addr` (L2714) with `HeapSpec.refine_bind`.
   Same fallback.
5. [Opus] `Adequacy.v:1743–1765` uses `cexec_cfg_addr`: adapt if its shape
   changed.
6. [Sonnet] Phase check; run EVERY sentinel VC unchanged.

Exit check: the same VC scripts close, time and memory within noise.
STOP if any VC script needs a change.

Emiel's decisions for this phase (2026-11-18, relayed by the coordinator):

1. FOLD IN Phase 2 step 2 (history comments of `Verifier.v`, `VerifierRel.v`,
   `SpecIris.v`'s ~70 lines of commented-out code, `Adequacy.v`) into this
   phase, verbatim to `.claude/archive/`, in a commit SEPARATE from the
   proof work. Keep comments that explain the current code; when unsure,
   keep. May be delegated to Haiku with an exact list (review its diff).
2. The phase check is ONLY the phase check: full check of the changed files
   and the users of changed/removed names, the sentinel set, `-vos` for the
   rest; NO closure restore. Step 6 runs every sentinel VC (unchanged) and
   records user time and peak RSS against §0a here.
3. Skill DESCRIPTIONS are not edited (gated, Emiel routes them); skill BODY
   text may be fixed. The stale descriptions are listed in the HANDOFF under
   "Open for Emiel". PLAN-cleanup-2 E1 is done together with step 4.

Step 6 result (2026-11-19, commit `9f35d3fa`, §0a route: `-vos` of the
`Results.vos` closure + the sentinels first, 75 files, 817 s user, 7.46 GB
peak, green; then each sentinel's `.vok` alone; watchdog 12 GB never fired).
No VC script changed (no example file was edited). All five green:

| Sentinel | user s (§0a) | user s now | peak GB (§0a) | peak GB now |
|---|---|---|---|---|
| `CheckScalarParamLoop2` | 19.5 | 12.2 | 4.76 | 4.76 |
| `Cmovznz4` | 15.0 | 15.0 | 4.82 | 4.82 |
| `MuladdParamLoopI` | 38.1 | 38.3 | 5.39 | 5.38 |
| `RsaCcopy` | 51.2 | 50.3 | 5.51 | 5.50 |
| `RsaSpikeSubResult` | 18.6 | 18.8 | 7.46 | 7.46 |

Within noise; CheckScalarParamLoop2 is lower only because §0a's figure
included a `-vos` of Loop1, done in the prep run this time. The files
outside `Results.vo`'s closure (phase-check "Files the gate never builds")
were NOT `-vos`'d; the end-of-plan closure restore covers them.

### Phase 4 — retire the older contract-generator family

OLDER: `gen_contract` / `gen_contract_u` / `gen_contract_param` /
`gen_contract_rel*` (`GenContract.v`), bridges `gen_contract_noninterferent_*`
(`EndToEnd.v`). NEWER: `gen_prog_contract` (`GenSegment.v:2471`), bridge
`gen_prog_noninterferent` (`GenProg.v:112`).

What each of the 13 programs uses (all use plain `cfg_vc`; no blocks, no
ghosts):

| Program | Older builders | Memory |
|---|---|---|
| `MvSwap`, `SetX2` | `gen_contract` (fixed address) + `_param` | none |
| `Jumps`, `Precompute`, `BearSSLModpow`, `BearSSLCheckScalar`, `BearSSLMuladd`, `Aes/InvMixColumns` (×2) | `_param` | none |
| `Countdown` | `_param` + `_rel_classed` | words, `PVBaseOff`/`PVConst` |
| `Cmovznz4`, `KeyScheduleLoop`, `BearSSLModpowFull` | `_rel_classed` | words |
| `BearSSLCheckScalarLoop1` | `_rel_bytes` | bytes |

Translation (read off the definitions; not compiled):

| Older | Newer |
|---|---|
| `gen_contract_param regs instrs fuel` | `gen_prog_contract "p" _ regs' facts 0 [] instrs fuel post` |
| register `Known (PVConst v)` | `Known (PQConst v)` |
| register `Known (PVBaseOff k)` | `Known (PQAt "p" _ k)` |
| register `Exist` / public / secret | the same `val_spec` constructor |
| memory word with spec `sp` (`_rel_classed`) | `DCell sp'`, `sp'` over terms: `PVConst v` ↦ `term_val`, `PVBaseOff k` ↦ `p + k` |
| memory bytes (`_rel_bytes`) | `DBytes pub count name` |
| data right after the code | `doff := 4 * length instrs` |
| bridge `gen_contract_noninterferent_param_simple` etc. | `gen_prog_noninterferent`, then `ni_of_cells` |

TEMPLATE to copy: `Example/CheckScalar/CheckScalarPtrResult.v` L65–206
(validity by `ValidCFGVerifierContract_intro`, the valuation, the
`ni_of_cells` step with `perm_of_eq`, then `apply (gen_prog_noninterferent
"p" _ regs facts doff data instrs fuel …)` and its eight bullets).
The other users of the bridge, for comparison: `RsaSpikeSubResult.v`,
`RsaSpikeSub2Result.v`, `RsaCcopyGateResult.v`, `MuladdParamResult.v`,
`CheckScalarParamResult.v`. None of them is register-only with `data := []`:
the pilot's `Countdown` `_param` form is the first.

Two differences to expect:
- `PQAt` makes the register value public (`GenSegment.v:2140`). The older
  `PVBaseOff` did too in every example here, but check per program.
- The fixed-address `gen_contract` VCs of `MvSwap`/`SetX2` have no newer
  form. Their fixed-address Result theorems become corollaries of the
  parametric ones (this is already the rule, `cfgver-new-example`).

Steps:

0. [Sonnet] Delete the two twinned examples (decision 10). Archive, then
   remove `Example/BearSSLCheckScalar.v`, `BearSSLCheckScalarResult.v`,
   `BearSSLMuladd.v`, `BearSSLMuladdResult.v`; their four `_CoqProject`
   lines; their two lines in `Results.v`; from `scripts/gate.sh`'s
   `AXIOM_CLEAN_THMS` the entries `check_scalar_noninterferent_param` and
   `muladd_q_noninterferent_param` (and the fixed-address
   `check_scalar_noninterferent` / `muladd_q_noninterferent` if listed).
   No other `.v` file requires them; `BearSSLModpow.v` L61 and
   `BearSSLModpowFull.v` L28, L51 refer to `BearSSLMuladd.v` in COMMENTS for
   the bodies of `EQ`/`NOT`: copy those quoted bodies into
   `BearSSLModpow.v` and fix the three comments. `BearSSLCheckScalarLoop1`
   is NOT covered by the decision: if its instructions turn out to be a
   fragment of `CheckScalar/CheckScalarParamLoop1`, ask Emiel before
   migrating it.
1. [Opus] Pilot: `Countdown` (both forms) and `Cmovznz4`. The
   STATEMENT of every theorem in the `*Result.v` file must not change, not
   by a character; only the contract, the VC and the proof do. Record the
   VC's time and memory before and after.
2. [Opus] Report the pilot to Emiel. Go on only if the statements are
   untouched and no VC costs more than 1.5× its baseline. Write what the
   pilot taught into this section as the recipe for step 3.
3. [Sonnet] Migrate the other nine by the recipe, one commit each,
   cheapest first: `Jumps`, `SetX2`, `MvSwap`, `Precompute`,
   `BearSSLModpow`, `InvMixColumns`, `KeyScheduleLoop`,
   `BearSSLModpowFull`, `BearSSLCheckScalarLoop1`.
   STOP on a statement change, a VC over 1.5×, or two failed attempts.
   DONE 2026-11-19: the first eight migrated (table below);
   `BearSSLCheckScalarLoop1` DELETED instead: Emiel decided it is a twin of
   `CheckScalar/CheckScalarParamLoop1` (same source loop, other registers),
   archived in `.claude/archive/cleanup-twin-checkscalarloop1-2026-11-19.md`.
4. [Sonnet lists, Opus deletes] Run
   `reach.py EndToEnd.v GenContract.v TablesRel.v SpecLists.v Adequacy.v`.
   The 2026-11-16 simulation says 62 declarations (1,619 lines) of
   `EndToEnd.v` go: L412–1300 (the memory intro lemmas and `gen_implpre_mem*`),
   `cfg_instrs_endToEnd_with_memory`, L1489–1753, and all
   `gen_contract_noninterferent_*` (L1853–2250). 44 declarations (745 of
   860 lines) of `GenContract.v` go. `cfg_instrs_endToEnd_gen`, `ni_cells`,
   `ni_of_cells`, `perm_of_eq`, `solve_cells_eq` STAY (the newer bridge
   uses them). If `GenContract.v` is left with only `param_val`-free
   leftovers, move them to `GenSegment.v` and delete the file
   (`_CoqProject`, `CFGVer/CLAUDE.md`).
5. [Sonnet] Rewrite the skills `cfgver-gen-contract`,
   `cfgver-gen-contract-internals`, `cfgver-endtoend(-internals)`,
   `cfgver-memory`, `cfgver-new-example` for the one family (through
   `skill-creator` / `skill-routing-maintenance` where a description
   changes).

This is the costliest phase: 11 VCs at 4–10 GB each, plus the Result files.

#### Pilot result (steps 1–2, 2026-11-19, commit `71adfff4`) — for Emiel's review

**Decision (Emiel, 2026-11-19): "Just accept the slowdown for now."** The 1.64x is accepted (also for KeyScheduleLoop, BearSSLModpowFull). Grouping secret words (DArr, or a grouped entry in `gen_prog_contract`) is a possible later optimisation.

Statements: the statement-only extract (`Lemma`/`Definition` heads,
comments stripped) of `CountdownResult.v` and `Cmovznz4Result.v` is
IDENTICAL to `9c45db7b` (empty `diff`); `countdown_mem_instrs` and
`cmovznz4_instrs` are unchanged too. Only the contracts (in
`Countdown.v`/`Cmovznz4.v`) and the Result PROOFS changed.

Cost (TIMED `make -j1`, user s / peak RSS; "VC" = one `Time`d
`solve_param_vc` + `Qed` in a single process, steady state; the first VC
in a process pays ~2 s of warm-up, so it was run twice in both orders):

| | before (`9c45db7b`) | after (`71adfff4`) | ratio |
|---|---|---|---|
| `Countdown.vo` (both VCs) | 7.59 s / 4.71 GB | 7.49 s / 4.71 GB | 0.99 |
| `Cmovznz4.vo` | 15.04 s / 4.82 GB | 17.36 s / 4.90 GB | 1.15 |
| cmovznz4 VC alone (tactic + Qed) | 1.83 + 1.83 = 3.65 s | 3.0 + 3.0 = 6.0 s | **1.64** |
| `CountdownResult.vo` | 12.54 s / 7.16 GB | 12.98 s / 7.16 GB | 1.04 |
| `Cmovznz4Result.vo` | 17.05 s / 7.16 GB | 16.99 s / 7.17 GB | 1.00 |
| countdown / countdown_mem VC | not separated (file is load floor + <0.5 s) | 0.08 s / 0.36 s | — |

(`Prelude.vo` alone, the load floor: 7.03 s / 4.69 GB.)

**The cmovznz4 VC is 1.64x its baseline, over step 2's 1.5x line**, so the
plan says do not go on without Emiel. Cause (measured shape, not
profiled): `gen_prog_contract` states the 12 secret words as 12 `DCell
Secret`, i.e. 12 existentials + 12 points-to chunks, where
`gen_contract_rel_classed` grouped all secret words into ONE existential.
The whole file is only +2.3 s (1.15x), peak RSS unchanged. Options for
Emiel: (a) accept (absolute +2.4 s per such VC; the remaining
`_rel_classed` users are `KeyScheduleLoop` and `BearSSLModpowFull`, whose
VCs are bigger, so the ratio there is the real question; measure them
first); (b) state x/y/r as three `DArr false ArrUp 4 "x"` (grouped `arrv`
chunks, like Muladd/Rsa): a different VC memory form (`cfgver-arrays`),
untested here, and possibly a different `solve_param_vc` story; (c) keep
`gen_contract_rel_classed` for the classed users only (Phase 4 then
removes less of GenContract/EndToEnd). Recommendation: (a) with a
measurement of `KeyScheduleLoop` (the cheaper of the two) before
`BearSSLModpowFull`, falling back to (c) per program if one goes over.

#### Step 3 table (2026-11-19, one row per program; VC = `Time`d `solve_param_vc`+`Qed` in one process, both orders, steady-state; files = TIMED `make -j1` user s / peak RSS)

| program | VC old (tac+Qed) | VC new (tac+Qed) | `<x>.vo` | `<x>Result.vo` |
|---|---|---|---|---|
| Jumps (2 VCs) | ~0.04+0.04 s each, noise | ~0.04+0.04 s | 7.13 s / 4.71 GB | 12.47 s / 7.16 GB |
| SetX2, MvSwap | below noise (not separately timed) | — | 7.2 s / 4.69 GB; 7.4 s / 4.71 GB | 12.5 s / 7.16 GB; 12.6 s / 7.16 GB |
| Precompute | 0.5-1.0 + 0.8-1.8 s | 0.28 + 0.28 s (faster) | 8.06 s / 4.71 GB | 12.38 s / 7.16 GB |
| BearSSLModpow | 0.14 + 0.14 s (GC outliers aside) | 0.14 + 0.14 s | 7.66 s / 4.71 GB | 12.55 s / 7.16 GB |
| InvMixColumns linux / alg7 | 4.62+4.62 / 12.5+12.5 s | 4.62+4.62 / 12.5+12.5 s (1.00) | 46.0 s / 5.52 GB (both VCs) | 13.0 s / 7.16 GB |
| KeyScheduleLoop | 0.93 + 0.93 s | 1.0 + 0.98 s (1.07) | 12.3 s / 4.75 GB | 13.0 s / 7.16 GB |
| BearSSLModpowFull | 9.6 + 9.4 s | 18.4 + 18.3 s (**1.93**, accepted) | .vo + Result.vo together: 65.8 s / 7.17 GB (old 48.7 s / 7.17 GB, 1.35x) | (included) |

RECIPE for step 3 (from the pilot; green on the first build):

1. Example file: add `RiscvPmp.CFGVer.GenSegment` to the import block. Keep
   the contract name `<x>_cfg_contract_param` and the VC
   `valid_<x>_cfg_contract_param` (the `cfgver-contracts` skill
   description names `cmovznz4_cfg_contract_param`); the VC stays
   `Proof. solve_param_vc. Qed.` unchanged.
   - registers: `Definition <x>_regs_q : list (reg_spec_q ["p"∷ty_xlenbits])`;
     `Known (PVConst v)` → `Known (PQConst v)`; `Known (PVBaseOff 0)` →
     `Known (PVVar "p")`; `Known (PVBaseOff k)` → `Known (PVOff "p" k)`;
     `Secret`/`Exist` unchanged.
   - data: `Definition <x>_data_q : list (data_spec ["p"∷ty_xlenbits])`,
     one `DCell` per word in address order: a pinned word
     `Known (term_val ty_xlenbits (bv.of_N v))`, a secret word `Secret`.
   - contract: `gen_prog_contract "p" _ <x>_regs_q (asn.formula
     formula_true) doff <x>_data_q <x>_instrs fuel (asn.formula
     formula_true)`, `doff = 4 * length instrs` (data right after the
     code; any value with `[]` data), `fuel` = the old fuel.
2. Result file: add `RiscvPmp.CFGVer.GenSegment` and
   `RiscvPmp.CFGVer.GenProg` to the import block (`iPureIntro` is
   available without an Iris import). Statements untouched. Proof:
   ```coq
   intros Hfit. unfold fits, layout_size in Hfit. simpl in Hfit.
   set (ι := [env].["p"∷ty_xlenbits ↦ SyncVal (bv.of_N init_addr)]
          : Valuation ["p"∷ty_xlenbits]).
   apply (ni_of_cells (regs' := map (concretize_reg_q ι) <x>_regs_q)
                      (cs := concretize_data ι (init_addr + doff) <x>_data_q)).
   - apply compile_clear; lia.
   - apply compile_in_range; [lia | unfold fits, layout_size; simpl; lia].
   - reflexivity.          (* regs; with PVOff: perm_of_eq. cbn. rewrite !bv.of_N_add. reflexivity. *)
   - apply perm_of_eq. cbn. simpl. solve_cells_eq.
   - apply (gen_prog_noninterferent "p" _ <x>_regs_q (asn.formula formula_true) doff
              <x>_data_q <x>_instrs fuel (asn.formula formula_true) ι init_addr).
     + reflexivity.
     + repeat constructor.
     + apply Prelude.nodup_fixed. reflexivity.
     + intros Σ' H'. iPureIntro. split; exact I.
     + (* data_ok; as compiled: countdown_mem (a pinned word)
          `cbn. repeat split; try reflexivity. unfold maxAddr, minAddr. lia.`,
          cmovznz4 (secret words) `cbn. repeat split; unfold maxAddr, minAddr; lia.` *)
     + apply Adequacy.contig_data_layout.
       * cbn. lia.
       * intros i s Hi. exact (concretize_data_addrs ι <x>_data_q I (init_addr + doff) i s Hi).
     + cbn. lia.
     + solve_valid valid_<x>_cfg_contract_param.
   ```
   Register-only (`data = []`, the Countdown `_param` form): `(cs := [])`,
   both `≡ₚ` bullets `reflexivity`, `data_ok` is `exact I`, the layout
   bullet `split; constructor`, the fit bullet `exact (fits_nil Hbound)`.
   `Adequacy.contig_data_layout` is written with the short path (EndToEnd
   does not re-export Adequacy; import rule 4).
3. Check: TIMED `make -j1` of `<x>.vo` and `<x>Result.vo` under the RSS
   watchdog, the statement-only diff of `<x>Result.v` against the
   pre-migration commit, and the VC's `Time`d cost against its old
   contract in ONE process, both orders (warm-up skews the first VC).

Step 6 result (2026-11-19, phase check of steps 1-5, on `4f0b67fe`). Route:
`-vos` of `Results.vos` + the six `Rsa*Valid.vos` (one `make -j1`, 1124.6 s
user, 7.46 GB peak, exit 0; the framework files GenSegment, Prelude,
Validity, EndToEnd, GenCompose, GenProg had been full-checked in step 4),
then each file's `.vok` alone under the 12 GB watchdog (never fired). All 26
green, 473.6 s user in total:

- changed files / users of removed names: SetX2 6.9 s, Precompute 8.0,
  MvSwap 7.2 (4.7 GB each); JumpsResult 12.4 (7.16 GB); CountdownRecResult
  20.0, PaddedLoopResult 20.3, SwapComposedResult 20.1,
  CountdownComposedResult 20.1, TwoLoopsComposedResult 23.1,
  MuladdParamResult 21.2, CheckScalarParamResult 16.0,
  CheckScalarPtrResult 17.2, RsaSpikeSub2Result 21.2, RsaCcopyGateResult
  21.0, RsaFmontValid 12.5, RsaMontymulSqValid 17.6, RsaMontymulValid 17.8,
  RsaTmontValid 12.6, RsaSpikeNestValid 12.1, RsaMuladdValid 17.8, Results
  11.3 (all 7.46 GB, the Result-file load floor).
- sentinels:

| Sentinel | user s (§0a) | user s now | peak GB (§0a) | peak GB now |
|---|---|---|---|---|
| `CheckScalarParamLoop2` | 19.5 | 12.2 | 4.76 | 4.76 |
| `Cmovznz4` | 15.0 | 17.3 | 4.82 | 4.90 |
| `MuladdParamLoopI` | 38.1 | 38.8 | 5.39 | 5.38 |
| `RsaCcopy` | 51.2 | 50.3 | 5.51 | 5.50 |
| `RsaSpikeSubResult` | 18.6 | 18.6 | 7.46 | 7.46 |

Cmovznz4 is 1.16x: its VC moved to `gen_prog_contract` in step 3 (the
accepted 1.64x VC slowdown, Emiel 2026-11-19), so this is expected, not a
regression of steps 4-5. CheckScalarParamLoop2 as in Phase 3 (§0a included a
Loop1 `-vos`). Files outside `Results.vo`'s closure other than the six
`Rsa*Valid` were not `-vos`'d (none uses a removed name); Phase 6's closure
restore covers them.

### Phase 5 — `theories/`

Any edit here invalidates every `.vo` in the repository: the phase is
edited as a whole and restored ONCE (ask Emiel first). `Solver.v` builds
only through `make` (about 6 minutes).

1. [Sonnet] Remove the unquantify port (commits `c5437a16`, `929d55c6`):
   - delete `theories/Syntax/GenOccursCheck.v` entirely (1,261 lines; only
     the port uses it) and its `_CoqProject` line;
   - `git show c5437a16 929d55c6 --stat`, then revert exactly those hunks:
     `Base.v` (its `Require`/export), `Messages.v` 117–139, `Chunks.v`
     214–242, `Formulas.v` 291–340, `OccursCheck.v` (5 lines),
     `Propositions.v` from L1953 to the end of `unquantify` (about L2140),
     the comment at `TypeDecl.v:877`.
   STOP if a hunk does not revert cleanly or a later commit built on it.
2. [Opus] Remove the drop's support, dead after Phase 3 (confirm each with
   `command grep -rw` first):
   - `Symbolic/Monads.v`: the `PExt` section (L943–1200) and the `CExt`
     section (L1719–1967);
   - `MicroSail/SymbolicExecutor.v`: the `SExt` lemmas (L526–847).
   Then the `SymProp.dropk` constructor and its plumbing (decision 9).
   Start from `git show 3cdaf029` (170 lines in `Shallow/Monads.v`,
   `Symbolic/Monads.v`, `Symbolic/OccursCheck.v`, `Symbolic/Propositions.v`,
   `Symbolic/Worlds.v`, `Syntax/Chunks.v`) and revert it by hand; later
   commits added more cases, so finish with
   `command grep -rnw "dropk\|acc_drop\|wdrop" theories case_study`, which
   must come back empty except for the three kept probes below. Known
   sites: `Propositions.v` (the constructor near L157–205, cases at
   383/427/470, `proper_dropk*`, the size/count functions, `dropk_prune`,
   `prune_dropk_sound`, the four push functions, `uq_dropk` which goes
   with the port anyway); `Worlds.v` (`acc_drop`, `wdrop`);
   `Symbolic/Monads.v:800`; `Shallow/Monads.v:497`; comments in
   `Refinement/Monads.v:1274`, `OccursCheck.v:250`, `Chunks.v:210`,
   `SymbolicExecutor.v` 524/795. Three kept probes match on the
   constructor in a node-counting function (`Example/Rsa/ZZArrvSplit.v:358`,
   `ZZArrvTagged.v:24`, `CheckScalar/ZZArrvInteract.v:171`): delete that
   one match arm in each.
   Do step 1 (the port) BEFORE this one: the port's code also matches on
   `dropk`. STOP if a proof that is not about `dropk` breaks.
3. [Sonnet] `PartialEvaluation.v`: delete the ~270 commented-out lines in
   `peval_bvadd_sound` (L2017–2346). Move the 26 `selftest_*` lemmas into
   one `Section SelfTests` at the end of the file, under a comment saying
   they are tests and nothing uses them (decision 6).
4. [Opus] Merges, each optional (skip one that does not close in two
   attempts): `peval_plus_sound`/`peval_minus_sound` bodies (L1855–1900);
   `Solver.v` `relop_eq_*_split` / `propeq_*_split` (L1470–1545,
   L2075–2150) and the four `formula_refuted_by` contradiction lemmas
   (L5071–5190); the stale comment at `Solver.v:4047`.
5. [Sonnet] `Bitvector.v`: unused `lxor_app`, `lxor_ones_r`,
   `mulx_raw_sound_gen_landswap` (grep first). Leave the `mulx` swap
   variants unless unused.
6. [Sonnet] Gate (decision 5), AFTER step 1: extend `scripts/gate.sh`'s
   proof-hole scan to the `theories/` files LISTED IN `_CoqProject` (not
   the directory: `theories/Staging/NewShallow/*` and
   `theories/Iris/LaterBinaryWp.v` are out of the build and contain
   `Admitted`). Check first that
   `command grep -n "Admitted\|Admit Obligations"` over those files is
   empty.
7. Not touched: the scheduler proofs in `Refinement/Monads.v` L1808–2290.

### Phase 6 — examples and small merges

1. [Sonnet, Haiku edits] `Example/HeavyPrelude.v`: the 26-line Iris import
   block repeated in about 14 heavy files. A NEW file, so
   `Example/Prelude.v` stays free of `EndToEnd`.
2. [Sonnet] `Example/BlkHelpers.v` (heavy): `withBlksV`/`blkAt`/`noBlk`
   (now `RsaMontymulValid.v` L72–93), `liftV` (5 files),
   `map_snd_combine_seq` (4 files).
3. [Opus] The register-only Result skeleton repeated in about 9 files: one
   lemma, if Phase 4 has not already made them uniform.
4. [Sonnet decides, Haiku edits] Example comments: history to the archive,
   as in Phase 2 step 2.
5. [Opus] Optional merges: `VerifierRel.v` `rcfg_verification_condition`
   with its loop twin, the three `*table_rel_of_faith_forget` lemmas;
   `Adequacy.v` the `intro_ptstomem_word` twins (L788–907) and the three
   copies of the `Htrip` discharge; `SpecIris.v` a prologue tactic for the
   19 `clem_arrv_*_sound` lemmas.
6. [Sonnet] Full closure restore: `-j1`, RSS watchdog, pre-approved (Emiel,
   2026-11-18); stop on failure or >1.5x baseline.
7. [Opus, with Emiel] The merge gate, once, then the merge into
   `KatamaranRel` (`branch-workflow`; comprehension check first).

## 4. Documentation that names removed code

Fix in the commit that removes the name: skills `cfgver-contracts`,
`cfgver-loop-vc` (`blkValid_of_loop_contract`, `is_head_table_of_list`),
`cfgver-ghosts` (`ghost_binds_nil`, `step_after_drop`), `cfgver-endtoend`,
`cfgver-memory` (`instrsAndDataMemory`), `cfgver-soundness`
(`adequacy_gen_RiscVNStepsExitCond`), `cfgver-gen-contract*`,
`cfgver-refinement`/`cfgver-rsolve` (the drop), `core-monads`
(`PExt`/`CExt`); `.claude/hooks/skill-path-guard.sh`; `CFGVer/CLAUDE.md`
(rows `GenSegment.v`, `GenCompose.v`, `GenContract.v`, `EndToEnd.v`, the
BlockVer name-clash paragraph); `REFACTORING_STATUS.md`;
`plans/PLAN-dropk.md` (mark superseded).

## 5. Open questions and what is NOT verified

No open questions (the two of v2 are decisions 9 and 10).

Not verified, because nothing could be compiled:

- that the VCs are unchanged after the drop is removed (Phase 3 exit check);
- that `rsolve` closes `rexFS` (Phase 3 has a fallback);
- that the newer generator's VCs cost at most 1.5× (Phase 4 pilot);
- the comment-block line numbers: they are from 2026-11-16 and will drift;
  locate blocks by content.

Still owed, separate from this plan: a verified read of the trusted
statement surface (the earlier audit was a subagent's and was not checked).
