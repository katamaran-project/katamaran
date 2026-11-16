# PLAN: loops as non-tail self-calls (VeriFast/Tuerk loop contracts) + automatic array access

**CLOSED (2026-11-16): MERGED into KatamaranRel as d6deaac0** (docs
cb9f2107; NOT pushed, push needs Emiel). Full `-j1` rebuild of
`_CoqProject` green before the merge (see "P4 RESULT" at the end of the
HANDOFF list). Nothing is left in this plan. NEXT WORK: PLAN-rsa Phase 3c,
the function half -- read `PLAN-rsa.md`'s HANDOFF (2026-11-05) and check it
against the files first (montymul's outer loop `mmoRec` is done here, in
`Example/Rsa/RsaMontymulOuter.v`). It needs Emiel's go-ahead and a new
topic branch off KatamaranRel (KatamaranRel is checked out in the worktree
`katamaran-relval-rsa`; the main worktree is still on `issue/arrv-auto`).

Status (2026-11-10): v3, R1 + R2 GREEN. Branch `issue/arrv-auto` off `issue/rsa-montymul`
3a60a935. Phase S's "second mode" is SUPERSEDED by "Real deal: one rule"
below. The census is done (all green pinned); R1 (light side of the one
rule) is implemented, see "R1" below.

## HANDOFF (2026-11-10, end of R2) -- R1 + R2 GREEN, next GATE S / P1

Load **cfgver-loop-vc** first (content-gated), then rocq-implementation.

- **R1 (light) and R2 (heavy) are both built**; see "R2 RESULT" and the
  timing log. Every existing loop is re-pinned (`selfBlk`, entry `[ctx]`),
  so nothing yet USES split fixed/entry parameters.
- **Not re-checked since R1:** the top-level VCs `MuladdParamVC.v`,
  `CheckScalarParamVC.v` (and `MuladdParam.v`, `CheckScalarParam.v`,
  `RsaCcopyGate.v`, `GenProg.v`) only got `-vos` in the R2 phase check.
  They run `sexec_cfg_addr` with `self := None`, so the self arm is dead
  there, but the full proof check is the merge gate's.
- **Next:** GATE S / P1-P4 below, each with Emiel's go-ahead (D3 auto-open,
  D4 auto-close still unbuilt).
- **UPDATE (2026-11-10, later): D3 auto-open is built, light side only** (see
  "D3 RESULT"). The heavy side (`VerifierRel`, `Adequacy`, …) is RED by
  agreement until D4 exists; then D6a (concrete mirror + refinement of
  `sexec_before`) once. Next: discuss D4's design with Emiel (step 3 of
  Phase S), then GATE S.
- **UPDATE (2026-11-10, later still): D4 auto-close is built, light side
  only** (see "D4 RESULT"). Phase S is complete on the symbolic side. Next:
  GATE S with Emiel, then D6a (heavy mirror of D3 + D4 together).
- **UPDATE (2026-11-10, GATE S): GO** (Emiel "GO, check RSA files first").
  The RSA light files are checked (D4 RESULT). Next: D6a design discussion.
- **UPDATE (2026-11-11): D6a DONE, heavy side GREEN** (see "D6a RESULT").
  Next: P3 migration (needs Emiel's go-ahead), then P4.
- **UPDATE (2026-11-11, later): O5 checked** (ed85beed; read-only, nothing
  built, no new ZZ probe; see "P3 census"), P3 design decisions recorded
  there. WAITING on Emiel's go-ahead for the probe. Next: the syntactic-match probe on one LoopN
  instance, then P3 in the order memcpy family -> ccopy -> LoopN ->
  montymul (mixed) -> rv_chain; memmove (b) restructure as a probe.
- **UPDATE (2026-11-11, later): LoopN syntactic-match probe GREEN** (see
  "LoopN syntactic-match probe"): the match holds; auto-open is 1.6x slower
  than the written takes on LoopI, undiagnosed. Next: Emiel's call on
  diagnosing that vs starting P3 (memcpy family).
- **UPDATE (2026-11-11, later still): the 1.6x is RETRACTED** (see the
  probe section): a measurement artifact (three VCs in one `coqc`, auto
  first). One VC per process, auto = written (~22.7 s file user each).
  Next: P3, memcpy family first (needs Emiel's go-ahead).
- **UPDATE (2026-11-12): P3 RsaCcopy loop GREEN at ~2x cost** (222fd786,
  see the P3 progress entry). NEXT: solver work M1-M4 in `Solver.v`, its
  design and steps in PLAN-bv-arith-solver "REVISION 2026-11-12" (load
  core-solver + rocq-implementation first). Then finish ccopy (controls,
  Gate, GateResult), then LoopN -> montymul (mixed) -> rv_chain -> P4.
  New probe `Example/Rsa/ZZCclShapes.v` (untracked): dumps the 25
  undecided bv formulas of `valid_ccl_loop` and a node census; reuse it to
  unit-test M1-M4 after Solver.vo is rebuilt.
- **UPDATE (2026-11-12, later): solver M1-M4 DONE, 7d4823ce**
  (PLAN-bv-arith-solver "M1-M4 RESULT"): built Solver.vo, SolverLin.vo,
  RsaCcopy.vo (30.3 s user; was 64.45 s, old invariant form 31.3 s), the
  sentinels (LoopN/LoopI/CSL1/CSL2/Cmovznz4 .vo, Cmovznz4Result .vok) and
  RsaMem{cpy,set,move}.vo, all GREEN within baseline. Other downstream
  `.vo`s are stale (Solver.vo changed); `RsaCcopyGate.v`/`GateResult` are
  not rebuilt. Probe `theories/Symbolic/ZZSolverM.v` (untracked; the
  M1-M4 preamble prototype) is superseded by Solver.v, deletable on
  Emiel's word. NEXT
  (needs Emiel's go-ahead): finish ccopy (Gate, GateResult rewired to the
  suffix form), then LoopN -> montymul (mixed) -> rv_chain -> P4.
- **UPDATE (2026-11-12, end): RsaCcopy P3 DONE, 59f4e8d3** (P3 entry "RsaCcopy
  DONE"): controls, `RsaCcopyGate.v`, split-block wrappers in `GenCompose.v`,
  `RsaCcopyGateResult.v` rewired, all built GREEN. NEXT (needs Emiel's
  go-ahead): LoopN -> montymul (mixed) -> rv_chain -> P4.
- **UPDATE (2026-11-12, later): LoopN P3 DONE** (P3 entry "LoopN: DONE"):
  template in place, LoopI/K/M, Tail, RsaSpikeSub, RsaSpikeNest in the
  suffix form, zero loop ghosts; heavy Results (MuladdParamResult,
  RsaSpikeSub(2)Result, RsaSpikeNestValid) and MuladdParamVC built GREEN.
  NEXT (needs Emiel's go-ahead): montymul (mixed) -> rv_chain -> P4.
- **UPDATE (2026-11-13): side trip PLAN-segspec DONE, GREEN, committed 835e18b4**
  (`plans/PLAN-segspec.md` §12). Every generated block except montymul's is
  now stated as a `GenSegment.SegSpec` (`MkSegSpec "q" (ExitOff t | ExitRet
  "r") code fuel regs pre post`, `ss_contract`/`ss_blk`). Each heavy site is
  one `blkValid_of_spec s LV _ Hcode Herase Hv`; `blkValid_of_seg_at`,
  `blkValid_of_loop_seg` and `_loop_seg_blk` are deleted. On resuming:
  - montymul's P3 also converts `mmtRec`/`mmqRec`/`mmbRec` (RsaMontymul.v,
    RsaMontymulOuter.v) to SegSpecs (Emiel: "skip them" in PLAN-segspec,
    left to this step). Pattern: any Phase 3 file of PLAN-segspec §12,
    e.g. `RsaMemcpy.v` `mlSpec`.
  - About 35 CFGVer `.vo`s are STALE (Results.v, BearSSL*, Aes,
    CheckScalarPtr, the basic examples + Results), from the SegSpec Phase 1
    `GenSegment.v` edit. Emiel: "leave it for now". Not a blocker for
    montymul; the full rebuild needs Emiel's go-ahead.
  - GREEN at 835e18b4 (-j1 watchdog): GenProg, CheckScalarParamResult,
    CountdownRecResult, MuladdParamResult, RsaCcopyGateResult,
    RsaSpikeNestValid, RsaSpikeSub(2)Result, RsaMemcpy/Memset/Memmove,
    RsaSpikeArrv, RsaSpikeSb.
  - NEXT STEP: montymul P3 (mixed contract, P3 census), with Emiel's
    go-ahead. Read the P3 census and "LoopN: DONE" entries first.
- **UPDATE (2026-11-13, later): montymul P3 started; `clem_arrv_split` is
  now REGISTER-COUNTED** (Emiel: "fix it in a lasting way", "Generalise
  clem_arrv_split"). The problem: montymul's unrolled loop mmq takes the
  first L4 = n & -4 cells of y/m and the remainder loop mmt the last R. In
  the suffix form each block owns only ITS cells, so the caller must cut
  the array at the symbolic count L4, which no literal-`k` lemma could.
  Every unroll+remainder loop over one array hits this (to confirm
  read-only in i31_modpow2 / decred / rsa_i31_priv).
  - New form: `clem_arrv_split w s t (r : RegIdx)`: `arrv a n e vs ∗
    r ↦ᵣ k ∗ secLeak k ∗ k ≤u n ⊢ r ↦ᵣ k ∗ ∃ v1 v2, arrv a k (a + s·k) v1 ∗
    arrv (a + s·k) (n + (−1)·k) e v2 ∗ vs = v1 ++ v2`. The register chunk
    binds k (precise), the CLem stays closed data (cauto_ghosts unaffected).
    `secLeak k` is needed: neither the register nor `k ≤u n` (interpreted
    per run) makes the two runs' k agree, and arrv is False at a
    NonSyncVal count.
    Helpers `clem_split_at`/`clem_split_rest` (Verifier.v). The literal
    form had no users outside the untracked `ZZArrvCatalogue.v`.
  - Soundness: `SpecIris.interp_arrv_split_bv` (bv count, from the N one),
    `clem_arrv_split_sound` reworked. Verifier.vo 19 s / 4.7 GB, SpecIris.vo
    112 s / 8.06 GB, GREEN. Heavy chain (VerifierRel ...) not rebuilt: it
    uses CLem only generically.
  - Montymul design: in mmb, after the x/d set-up (a point both the L4 = 0
    and L4 > 0 paths pass), split y and m at A1 (= L4); mmq owns the L4
    prefix, mmt the R suffix; after mmt `join` gives `v1 ++ v2` and the
    split's equation closes mmb_post, so `rv_chain`/`mb_search_ch` go. d
    keeps its window ghosts; its counts/values become ENTRY parameters
    (dd included). All three blocks as SegSpecs.
  - **Two result tags** (Emiel: "Split names two tags"): the form is now
    `clem_arrv_split w s t t1 t2 r`, prefix tagged t1, suffix t2 (join's
    `t1 t2 t` mirror). With one tag the halves are same-shape arrays and
    every later match on them (a block consume, the closing join) branches
    per candidate; on a k = 0 path they even share a base. Montymul: y/m/d
    split into yq/yt, mq/mt, dq/dt; mmq uses the q tags, mmt the t tags;
    `join 4 4 "yq" "yt" "yv"` restores the caller's array. Proof body
    unchanged (tags are Iris-invisible).
  - **mmt/mmq/mmb converted** to SegSpecs in the suffix form;
    `rv_chain`/`mb_search_ch` DELETED. Outer loop `mmoRec`: DONE
    2026-11-15, see the UPDATE "mmoRec GREEN" below.
  - Closer-cost fixes found on mmq (all shared, all GREEN, 2026-11-13):
    - Solver `ResimpSecLeak` (core-solver).
    - `bv_lin` single pass (`MuladdParamClose.v`; the unused
      `bv_lin_rw_in`/`rw_land_ones_in` deleted 2026-11-14, Emiel).
    - **`Contracts.erasure_norm`** (Emiel: "Shared tactic"): after
      `cbn [Erasure.inst_symprop]` the goal's `inst_eq` atoms still carry
      the erasure layer (`inst_eterm`/`nth_error`/`Ty_eq_dec` per variable
      occurrence), which `eexists`/`hnf`/`cbn` reduce with no sharing. A
      whitelist `lazy` then ONE whole-goal `cbn`; used by `solve_mb_vc`
      and RsaCcopy's `solve_cc_vc`/`solve_cc_all` (cfgver-solve-vc).
      mmq goal 7: 145 → 98 s, its `eexists` 45 → 0.27 s (cbn-only control
      79.5 s vs 4.8 s for the pair).
  - Measurements after all three (one at a time, `rocq_compile_file`):
    LoopI 37.3 s, CSL2 12 s, Cmovznz4 15.1 s, RsaCcopy 47 s (sentinels;
    negative controls still fail); RsaMontymul 563.7 → 391.8 s (mmq tactic
    231 s + Qed 92 s), peak 11.27 GB; RsaMontymulOuter 76 s (valid_mmb
    44 s, Qed 21 s). The Iris Result sentinel was skipped: Solver.v makes
    ~20 heavy files stale, the merge gate covers it.
  - Memory: the old 9.53 GB RsaMontymul baseline does not reproduce; the
    pre-fix file under the same conditions hit 11.1 GB in the tactics and
    was OOM-killed at Qed. ~11.3 GB is close to the 14 GB box ceiling.
  - Remaining hot spot: `bv_lin`'s `Z.div_mod` elimination (58% of mmq
    goal 7, 519 set pairs).
  - TODO when Solver.v is next touched: its Resimp COST comment ("LoopI
    1.59x, RsaCcopy 1.65x, RsaMontymul 2.4x" for w1) is partly stale
    (w1 vs wlctx made no difference on mmq). Not edited now: a comment
    edit restales every `.vo`.
- Untracked `ZZ*.v` probes: R2's own (census `ZZLoopCall.v`,
  `ZZPinCensus.v`, the LoopI debugging `ZZLoopI*.v`) are deletable now that
  R2 is green -- ask Emiel which of the rest (RSA `ZZMmq*`, ...) to keep.
- **UPDATE (2026-11-15): mmoRec GREEN** (after the side trips
  PLAN-order-free-consume and PLAN-consume-scheduler, which removed the
  ∗-order block):
  - Probe `Example/Rsa/ZZMmo.v` (untracked), re-run after renaming
    `clem_arrv_angelic` → `clem_arrv`: the mmb block's pre in the orders
    X·Y·D·R, R·Y·D·X, D·Y·R·X all give no error (R·X·D used to fail). Its
    census of the real mmoRec VC: merge prefix k = 0/2/4 → 2 errors, the
    full merge (k = 6) → 0 errors, postprocessed to `block`; a `False` post
    gives 1 error (mmo_pre is not vacuous).
  - `RsaMontymulOuter.v` now ends with mmoRec: `mmo_pre` (mmb_post at
    an := a, ∗ mmb_facts), `mmo_post_g`/`mmo_post`, `mmoSpec` (SegSpec,
    `ExitOff 616`, fuel 20, entry `[ctx]`), `mmo_merge` (on the latch `sw`,
    instr 2: dd add_last, empty_elim dw/dq/dt, join y and m; Emiel "Latch
    joins"), `mmo_annot_g`/`mmo_annot` (mmbBlk at 5), `mmo_lint`,
    `valid_mmo : cfg_vc_loop mmoBlk mmo_annot` by `solve_mb_vc`. Negative
    controls: (c1) y/m values swapped in the post, (c2) no latch merge;
    both `Fail`.
  - Timing (`rocq_compile_file`, coqc, one file): `valid_mmo` tactic 4.4 s
    (Qed < 9.8 s), c1 12.4 s, c2 10.3 s; `valid_mmb` 45.7 s + Qed 24.6 s
    (was 44 + 21). File total ≈ 110 s. pet OOMs (> 7.6 GB) on
    `rocq_start(theorem := valid_mmo)` in this file: use coqc.
  - The file is still NOT in `_CoqProject` (build it by hand).
  - NEXT (needs Emiel's go-ahead): P4 (below: delete CLems that lost their
    users, docs, merge gate into KatamaranRel), then back to PLAN-rsa Phase
    3c, "outer loop + the function" (its outer-loop half is this mmoRec;
    the function remains; re-read the PLAN-rsa HANDOFF, written before
    O5/arrv-auto, against the current files). Open: whether
    `RsaMontymulOuter.v` joins `_CoqProject` now.
- **UPDATE (2026-11-16): P4 GO** (Emiel: "Full P4", "Add it now",
  "Delete all ZZ probes"). CLem census (non-probe users): only
  `clem_arrv_lockstep` has none (`count0` stays: D4 auto-close emits it;
  every other `clem_arrv_*` keeps an Example user). Scope: archive + delete
  lockstep, deferred doc edits, `RsaMontymulOuter.v` into `_CoqProject`, one
  full rebuild (the merge gate), merge into KatamaranRel. The 67 untracked
  ZZ probes are deleted, and then (Emiel "Delete them") the ~1135
  GITIGNORED `Example/ZZ*` probes too; the 15 TRACKED ZZ probes stay (the
  skills cite `ZZArrvCatalogue.v`, `ZZArrvWords.v`).
- **P4 RESULT (2026-11-16): DONE, GREEN.** Edits e5c4532b. Full
  `make -f Makefile.coq -j1 TIMED=1 -k` of `_CoqProject` (now including
  `RsaMontymulOuter.v`): EXIT 0, 91 files, 3104 s wall / 2588 s user,
  peak 10.55 GB (RsaMontymul 551.9 s, = baseline; MuladdParamVC 283 s;
  Outer 111.8 s / 6.57 GB). No watchdog kill (1.5x of the Phase-3 build
  of PLAN-consume-scheduler). One outlier, BearSSLCheckScalarLoop1Result
  1.84x, re-timed alone at 1.16x: contention. Every `Fail` control still
  fails (the build is green). Hole scan clean.
- **MERGED (2026-11-16):** into KatamaranRel as d6deaac0 (`--no-ff`, in the
  worktree `katamaran-relval-rsa`, where KatamaranRel is checked out), after
  Emiel's comprehension check. NOT pushed (push needs Emiel). PLAN-arrv-auto
  is CLOSED. NEXT: PLAN-rsa Phase 3c, the function half (re-read its
  HANDOFF against the files; needs Emiel's go-ahead).

Origin: TODOS.txt "arrv ghost-lemma bloat", items A (auto-open) and B
(cursor arrays); PLAN-bv-arith-solver O5(b). Evidence: RsaMontymulOuter's
stopgap `rv_chain` closer, the per-access `take_first`/`add_*`
annotations, and the loop glue (`empty`, `empty_at`, `flip`, `lockstep`,
`count0`, `join`, `empty_elim`, the D13 value tracking `VM = rev dM ++ rM`).

## Emiel's decisions (2026-11-09)

- Scope "Full B (reads + writes)": migrate the LoopN users, delete the CLems
  that become obsolete, remove `rv_chain`.
- "Rewrite the PLAN around the non-tail self-call" (after reading how
  VeriFast verifies memcpy, below). This replaces draft v1's mechanism A2
  (index from the address, `bvnth`/`bvupdate`, arrv with an excluded-index
  set); see "Dropped" at the end.
- Spike: "Tiny synthetic loop"; Admitted/unbuilt soundness OK, light branch
  only; the rebuild is approved ("Yes, when ready").
- **"Yes, real deal, check the existing loops first"** (replaces the spike's
  second mode): ONE rule. `sexec_cfg_addr`'s `loop : bool` becomes
  `self : option (SelfCall Σ0)`; the tail rule and `loop_post`'s head disjunct
  are deleted; D6 is done for real. First every existing loop VC is checked
  under the self-call (census below).
- **"Split fixed/entry"**: at the self-call, the contract's FIXED parameters
  are pinned to the caller's values; only its ENTRY parameters (cursor,
  count, suffix values) are fresh angelic, as in VeriFast. Existing
  contracts are all-fixed.
- **"Typed split in BlkAnnot"**: `BlkAnnot = {blk_fixed; blk_entry;
  blk_contract : Contract (blk_fixed ▻▻ blk_entry)}`, `blk_ctx b :=
  blk_fixed b ▻▻ blk_entry b` (a `Notation`, so it is the same term
  everywhere and `blockSound` keeps its statement). Existing blocks: `blk_entry := ε`
  (`Σ ▻▻ ε` reduces to `Σ`), built by `selfBlk c`.
- **"(a) VC takes the BlkAnnot"**: `cfg_vc_loop (b : BlkAnnot) a`. Every
  existing loop VC statement migrates to its block (`mmtBlk`, …); examples
  without a block get one (`selfBlk`).

## Census: existing loops under the self-call (2026-11-09)

Probe `Example/ZZLoopCall.v` (untracked): `cfg_vc_loop_call` = self-call
with ALL parameters fresh angelic; `cfg_vc_loop_pin` = all parameters pinned
to the caller's (= what an all-fixed contract gets). Closers unchanged.

| VC | angelic | pinned | old |
|---|---|---|---|
| CountdownRec `valid_cd_rec` | ✅ 0.08 s | ✅ 0.07 s | |
| RsaMemcpy `ml` / `mf` | ✅ 0.66 / 0.36 s | ✅ 0.37 / 0.22 s | 0.56 / 0.38 s |
| RsaMemset `msl` / `mfs` | ✅ 0.39 / 0.27 s | ✅ 0.23 / 0.17 s | 0.31 / 0.28 s |
| RsaMemmove `mvl` / `mvf` / `mwl` / `mwf` | ✅ 0.48 / 0.75 / 0.31 / 0.67 s | ✅ 0.42 / 0.75 / 0.31 / 0.67 s | 0.38 / – / 0.30 / – s |
| RsaCcopy `valid_ccl_loop` | ❌ | ✅ 7.57 s | ~7.9 s |
| MuladdParamLoopI `valid_in` | | ✅ 12.46 s | file 24.2 s user |
| CheckScalarParamLoop2 `valid_l2` | | ✅ 1.74 s | file 14.3 s user |

(LoopI + CSL2 probe: 29.3 s wall, 25.2 s user, 5.05 GB, both loads included.)

RsaCcopy angelic: its limb phase does not mention the parameter `dl`, so
`dl`'s angelic binder survives postprocess (`angelicv_prune` only prunes
`error`); the header phases close only if the closer guesses `dl := []`,
and the limb phase failed. Pinning removes the guess. This is what decided
the split. Negative controls still fail, both angelic and pinned:
CountdownRec, Memcpy, Memset, Memmove ×2. LoopI and CSL2 OOM pet (> 7.6 GB);
they run as a coqc probe (`Example/ZZPinCensus.v`, untracked).

## Why: our loop rule is a TAIL call

Our loop rule is already pre/post + Löb (Emiel). `blockSound_of_loop_vc`
(Adequacy.v ~2128) does `iLöb`, and its hypothesis `blockSound`
(Adequacy.v:1501) quantifies over EVERY valuation `ι` and EVERY
continuation `ExitCond`. What restricts it is the VC: `Contracts.loop_post`'s
head disjunct makes the back edge a TAIL call:

| | today (`loop_post`, `is_head` stop) | VeriFast / Tuerk |
|---|---|---|
| at the head | consume `Inv(ι)`, STOP | consume `Pre(ι')`, produce `Post(ι')`, go on to the exit |
| parameters of the call | the SAME `ι` (`sub_a_to_an` is Σ ↦ Σ), so whatever changes is ∃ inside the pre | FRESH `ι'`, angelic (`i+1`, the tail) |
| heap left over | dropped | kept as a frame |
| after the call | the IH with the same `Hk` | `Post(ι') ∗ frame` must give `Post(ι)` |

With a tail call, work already done can only live in the invariant: hence
the done arrays and all the glue above. With a non-tail call the done cell
stays in the frame and is consed back after the call.

VeriFast's memcpy (C tutorial §28, Jacobs-Smans-Piessens), verbatim:

```c
for (int i = 0; ; i++)
  //@ requires dest[i..count] |-> _       &*& [f]src[i..count] |-> ?cs0;
  //@ ensures  dest[old_i..count] |-> cs0 &*& [f]src[old_i..count] |-> cs0;
{
  //@ open chars(dest + i, _, _);
  //@ open chars(src + i, _, _);
  if (i == count) break;
  dest[i] = src[i];
}
```

The spec mentions only the SUFFIX; the copy relation is just
`dest suffix = src suffix = cs0`; no take/drop, nth/update, rev or lemma.
`chars` is a precise cons predicate, so the split is one `open` (head cell
+ rest) and the cons-back after the implicit recursive call is an
automatic close. The opens are needed because `count` may be 0 at the
`break` (then `cs0 = nil`).

## Design

**D1 Loop VC with a self-call (Verifier.v).** In a loop VC, at the head
(`loop && is_head tbl apc && negb first`, Verifier.v:1714), instead of
`pure apc` (stop): fire the loop's OWN contract as a block,
`sexec_block self apc` (Verifier.v:1565: angelic logic variables, consume
the extended pre, produce the post, resume at `cfg_exit` under the chosen
valuation), then continue; the next step is at the exit and stops there.
`loop_post` loses its head disjunct and becomes "`an = ex` ∗ Q". The
blk_code_in check is trivially true (same table), so call `sexec_block`
directly. A new loop flag value selects it (D5).

**D2 Contract shape.** The loop contract's logic variables are the
iteration's ENTRY values (cursor pointers, remaining count, suffix values);
the post may mention them (VeriFast's `old_i`, `cs0`). No contract-level
ghost variables (`VM`), no done arrays. Suffix chunks are ordinary
`arrv w s t [p; m; e; vs]` with `p` the current pointer.

**D3 Auto-open at an access.** For `LOAD imm rs1 ..` / `STORE imm _ rs1 ..`:
read `rs1 ↦ t` off the heap (not consumed), `p := peval (t + sext imm)`;
if no `ptstomem` cell of that width sits at `p` and an `arrv` chunk of
matching width (LW/SW ↔ w = 4, LBU/SB ↔ w = 1) has base syntactically `p`,
run `clem_arrv_take_first` on it before the instruction. A plain syntactic
base match: no index arithmetic. Its count must be provably nonzero (from
the loop guard); otherwise the take fails as today. Silent when nothing
matches, so existing examples (which take their cells explicitly) are
unaffected apart from a heap scan per access. Hook: around the instruction
in `step_after_drop` (Verifier.v ~1620), CFGVer-local.

**D4 Auto-close and empty at the stop.** In a self-call loop VC only,
before the exit consumes the post, a normalisation pass over the heap:
(N1) an arrv whose count is the literal 0 gets `vs = []` (`count0`);
(N2) a `w`-byte cell at `a` next to an arrv at `a + s` of the same
`w s` is folded (`add_first`). N1 is VeriFast's auto-open at
`count == 0`; N2 its auto-close after the recursive call. NOT run before the
self-call's consume (there the pre wants the suffix at `p + s`, unfolded).
The tag of the folded arrv is the suffix's.

**D5 One rule or two. SETTLED: one rule** (decisions above). Original text:
The tail rule is the self-call rule with
`Post := Q` and a dropped frame, so old invariant loops should verify under
D1 too, paying one extra produce + consume of Q per back edge (and relying
on the solver for parameters the pre does not pin, e.g. LoopN's `VM`).
Spike: a SECOND mode beside the old one, so no existing VC changes. Decide
after measuring whether to migrate everything and delete the tail mode
(less complexity) or keep both (O1).

**D6 Soundness (real phases).** No change to `theories/`.
(a) Concrete executor (`VerifierRel.v`): the same self-call branch
(`cexec_block`), auto-open/close as ordinary CLem calls with angelic
arguments; refinement reuses `rexec_block` and the CLem refinement.
(b) The run soundness (`sound_scfg_loop_vc_myWP2_w`) takes
`▷ ∀ v, blockSound words v self` and uses it at the self-call; it is
available because the self-call comes after at least one step (`first`).
(c) `blockSound_of_loop_vc` passes its Löb IH there; only the exit branch
remains. That is three proofs in the heavy branch, not "one lemma"; the
hypothesis is already general enough, which is what keeps it modest.

## Phase S: the spike (symbolic side, light branch only)

Three steps, each checked interactively before the next (Emiel: "read-only
probe first", then, after the correction below, "Post drops arrays").
Probes live in `Example/ZZLoopCall.v`, untracked until GO.

- **Step 1: D1 alone.** Verifier.v: the self-call at the head, as a second
  loop mode (D5). Contracts.v: `cfg_vc_loop_call` (or a mode argument),
  `loop_post` without the head disjunct. Probe: the loop below with a post
  that does NOT return the arrays (they stay in the frame and are dropped),
  and explicit `take_first` ghosts before `lw`/`sw`. It tests the consume of
  `Pre(ι')` at the head, the produce of `Post(ι')`, and the stop at the exit
  (O2). Why not a read-only post: ANY post that hands an array back (even
  "src unchanged") must fold the head cell onto the suffix (`add_first`)
  AFTER the self-call, and there is no ghost slot there; that fold is D4.
  Negative control: the guard removed must fail (the take needs `m ≠ 0`).
- **Step 2: D3.** Auto-open in `step_after_drop`; the step-1 probe without
  its `take_first` ghosts must stay green.
- **Step 3: D4.** The stop normalisation (N1 `count0`, N2 fold); the full
  probe below with the copy post and zero annotations.
- **Probe loop** (all three steps):

  ```
  head: beqz a2, exit        ; m == 0 -> exit
        lw   t0, 0(a1)       ; auto-open src suffix
        sw   t0, 0(a0)       ; auto-open dst suffix
        addi a0, a0, 4
        addi a1, a1, 4
        addi a2, a2, -1
        j    head            ; self-call
  exit:
  ```
  Pre: `a0 ↦ d`, `a1 ↦ s`, `a2 ↦ m` (public), `arrv 4 4 "d" [d; m; e1; _]`,
  `arrv 4 4 "s" [s; m; e2; cs]`. Step-3 post: `arrv "d" [d; m; e1; cs]`,
  `arrv "s" [s; m; e2; cs]`, ZERO annotations.
  Step-3 negative controls (each must FAIL): the post claims
  `dst = rev cs`; the post claims src changed; the guard removed (an access
  with `m` possibly 0); the program also writes `0(a1)` while the post
  claims src unchanged.
- **Regression** (after step 3). Light-branch sentinels with the second
  mode unused:
  LoopI, CSL2, Cmovznz4, RsaCcopy, RsaMemcpy (`valid_ml_loop`). Unchanged
  VCs except D3's scan, so timings should match baseline.

Build: Verifier.v onward on the light branch only (`theories/` untouched;
smaller than the rebuild draft v1 needed), -j1 under the watchdog.

**GATE S (go/no-go):** (1) the step-3 probe green with zero annotations;
(2) every negative control fails; (3) its cost recorded (no baseline exists; compare
with RsaMemcpy's `valid_ml_loop`, 1.35 s warm / 5.1 s cold, which proves
the same copy relation with the old glue); (4) sentinels within 1.2x
baseline.

## R1: the one rule, light side (2026-11-09, implemented)

- Verifier.v: `BlkAnnot {blk_fixed; blk_entry; blk_contract}` +
  `Notation blk_ctx`; `SelfCall Σ0 = {sc_blk; sc_fix : Sub (blk_fixed
  sc_blk) Σ0}`; `selfBlk c` (entry `[ctx]`). `sexec_block_at b fx`
  (angelic over `blk_entry` only, `env.cat fx ent`); `sexec_block` = angelic
  `blk_fixed`, then `sexec_block_at`. `sexec_cfg_addr`'s `loop : bool` is
  `self : option (SelfCall Σ0)`: the exit test is `is_exit` alone, and at
  the head (not `first`) `Some sc` fires `sexec_block_at (sc_blk sc) (subst
  (sc_fix sc) trans)`, then a demonic `np`, then continues (no
  `blk_code_in`: same table). `self_of_blk b = MkSelfCall b (subst
  (sub_cat_left (blk_entry b)) sub_wk1)`: the loop VC pins the fixed
  parameters to its own. `scfg_loop_verification_condition b …`.
- Contracts.v: `loop_post ex Q` (exit disjunct only), `CFG_VC_loop_triple
  b …`, `cfg_vc_loop (b : BlkAnnot) a`, `loop_post_interpret` single
  disjunct; `sub_a_to_an` deleted. Old block verbatim:
  `.claude/archive/loop-post-head-disjunct-2026-11-09.md`.
- Examples: every `{| blk_ctx := X ; blk_contract := Y |}` became
  `selfBlk (Σ := X) (Y)`, every `cfg_vc_loop A` became `cfg_vc_loop
  (selfBlk A)` (scripted, 30 records, 72 statements, ZZ probes untouched).
- NOT yet: the heavy branch (VerifierRel `cexec_cfg_addr`/`cexec_block`,
  Adequacy `blockSound_of_loop_vc`, GenCompose `blkValid_of_loop_contract`
  and its two literal records). Until R2 the Result files do not build.
- Light check GREEN (timing log): 4 sentinels within baseline, all 23
  migrated light loop files compile, negative controls still fail.

## R2: the heavy side -- decision (Emiel 2026-11-09: "Pinned mirror")

The CONCRETE self-call is PINNED too, mirroring the symbolic one: the
concrete triple has its own valuation `lenv`, so `cexec_cfg_addr` takes
`self : option {b : BlkAnnot & Valuation (blk_fixed b)}` (computed in
`cexec_triple_addr` as `inst (sc_fix sc) lenv.[a↦a]`) and its self arm runs
`cexec_block_at b fx v` (angelic over `blk_entry` only); `cexec_block` =
angelic `blk_fixed`, then `cexec_block_at`. The self arm is a third angelic
arm (stop | self | execute), since `is_head` is one-way like `is_exit`.
Why (vs fully angelic): refinement pairs structurally (one
`rexec_block_at`, no one-sided angelic-instance lemma), and Adequacy gets
the self-call address v' = v from `Hpl` because the placement is pinned, so
no `blk_code_in` check and no light-side change. ASSUMPTION: the placement
mentions only FIXED parameters -- trivial for `selfBlk` (entry `[ctx]`), a
premise beside `Hpl` once D3/D4 split blocks exist. The rejected
alternative (fully angelic concrete) needs a code-in check on the self arm
(blockSound owns only its span, so containment needs v' = v) or a
head-address guard.

## R2 RESULT (2026-11-10): heavy side GREEN

- **Adequacy.v** ("Pin via precondition"): `selfSound words instrs self`
  (persistent; True for `None`; for `Some (b, fx)`: the precondition at
  `env.cat fx ent` and address v gives `blk_span v b ⊆ instrs`, plus
  `∀ v, blockSound words v b`). `sound_exec_cfg_addr_myWP2 self first`
  takes `(if first then ▷ selfSound else selfSound)` (`later_if` strips the
  `▷` at the entry step). `sound_cexec_triple_addr_myWP2_w` takes
  `▷ selfSound … (cself_of self ι.[a↦_])`; the non-`_w` form is
  specialised to `None` (only caller: the top-level VC).
  `sound_scfg_loop_vc_myWP2_w` takes the BlkAnnot and the `▷ selfSound` at
  the fixed half (`cself_of_self_of_blk`). `blockSound_of_loop_vc`: the Löb
  IH supplies `selfSound`, the containment comes from `Hpl` at the
  self-call's entry + the new premise
  `Hfix : ∀ fx e1 e2, inst placement (env.cat fx e1) = inst placement (env.cat fx e2)`
  (stated semantically, not as "the term mentions only fixed variables").
  `loop_stopped` and the post use the 2-argument `Contracts.loop_post`; the
  head-stop case of the proof is gone. Duplicate `pure_keep` removed.
- **GenCompose.v:** `seg_vc_loop (b : BlkAnnot)`; the two literal records
  are `selfBlk (…)`; `blockSound_of_loop_contract` takes `Hfix`;
  `blkValid_of_loop_contract` discharges it for `selfBlk` by `env.view` on
  the empty entry envs; `Hv`s are `cfg_vc_loop (selfBlk c)`.
- **EndToEnd.v**: unchanged, builds. No authoring change in any Result file.
- Phase check: changed files + every user of a changed name (grep) full;
  their stale dependencies `-vos`. No negative controls in the touched files.

## D3 RESULT (2026-11-10): auto-open, light side GREEN

Emiel: "Light only" (heavy side may stay red until D3 + D4 exist, then
D6a once), "step 1 first" (ghosts probe, then no ghosts), "Count misfires
first", "Harden auto-open first".

- **Mechanism** (`Verifier.v`, the AUTO-OPEN block before `lookup_instr`):
  `step_after_drop` runs `sexec_before ai := sexec_ghosts (ai_ghost_before
  ai) ;; auto_open (ai_instr ai)`. `auto_open_lems` reads `rs1`'s value off
  the heap (`find_chunk_ptsreg_precise`, not consumed), forms `p := peval
  (t +ᵇ sext imm)` as execute_LOAD/STORE does, and returns
  `[AnnotCLemma (clem_arrv_take_first w s t)]` iff no `ptstomem` /
  `ptstomem_readonly` cell sits at `p` (`chunk_cell_at`) and the FIRST arrv
  of the access width starting at `p` whose count does not peval to `0`
  (`chunk_arrv_at`) exists; otherwise `[]`, whose bind collapses
  (`ghost_binds_nil`). It only CHOOSES a ghost; what runs is the ordinary
  CLem, so soundness is take_first's. Concrete side: not built (D6a).
- **Hardening** ("Harden auto-open first"): the count≠0 conjunct and the
  readonly arm. Why: the cell test is syntactic and MISSES real cells,
  because peval is not a normal form (`peval(4+(-c+nl+s))` = `4 +ᵇ (s +ᵇ nl
  -ᵇ c)` vs `peval(4+(0xffffffff*c+nl+s))` = `4 +ᵇ (s +ᵇ nl +ᵇ 0xffffffff
  *ᵇ c)`, Term_eqb false; TODOS.txt). A miss plus an empty array at that
  address (a done prefix ending at the cursor) used to force a doomed
  take_first, an unconditional failure of the path, not a discarded branch.
- **Probe** `Example/ZZAutoOpen.v` (untracked): the copy loop with split
  fixed `[q; e1; e2]` / entry `[d; s; m; cs; ds]`; `valid_ac_ghosts`
  (explicit takes) 0.49 s, `valid_ac_plain` (NO ghosts; failed before D3)
  0.79 s; both Fail controls (guard removed) still fail. Post drops the
  arrays (no fold without D4).
- **Misfire census** `Example/Rsa/ZZCclAutoCensus.v` (untracked):
  RsaCcopy's valid_ccl_loop with a debug break per access, 23 heaps.
  auto_open fired 4 times, all in the branch where the WRITTEN `take_first
  td` matched the done "dv" array (same tag as the remaining one; the
  CLem's array consume is angelic), a branch that fails anyway. With the
  written takes REMOVED (`no_take`) valid_ccl still proves: 5.36 s vs
  7.7 s warm with them, so P3 dropping them is a saving.
- **Sentinels** (user s, after hardening; D3-era, SUPERSEDED as baselines
  by P3, which added negative controls: LoopI 39.04, RsaCcopy 50.72, see
  the measurement table 2026-11-12): LoopI 24.15 (24.2), CSL2 14.29
  (14.3), Cmovznz4 15.10 (15.1), RsaCcopy 31.35 (27.0; ccl 10.21 s, ccf
  3.13 s), RsaMemcpy 14.77 (14.07; proofs 2.92 / 0.22 / 0.06 s). RsaCcopy
  is 1.16×, inside the 1.2× gate; warm rerun of valid_ccl 7.7 s vs 10.2 s
  in the build, so mostly noise, but the scan is not free there. RsaCcopy
  Fail control still fails.
- **Heavy side RED by agreement (NOT rebuilt, so the exact breakage is
  unmeasured):** the concrete `cexec_cfg_addr` has no mirror of
  `sexec_before`, and `VerifierRel`'s refinement unfolds `step_after_drop`
  (~line 1920) expecting the ghosts alone. D6a fixes it together with D4.

## D4 RESULT (2026-11-10): auto-close, light side GREEN

Emiel: "Fold opened cells only" (O4's restriction, from the start),
"Confirm first", "Executor argument", then on the count0 rule "Never
branch".

- **Mechanism** (`Verifier.v`, AUTO-CLOSE block): `auto_open` also returns
  what it opened, `(w, s, t, p)`. `step_after_drop` / `sexec_cfg_addr`
  thread that list `os : SOpened` as an executor argument. The stop arm
  runs `auto_close os` only when `self = Some _`, i.e. only in a loop VC,
  before `ens` is consumed. `auto_close_lems` emits two groups:
  1. `count0` on every arrv whose count pevals to 0 AND whose (w, s, t)
     occurs once in the heap (`close_shape_unique`);
  2. per opened entry, newest first, when a width-w cell is still at p and
     a same-shape arrv is based at `peval (p + s)`: `count0` if that array
     is count-0 and not already in group 1, then `add_first`
     (`close_opened`/`fold_into`).

  Each lemma is an ordinary CLem, so soundness is the catalogue's.
- **Why the uniqueness filter:** a blanket count0 broke RsaMemcpy
  `valid_ml_loop`. count0's array is matched angelically by tag, and memcpy
  has two "dv" arrays (done, count k'; remainder, count 0). The choice
  opened a disjunction. The `rest = []` it assumed sat inside it, so
  postprocess could not substitute it into `vs = done.1 ++ rest`, which was
  assumed above it. That left the true leaf `done.1 = done ++ x :: r.1`,
  which `rv_leaf` cannot close (it would need subst plus `app_nil_r`). The
  run also went from 0.22 s to 8.5 s. The failure was incompleteness, not
  unsoundness. Rejected alternatives: a precise count0 taking the base
  (needs a CLem argument, SpecIris and D6a), and a closer-side subst in
  `rv_leaf` (treats the symptom; the branching stays).
- **Probe** `Example/ZZAutoOpen.v`: `valid_ac_copy` (copy post, NO ghosts),
  which failed with only the fold (zero-trip residual `ds = cs`), passes in
  0.26 s. `valid_ac_ghosts` 0.50 s, `valid_ac_plain` 0.80 s; all four Fail
  controls still fail. The file takes 17.19 s user (17.09 s).
- **Sentinels:** see the timing log; all within baseline.
- **RSA light rest (GATE S, Emiel "GO, check RSA files first"):** Memset,
  Memmove, SpikeSub/Sub2/Sb/Nest GREEN unchanged (timing log). RsaSpikeArrv's
  negative control `mc_post_swap` (`rest ++ done`) STARTED PASSING: at the
  exit auto-close's count0 gives `rest = []`, and then the swap IS the post
  (a completeness gain, not a soundness alarm; checked in a ZZ copy, the
  vacuity control still fails). Replaced by `rev done ++ rest` (Emiel "rev
  done ++ rest"), which fails in 0.83 s. SpikeNest's file is 1.44x its R1
  number (31.35 vs 21.80 s), but a stubbed-auto_close baseline (Emiel
  "Measure baseline") puts D4's share at +1.5 s on the slow control at line
  321 (7.84 -> 9.39 s; file 31.73 -> 32.68 s user): the rest of the gap is
  NOT D4's (stale R1 number, or D3). Montymul/Outer stay for P3.
- **Not built:** Montymul/Outer (P3). The heavy side was red until D6a
  (now GREEN, "D6a RESULT").

## D6a design (2026-11-11): Emiel "Angelic ghost list", "Only when self = Some"

The concrete mirror of D3 (`sexec_before`'s auto-open) and D4 (`auto_close`).

- **Why not a literal mirror:** `cexec_cfg_addr` (VerifierRel.v:371) has no
  syntactic heap, so it cannot recompute what auto-open/auto-close chose.
- **Concrete side:** where the symbolic side runs auto ghosts, the concrete
  side chooses ANGELICALLY a ghost list `gs : list Annot` and runs
  `cexec_ghosts gs` (VerifierRel.v:239). CHeapSpec's `angelic` ranges over
  RelVal only, so this needs a local `fun Φ h => ∃ gs, cexec_ghosts gs Φ h`.
  - before each instruction: in place of the auto-open part of `sexec_before`;
  - stop arm: `cauto_close self ;; pure apc`, the choice offered ONLY when
    `self = Some _` (top-level runs unchanged).
- **Refinement:** the emitted CLems carry only nat/Z/string arguments, i.e. a
  closed value, so the concrete angelic is instantiated with exactly the list
  the symbolic side emitted.
- **The opened list `os`** stays symbolic-only: the concrete side needs none.
  It holds terms persisted by `drop_dead`, so `dcarrier` (VerifierRel.v:1122)
  grows from 6 to 7 components.
- **Adequacy:** `sound_cexec_ghosts` already covers any list; the new
  existential is eliminated by taking its witness.
- Develop the refinement step in a ZZ probe first (cfgver-ghosts: pet
  cannot open VerifierRel.v).

## D6a RESULT (2026-11-11): heavy side GREEN

- **Shallow (`VerifierRel.v`):** `cauto_ghosts := fun Φ h => ∃ gs,
  cexec_ghosts gs Φ h`; `cexec_before ai := cexec_ghosts (ai_ghost_before
  ai) ;; cauto_ghosts`; `cauto_close self` = `cauto_ghosts` on `Some`,
  `pure tt` on `None`; stop arm `cauto_close self ;; pure apc`. Monotonicity
  instances for all three.
- **Refinement:** `rauto_open`, `rauto_close`, `rexec_before` (developed in
  `Example/ZZD6aRefineProbe.v`); the angelic `gs` is instantiated with the
  list the symbolic side computed. `os` joins the drop carrier
  (`dcarrier`/`dcarrier5`: 7 / 6 components, `OpenedC`, `wb_opened`,
  `zz_persist_opened_subst`); it enters the loop-carried `Factors` premise
  only through `factors_widen5` (one more `factors_pair_l`), so `dbundle3`
  is unchanged. `rexF0`/`rexFS`/`rexec_cfg_addr` quantify `os`; the stop case
  splits on `self` (`Some`: `rauto_close`, then the old tail at the
  persisted pc).
- **Adequacy (`Adequacy.v`):** `sound_cauto_ghosts` (take the witness),
  `sound_cexec_before`, `sound_cauto_close`; used at the before-step and in
  the stop arm of `sound_exec_cfg_addr_myWP2`. Gotcha: their `Φ`/`h` are
  inferable from the hypothesis and so implicit; call them with `@`.
- **Builds (make, -j1):** VerifierRel 113 s user / 7.6 GB; Adequacy 59 s /
  7.5 GB; TablesRel → Validity → GenCompose → EndToEnd → CountdownRec(Result)
  127 s / 7.5 GB; GenProg → MuladdParamLoopN → RsaSpikeSub(Result) 69 s /
  7.4 GB. All green first time except one arity slip in Adequacy.
- **Not re-checked:** the other Result files (merge gate), the Montymul
  family (P3).

## P3 census: O5 checked (2026-11-11, read-only)

Emiel: "Read-only check first"; then "Try a restructure" (memmove (b)),
"Mixed contract" (montymul d), "Full suffix contract" (ccopy).

"New form" = the contract states only the unprocessed SUFFIX (split
fixed/entry), auto-open takes the cursor cell, auto-close folds it back
onto the callee's returned suffix. `fold_into` (Verifier.v) matches width,
stride AND TAG; `chunk_arrv_at` matches width and a SYNTACTIC base (after
peval), any stride.

| loop | sequential | new form | notes |
|---|---|---|---|
| Memcpy `ml` (+`mf`) | yes | fits | = ZZAutoOpen's copy loop; `mf` glue (empty_at, join, count0, empty_elim) goes |
| Memset `msl` (+`mfs`) | yes | fits | RISK: post `secLeak ds`; after the fold the consume needs `secLeak (b :: ds)` |
| Memmove (a) `mvl` (+`mvf`) | yes, stride -1 after the entry flip | fits | RISK: cursor `p + a3` (a3 = -1 in a register) vs base `clem_off p (-1)`, syntactic after peval |
| Memmove (b) `mwl` | NO: FIFO window | not as is | written cell opened from `tg`, belongs to `td` (tag mismatch, no fold); source read is `take_last`. Emiel: try a restructure (probe) |
| Ccopy `ccl` (+`ccf`) | yes | fits | header split stays, over entry phase k = 0..4. Emiel: FULL suffix contract (drop `cc_sd`, add_lasts, takes) |
| LoopN I/K/M, RsaSpikeSub; callers Tail, SpikeSub, SpikeNest | yes, lockstep | fits (tag in = tag out) | drops `VM = rev dM ++ rM` and callers' empty/flip/join/drop. RISK: `End - 4c + off` must match the register value syntactically (written takes match angelically today) |
| D0, CSL1 | yes | fits | small |
| Montymul mmq/mmt `y`, `m` | yes, read-only | fits | 4-unrolled `-4/0/4/8(s8)`: same syntactic-offset RISK |
| Montymul mmq/mmt `d` | NO: in-place shift through a 1-word window | mixed | Emiel "Mixed contract": `d` keeps its window ghosts; `dd` becomes an ENTRY parameter threaded through pre/post (no fold after the call). No executor change |
| Outer `mmb` | n/a: fixed positions / computed indices | explicit (O3) | `rv_chain` exists only for the inner loops' VY/VM done/rest split: goes with y/m |

Shared risk first: auto-open's syntactic base match vs today's angelic
match. Probe it on ONE LoopN instance before any rewrite.

## LoopN syntactic-match probe (2026-11-11): GREEN, but 1.6x slower

Emiel: go-ahead for the probe. `Example/Muladd/ZZLoopNAutoOpen.v`
(untracked): LoopI's contract UNCHANGED (old done-array form), annotation
with the two written `take_first`s before instruction 0 DROPPED, the
`add_first`s after the store kept.

- `valid_in_auto` PASSES. With no cell and no written take, the loads of m
  (A7, instr 0) and x (A1, instr 7) can only go through auto-open, so
  `peval (ln_back e n 0 + sext 0)` (register) and `peval (ln_back e n 0)`
  (arrv base) agree syntactically. The census RISK "`End - 4c + off` must
  match the register value" does not bite on LoopN (both sides are the same
  `ln_back` term; offset 0).
- Control (no ghosts at all) FAILS (5.20 s): the probe is not vacuous.
- Cost, one file run: auto 12.35 s + Qed 3.55 s; written takes 7.69 s
  (Qed < 3.5 s). About 1.6x, the opposite of RsaCcopy (no_take 5.36 s vs
  7.7 s). Not diagnosed: candidates are the later x take (instr 7 instead of
  before instr 0) and auto-open's per-instruction heap scan.
- **RETRACTED (2026-11-11): no cost difference.** The three VCs shared one
  `coqc` process, auto first (rocq-timeout-triage 1c). Re-measured one VC
  per process (`ZZLoopNTimeAuto.v` / `ZZLoopNTimeWritten.v`, untracked;
  `vm_compute` / rest of `solve_mb_vc` / `Qed`, user s, two runs each):
  written 7.36, 7.62 / 4.78, 4.81 / 3.49, 3.51; auto 7.30, 7.47 / 4.83, 5.31
  / 3.48, 3.44; file 22.5-23.1 s and 5.0 GB both. Written ALONE costs
  12.1 s (the old auto number); the old 7.69 s was written running SECOND
  in a warmed process. Neither candidate (late x take, heap scan) costs
  anything measurable on LoopI.
- Not tested: offsets other than 0 (montymul's `-4/0/4/8(s8)`), the P3
  suffix form with auto-close's fold.

## P3 RESULT (2026-11-11, in progress; Emiel: "Just continue with P3 from here")

- **RsaMemcpy: DONE, GREEN.** `mlBlk` is split fixed `[q; e; f]` / entry
  `[p; r; c; rest; drest]`; the pre states the two suffixes and `c ≠ 0`
  (do-while: the guard is memcpy's `beqz`), the post the source suffix
  unchanged and the destination suffix holding `rest`. ZERO ghosts in the
  loop and in `mf` (seeds, `count0`/`join`/`empty_elim` glue and the
  `mc_sd` tag deleted). The do-while's last trip (`c - 1 = 0`, not a
  literal count) did NOT need a count0: it passed as is. On `mf`'s n = 0
  path auto-close's group-1 `count0` empties both (distinct tags) arrays.
  Controls (in the file, all FAIL): (c1) destination keeps `drest`; (c2)
  source claimed `drest`; (c3) no `c ≠ 0`. `make`: ml 0.57 s, mf 0.14 s,
  mcf 0.06 s; file 17.01 s user (14.77 at D3, +3 control VCs), 4.72 GB.
- **RsaMemset: DONE, GREEN.** `mslBlk` fixed `[q; f; v]` (v, the fill
  value in A1, is never written) / entry `[r; c; drest]`; post
  `∃ ds. arrv td r c f ds ∗ secLeak ds ∗ A1 ↦ v`. ZERO ghosts in the loop
  and in `mfs` (`empty_at` seed, `empty_elim` exit, the done-array
  `msl_state` deleted). The feared census risk did NOT bite: after the fold
  the consume's `secLeak (b :: ds)` splits, b being `bvtake 8 v`, public.
  Controls (all FAIL): (c1) no `secLeak v` -- residual exactly
  `secLeak (bvtake 8 v)`; rocq-mcp reports `Timeout!` (its per-command cap,
  `rv_leaf`'s `bv_lin` slow to fail), `coqc` fails it in finite time; (c2)
  no `c ≠ 0`; the old section-3 loop control (pre-P3 form) is replaced by
  (c1). `make`: msl 0.42 s, mfs 0.11 s, msf 0.05 s; file 14.35 s user
  (14.60 at D4), 4.70 GB.
- **RsaMemmove (a): DONE, GREEN.** `mvlBlk` is memcpy's at stride −1:
  fixed `[q; E; F]` / entry `[p; r; c; rest; drest]`, the arrays based at
  `t_dec p`, `t_dec r` (cursors one above the cell). The census RISK
  (cursor `p + a3`, a3 = −1 in a register, vs base `clem_off p (-1)`) did
  NOT bite: auto-open and auto-close both matched after peval. `mvf` keeps
  only the two entry flips and the two exit flip-backs; seeds,
  `count0`/`join`/`empty_elim` glue and the `mv_sd` tag deleted. Controls:
  loop (c2) no `c ≠ 0` FAILS (0.5 s); the loop-level "destination keeps
  drest" control is NOT kept: its residual `x.1 = x` sends `rv_leaf`'s
  `exfalso; bv_lin` after the mod-2^32 cursor bounds and pet died at
  7.6 GB; section 3's function-level "memmove really copies" control
  states the same and fails in 1.3 s. `make`: mvl 0.57 s, mvf 1.80 s, mmf
  0.07 s (mwl/mwf unchanged); file 19.51 s user (20.17 at D4), 4.77 GB.
- **RsaMemmove (b) `mwl`: LEFT AS IS** (Emiel: "Leave mwl as is"; nothing
  built, no probe). It stays in the `selfBlk` invariant form (window
  ghosts `take_last`/`add_last`/`take_first`; `mwf` keeps `empty_at`,
  `flip`, `empty_elim`), so those CLems keep a user through P4. Why the
  suffix form does not fit as is (worked on paper):
  - With the window `tg` and the destination `td` as two arrays, the
    recursive trip needs a CROSS-TAG fold (the cell at p+3 is opened from
    `tg`, the callee's array at p+2 is `td`). The LAST trip also needs auto-close
    to CREATE `td` from a bare cell (no `td` array exists yet). That is
    two `auto_close` extensions (Emiel first chose "Extend auto-close",
    then, once told it meant two, "Leave mwl as is").
  - The no-executor-change alternative, which was NOT taken: tag the window
    `td`, so window and destination form ONE `td` array (stride −1, c+4
    bytes from p+3 down). Every trip then folds with today's auto-close
    and one written `add_last`. The cost is two retag `join`s in the
    `mwf` glue: M→`td` at entry, and at exit flip, `split 4`, then the
    low 4 bytes→`tg`, an angelic match between two same-shape `td` halves.
  Next: RsaCcopy (full suffix contract).
- **RsaCcopy loop: suffix form GREEN, committed 222fd786 (2026-11-12).**
  `cclF` (q,S,E,F,M,h0..h3,sl,dl) fixed, `cclE` (p,r,c,srest,drest) entry;
  `ccl_pre` a 5-way `asn.or` (limb disjunct first), `secLeakvar "S"`, bound
  `c <u 0x80000005`; `ccf_seeds`/`ccf_glue` deleted, `ccf_annot` puts
  `Some (cclBlk ts td)` at index 3. COST: 64.45 s user / 5.94 GB vs the old
  31.3 s / 5.18 GB (`valid_ccl_loop` solve 23.2 vs 10.0 s, the `Fail`
  control 14.1 vs 2.2 s). Not wrong disjuncts: census 0 errors, all guards
  decided; the cost is `lia` in the leaves on 9 surviving bv asserts.
  Fix in progress: PLAN-bv-arith-solver "REVISION 2026-11-12: M1-M4"
  (Emiel: "Fix it ... Solver-side", "M1-M4").
  Still to do for ccopy after M1-M4: loop negative controls (template
  RsaMemcpy c1-c3); check `RsaCcopyGate.v`; a split-block wrapper in
  `GenCompose.v` and rewire `RsaCcopyGateResult.v` (report first, ask before
  big builds); the cfgver-arrays `empty_at` bullet ("RsaCcopy.v until
  PLAN-arrv-auto P3 migrates it").
- **RsaCcopy DONE (2026-11-12): controls, Gate, GateResult all GREEN.**
  - Controls in `RsaCcopy.v` (each FAILS, ~7 s): (c1) destination keeps its
    old limbs (`ccl_dkeep`), (c2) source claimed to hold the destination's
    old value, (c3) no `c <> 0` (`ccl_pre_g false`). New knobs:
    `ccl_pre_g nz`, `ccl_post_g sv dlimb`, `ccl_blk_with pre post`.
    rocq-mcp's pet OOMed (>7.6 GB) on (c3) after a GenCompose session in the
    same pet; under coqc alone each control is 4.8 GB, ~8 s. Check slow
    controls with coqc, not pet.
  - `RsaCcopyGate.v` unchanged, green as is.
  - `GenCompose.v` (Emiel: option 1, "generalise, keep the selfBlk lemmas as
    corollaries"): `blkValid_of_loop_blk` (any split block; premises as the
    old lemma plus `Hfix`), `blkValid_of_loop_contract` now its corollary
    (same statement); `blkValid_of_seg_at_blk`, `blkValid_of_loop_seg_blk`
    for a generated split block.
  - `RsaCcopyGateResult.v`: step 1 `ccl_loop_valid : blkValid (cclBlk ..)`
    via `blkValid_of_loop_seg_blk`. TRAP: over `cclF ▻▻ cclE`, `Hba` is no
    longer `fun v iota => eq_refl` (the lookup through an abstract iota is
    stuck); `env.destroy iota; reflexivity`. `Hfix`: `unfold cclF, cclE in *`
    first, else `env.destroy` does nothing. Step 2 has no glue/seeds;
    `liftV` removed.
  - Docs: CFGVer/CLAUDE.md GenCompose row, cfgver-loop-vc "Wrappers",
    cfgver-arrays `empty_at` bullet (ccopy migrated).
  - Other users of GenCompose/EndToEnd/GenProg (Muladd/CheckScalar/Spike
    Results) were NOT rebuilt: the changed lemma kept its statement, so they
    are only stale `.vo`s (merge gate).
- Deferred to P4 docs (a `Verifier.v` comment edit rebuilds the light
  chain): `Verifier.v` ~1188 ("RsaMemcpy leave those to their posts") and
  ~1320 (the D4 incident, now the pre-P3 form).
- **LoopN: DONE, GREEN** (2026-11-12; Emiel: template "In place",
  SpikeNest "Include it now").
  - `MuladdParamLoopN.v` rewritten IN PLACE to the suffix form. `lnBlk` is
    fixed `lnF = [q; eM; eX]` / entry `lnE = [n; rM; rX]`; `LoopN` lost
    `ln_tdm`/`ln_tdx` and the done-array/`VM` machinery (`ln_inv`,
    `ln_state`, `ln_mval`, `ln_store`). The pre states both suffixes at
    `eX − 4n`/`eM − 4n` with `n ≠ 0 ∗ n <u 2^30`. The post keeps m's
    suffix `rM` and gives x `∃ xs`. `ln_annot` = the bare instructions:
    no ghosts.
  - LoopI/K/M: zero ghosts. LoopI keeps controls c1–c3, all FAIL.
  - `MuladdParamTail.v`: `hand_over` and the seeds deleted,
    `tail_before i := nil`, `build_i` down to its 5 `add_first`/`add_last`.
    K and M read I's arrays under I's tags, so no hand-over is needed.
  - `RsaSpikeSub.v`: `lnSub := MkLoopN A0 A4 A1 false sub_loop_instrs 56 20
    "vb" "va"`. `sub_seeds`/`sub_hand_back` deleted; no ghosts around the
    loop.
  - `RsaSpikeNest.v`: the hand-written lockstep loops moved to the split
    suffix form (inner `inBlk` takes the outer suffix whole, outer `outBlk`,
    the function `fn_annot_with` with no ghosts). `t_xval`/`t_addz`/`cl`
    deleted. Controls (1) secbound, (2) dpub false FAILS / xupub passes,
    (3) d claimed unchanged, (4) outer with no block: all as intended. (4)
    fails by `Timeout!`, which `Fail` catches.
  - Heavy side: `MuladdParamResult.in/kn/mt_valid`,
    `RsaSpikeSubResult.sub_loop_valid`, `RsaSpikeNestValid.in/out_loop_valid`
    are on `blkValid_of_loop_seg_blk`, using RsaCcopyGateResult's `Hba`/`Hfix`
    pattern (`unfold lnF, lnE in *`).
  - Cost: LoopI's VC 4.97 s (was ~12 s); MuladdParamTailVC peak 7.2 → 5.58 GB.
  - Docs: cfgver-arrays "Tags" + "Loops over arrays" (now the suffix form;
    the pre-P3 done-array form points at `git show 59f4e8d3:…RsaSpikeSub.v`),
    cfgver-loop-vc status banner + migration pointer. Deferred to P4: the
    cfgver-arrays `description:` still says "done-array seeds, tracking a
    read-only array's value" (a description edit goes through
    skill-routing-maintenance).

## Real phases (after GO; each needs Emiel's go-ahead)

- **P1** Settle D5 (one rule or two) on measurements: run LoopI and one RSA
  loop under the self-call mode as is.
- **P2** Soundness D6(a)-(c); heavy branch builds again; one Result file.
- **P3** Migrate: LoopN template and users, RsaMemcpy/Memset/Memmove,
  RsaCcopy, RsaMontymul / RsaMontymulOuter (delete `rv_chain`).
- **P4** Delete the CLems that lost their users and their soundness
  (verbatim to `.claude/archive/`); docs (cfgver-contracts "Arrays" and the
  LOOP section, cfgver-executor, PLAN-loop-rule pointer, TODOS A/B); merge
  gate into KatamaranRel.

## Open issues

- **O1** D5: one rule or two (above).
- **O2 The exit after the self-call.** `sexec_block` resumes at
  `subst ex ι'`; `is_exit` is syntactic. The exit depends only on the base,
  which the consume of `Pre(ι')` should unify with `ι`'s; the spike checks
  it. Fallback: stop directly after producing `Post(ι')`, with the pc
  equation as an obligation.
- **O3 Random access** (a header word `a[n-1]`, montymul's `d[len]`):
  outside D3's suffix-head match. Stays with today's split CLems; draft
  v1's index-from-address (A2) is the fallback if it turns out common.
- **O4 N2's fold is a heuristic**: always sound (`add_first` is a lemma),
  but folding an adjacent cell that belongs elsewhere could make a post
  fail to match (completeness only). Restricting N2 to cells D3 opened in
  this run is the fix if it bites.
- **O5 (CHECKED 2026-11-11, "P3 census") Which RSA loops are sequential.** Assumed (memcpy family, ccopy,
  montymul inner loops), NOT checked per loop; check before P3.

## Dropped (draft v1, 2026-11-09)

Mechanism A2: index `i` from `peval (p - a)` divided by the stride, new
binops `bvnth`/`bvupdate` in `theories/Syntax/BinOps.v`, peval rules for
`nth`/`update`, arrv with an excluded-index set `xs`. Dropped because the
non-tail self-call makes every sequential access a suffix-HEAD access, and
copy relations need no take/drop. Kept as O3's fallback.

## Timing log

| date | phase | wall | notes |
|---|---|---|---|
| 2026-11-09 | R1 light | 42.25 s (29.46 s user, 4.73 GB) | make Contracts.vo (Verifier + Tables + Contracts rebuilt) |
| 2026-11-09 | R1 light | 59.71 s (41.53 s user, 4.71 GB) | make Example/CountdownRec.vo (GenContract, GenSegment, Prelude, CountdownComposed, CountdownRec): valid_cd_rec GREEN under the self-call rule |
| 2026-11-09 | R1 sentinels | user: CSL2 14.17, LoopI 22.51, Cmovznz4 14.99, RsaCcopy 26.97 s | all within baseline (14.3 / 24.2 / 15.1 / 27.1); CSL1 13.64, LoopN 7.55 s; RsaCcopy Fail control still fails |
| 2026-11-09 | R1 light rest | user s: Memcpy 14.07, Memset 13.93, Memmove 19.58, SpikeSub 24.52, SpikeSub2 25.74, SpikeSb 13.61, SpikeArrv 15.26, SpikeNest 21.80, LoopD 12.46, D0 13.98, DAng 8.09, G 22.33, K 18.13, M 18.04, Tail 7.78, TailVC 117.21 (7.2 GB) | all 19 migrated light files GREEN (Fail controls still fail); RsaMontymul mmt 15.1 s (15.0), mmq 277.8 s (298.1 baseline), 9.66 GB; Outer valid_mmb 85.3 s (88.5), 6.44 GB |
| 2026-11-10 | R2 heavy | user: Adequacy 59.57 s (7.53 GB), GenCompose 40.78 s (7.44 GB), EndToEnd 44.13 s (7.49 GB), CountdownRecResult 20.80 s | all GREEN, no Admitted |
| 2026-11-10 | R2 users | 265.3 s wall, 193.7 s user, 7.44 GB peak | `make -j1 …vok` of MuladdParamResult, CheckScalarParamResult, RsaSpikeSubResult, RsaSpikeSub2Result, RsaCcopyGateResult, RsaSpikeNestValid, deps (GenProg, MuladdParam(VC), CheckScalarParam(Instrs/VC), RsaCcopyGate) as `-vos`: all GREEN. First timing of phase-check's vos+vok route |
| 2026-11-10 | D3 light | user: Verifier 15.15, Tables 8.08, Contracts 8.34, GenContract 8.05, Prelude 7.46, GenSegment 11.90, MuladdParamClose 14.10 s | 4.73 GB peak |
| 2026-11-10 | D3 sentinels (hardened) | user: LoopN 7.88, LoopI 24.15, CSL1 13.85, CSL2 14.29, Cmovznz4 15.10, RsaCcopy 31.35, RsaMemcpy 14.77 s | all GREEN, RsaCcopy Fail control still fails; ZZAutoOpen 14.37 s user (valid_ac_plain 0.79 s) |
| 2026-11-10 | D4 light chain | 97.03 s wall, 69.76 s user, 4.73 GB | make RsaMemcpy.vo (light chain + Memcpy): valid_ml_loop 0.23 s (0.22); blanket count0 had made it FAIL in 8.5 s |
| 2026-11-10 | D4 sentinels | user: CSL1+CSL2 28.16 (proofs 6.2 / 6.4 s), LoopN 7.79, LoopI 23.11, Cmovznz4 15.12, RsaCcopy 31.34 (ccl 10.2, ccf 3.1), CountdownRec 14.96 s | all GREEN; ZZAutoOpen 17.19 s user, valid_ac_copy 0.26 s |
| 2026-11-10 | D4 RSA light rest | user s: Memset 14.60 (13.93), Memmove 20.17 (19.58), SpikeSub 24.47 (24.52), SpikeSub2 25.90 (25.74), SpikeSb 13.89 (13.61), SpikeArrv 16.38 (15.26, after the control fix), SpikeNest 31.35 (21.80) | all GREEN; SpikeArrv control replaced (D4 RESULT) |
| 2026-11-10 | D4 SpikeNest baseline | user: file 32.68 s with D4 / 31.73 s with auto_close stubbed to []; control l.321 9.39 / 7.84 s | D4 costs ~1.5 s there; the 1.44x vs R1 is mostly not D4 |
| 2026-11-11 | LoopN probe re-measure | user: written vm 7.36/7.62, rest 4.78/4.81, Qed 3.49/3.51; auto vm 7.30/7.47, rest 4.83/5.31, Qed 3.48/3.44 | one VC per coqc; 5.0 GB both; the 1.6x (shared process) retracted |
| 2026-11-12 | heavy chain after Solver M1-M4 | 907 s wall, 811 s user, 8.05 GB peak | `make -j1` Adequacy.vo + Validity.vo (BinaryResources .. Validity), watchdog, no kills |
| 2026-11-12 | P3 ccopy finish | user: RsaCcopy 50.72 (valid_ccl_loop 5.30, controls 7.13/6.70/7.28), RsaCcopyGate 34.28 (valid_cg 12.88), GenCompose 25.95, EndToEnd 40.88, GenProg 18.51, RsaCcopyGateResult 22.35 s | all GREEN; peaks 5.49 / 5.38 / 7.44 / 7.49 / 7.44 / 7.44 GB; RsaCcopy was 30.3 s without the three controls |
| 2026-11-12 | P3 LoopN light | user: LoopI 39.04 (with c1-c3), LoopK 16.70, LoopM 15.41, Tail 38.17, TailVC 119.38 (valid_tail 79.0), RsaSpikeSub 21.28, RsaSpikeNest 20.10 s | all GREEN, controls fail as intended; TailVC peak 5.58 GB (was 7.2), others 4.7-5.0 GB |
| 2026-11-12 | P3 LoopN heavy | user: RsaSpikeSubResult 20.27, RsaSpikeSub2Result 49.77, RsaSpikeNestValid 18.87, MuladdParamResult 23.33 s; deps LoopD 13.07, LoopDAng 8.43, MuladdParam 27.42, MuladdParamVC 305.55 s (9.38 GB, its first full check since R1) | all GREEN; Result peaks 7.44 GB |
