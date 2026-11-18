# PLAN-rsa — BearSSL RSA private-key operation (`br_rsa_i31_private`), noninterferent

## HANDOFF (2026-11-18, 23:15) — 5e SHELVED (Emiel) for a large-scale refactor; `valid_pc`'s Qed blows memory

Branch `issue/rsa-muladd`, merge into `KatamaranRel` still Emiel's call.
Everything is under §4 Phase 5 "5e SHELVED". `Example/Rsa/RsaPrecomp.v`
is committed but deliberately NOT in `_CoqProject`: its tactic part is
green (454 s), its `Qed` went past 40 GB (13.3 GB RSS + 32 GB swap) and
was killed, cause undiagnosed. **Do not put it back in the build** until
that is fixed; any `make`/gate run would hit the Qed.

**Resume with:** the `abstract` probe (5e SHELVED, "NEXT STEP"), with an
RSS watchdog. Then the 4 negative controls (never ran), then the 5e
RESULT and log row (the shelving row in §5 has the timing so far). Before
resuming, check the file still elaborates after the refactor (names it
uses are listed at the end of "5e SHELVED").

Still waiting on Emiel, unchanged: the heavy halves of 5c/5d (stale `.vo`
chain). Uncommitted, deliberately: the ZZ probes (incl. ZZPrecomp*.v),
PLAN-cleanup*, PLAN-triple-shape, tools/reach.py.

## HANDOFF (2026-11-18, 11:35) — 5d DONE (the squaring loop, D18, light half; `515e3577`); 5e is next

Branch `issue/rsa-muladd`, merge into `KatamaranRel` still Emiel's call.
5d's result is under §4 Phase 5 "5d RESULT": `Example/Rsa/RsaSquare.v`
(light, in `_CoqProject` after `RsaLookup.v`): `valid_sq` + 3 negative
controls, `-vok` green (deps `.vos`), no admits, no shared proof change.
D19 is superseded: neither `t_mw h <u 2^30` nor `t_mw h ≠ 0` is a fact;
the solver derives both.

**Build change (Emiel's call):** `valid_sq`'s Qed overflowed the default
8 MB stack (the instruction-word variable's UNARY width, 32·798 = 25536;
5d RESULT). Every `make -f Makefile.coq` build (and gate.sh's) now runs
coqc through `scripts/coqc-stack.sh` (64 MB stack), set as `COQC` in the
new repo-root `Makefile.coq.local`. **NOT covered: rocq-mcp's pet.** An
interactive Qed of a ≥ ~250-instruction segment VC would overflow there;
the pet process needs `ulimit -s 65536` where rocq-mcp is launched
(outside the repo). The real fix (chunked word variable) is a theories/
TODO after RSA. 5e–5g and the end theorem are all above the 8 MB limit.

**Not done, needs Emiel:** the heavy halves (5c's `RsaLookupValid.v`,
5d's `blkValid_of_spec sqSpec`) need the stale `.vo` chain (see the 5c
HANDOFF below); ask before building.

**NEXT: 5e** the precompute loop (`.LBB0_8`, the stock montymul block,
slot cuts). Light half first, as 5c/5d.

Uncommitted, deliberately: the 4 ZZ probes, PLAN-cleanup*,
PLAN-triple-shape, tools/reach.py.

## HANDOFF (2026-11-17, 15:50) — 5c DONE (the lookup, D16/D17, light half; `f739e502`); 5d is next

Branch `issue/rsa-muladd`, merge into `KatamaranRel` still Emiel's call.
5c's result is under §4 Phase 5 "5c RESULT": `Example/Rsa/RsaLookup.v`
(light, in `_CoqProject` after `RsaMontymulSqValid.v`): 4 loop VCs
(`valid_vl_loop`, `valid_ulb`, `valid_ulo`, `valid_es`) + 8 negative
controls, `-vok` green (deps `.vos`), no admits, no shared change.

**Not done, needs Emiel:** the heavy half (`RsaLookupValid.v`,
`blkValid_of_spec` for vlBlk/ulbBlk/uloBlk/esBlk). It needs REAL `.vo`s
of `RsaModpowLink`'s closure, which includes the RsaMontymul chain; all
of it is stale since dfc4afcb's `rv_leaf` change (`MuladdParamClose.v`).
A `make RsaLookup.vo` would rebuild RsaMemcpy … RsaMontymul → Outer → Fn
→ RsaFmont → RsaModpowLink (~10 GB peaks, tens of minutes): I stopped it
after `MuladdParamClose.vo` (24 s, 4.7 GB), `MuladdParamLoopN.vo`,
`RsaMemset.vo` were rebuilt. Ask before building; one build of the chain
serves 5b's, 5c's and 5d's heavy files together.

**NEXT: 5d** the squaring loop (`i < k`: 5b's square block + the memcpy
block, view change). Light half first (`-vok` route), as 5c.

Uncommitted, deliberately: the 3 older ZZ probes + `ZZMontymulSqDbg.v`
(5b's chain probe), PLAN-cleanup*, PLAN-triple-shape, tools/reach.py.

## HANDOFF (2026-11-17, 15:05) — 5b DONE (square montymul, D15; `dfc4afcb`); 5c is next

Branch `issue/rsa-muladd`, merge into `KatamaranRel` still Emiel's call.
5b's result is under §4 Phase 5 "5b RESULT": `Example/Rsa/RsaMontymulSq.v`
(light: `valid_msb`, `valid_mso`, `valid_fns`) and `RsaMontymulSqValid.v`
(heavy: `fns_valid : blkValid fnsBlk`), both `-vok` green, no admits; the
stock montymul files untouched.

**Shared change:** `rv_leaf` (`Example/Muladd/MuladdParamClose.v`) gained a
LAST arm `solve [congruence]` for value chains (Emiel's call); sentinels
under the watchdog all GREEN, no slowdown (LoopI 40.5 s, CSL2, RsaCcopy 51.8 s with its Fail controls still failing, RsaCcopyGateResult; §5 row). Documented in cfgver-solve-vc.

**Not built:** the `.vo` chain RsaMontymul → … → RsaMontymulSq →
RsaMontymulSqValid (~40 min, ~11 GB peaks; outside `Results.vo`, so the
gate never builds it). Only `-vok`-checked. Ask Emiel before building it;
5c/5d need at least `RsaMontymulSq.vo` + `RsaMontymulSqValid.vo` as real
`.vo`s once a heavy file Requires them.

**NEXT: 5c** the lookup (v-loop depth 3 + u-loop, slot cuts, D14).

Uncommitted, deliberately: the 3 older ZZ probes + `ZZMontymulSqDbg.v`
(5b's chain probe), PLAN-cleanup*, PLAN-triple-shape, tools/reach.py.

## HANDOFF (2026-11-17, 12:30) — 5a DONE (`57cc9773`, linked listing, `RsaModpowLink.v` green); 5b is next

Branch `issue/rsa-muladd`, merge into `KatamaranRel` still Emiel's call
(waiting on Emiel, not blocking 5b). GREEN-new: `RsaModpowLink.vo` (and a
rebuilt, previously stale `RsaMemcpy.vo`). No ZZ probe, no background job.
5a's result is under §4 Phase 5 "5a RESULT": `tools/bearssl/link_modpow.sh`
links modpow from per-caller copies (only `br_i31_sub` is duplicated, ×3),
and `Example/Rsa/RsaModpowLink.v` checks by eq_refl that every proved family
and leaf (`tm_instrs`, `ms_instrs`, `fn_instrs`, `memset_instrs`,
`fm_instrs`, `memcpy_instrs`, `ccopy_instrs`) sits verbatim at its `mp_at_*`
index of `mp_instrs`; modpow's own code is `mpo_instrs` (253).

**NEXT: 5b** the montymul SQUARE variant (D12) — riskiest, RsaMontymul
scale (~10 min, ~10 GB per heavy file; memory: compile cutoff 1.5×). Light
file + heavy validity file; it reuses the inner loops, new outer body /
outer loop / function VCs over one array for x = y. Statement design of
the square contract is a fork worth showing Emiel before the VCs.

Uncommitted, deliberately (unchanged): the 3 ZZ probes, PLAN-cleanup*,
PLAN-triple-shape, tools/reach.py.

## HANDOFF (2026-11-17, 12:15) — Phase 5 PLANNED (`4a424948`, D11–D14), 5a is next

Branch `issue/rsa-muladd` (Emiel: GATE 4 accepted, "continue on to phase
5"; NOT merged — the merge into `KatamaranRel` is still Emiel's call).
Phase 5's survey, decisions D11–D14 and steps 5a–5h are in §4 Phase 5.
In one line each: D11 link the modpow binary from per-caller COPIES of the
proved families (every Phase 3/4 block reused at its offset); D12 a square
variant of montymul's contract for `montymul(t1, x, x)`; D13 full domain
(∀ twlen, both win_len paths); D14 the window table is one flat secret
word array with cursor cuts.

**NEXT: 5a** the linked listing. Recipe precedent: how
`listings/linked/{to_monty,from_monty,muladd_small}_linked.*` were made
(harness `.s` in `tools/bearssl/spike/`, `asm_to_ast.py --objdump`); the
BearSSL source is NOT in the repo (re-clone, pin 7bea48e) and the
`build.sh` `.o`s must be regenerated. Then 5b (the riskiest).

The Phase 4 block below is reference for the files Phase 5 reuses. Its
"Uncommitted, deliberately" list still holds unchanged (the 3 ZZ probes,
PLAN-cleanup*, PLAN-triple-shape, tools/reach.py); the planning session
created no probe, no build, no background job. Nothing is GREEN-new: the
newest built files are 4f's `RsaFmont.vo` / `RsaFmontValid.vo`.

**Waiting on Emiel (not blocking 5a):** the merge of `issue/rsa-muladd`
into `KatamaranRel`.

## HANDOFF (2026-11-17, 11:40) — Phase 4 DONE: 4f `br_i31_from_monty` is a valid block (`RsaFmont.v`, `RsaFmontValid.v`, `8ff5d1a2`); GATE 4 met, awaiting Emiel's review

Branch `issue/rsa-muladd` (off `2c48ea93`). Phase 4's survey, D6–D10 and
steps are in §4 Phase 4; §5 has rows 4a, 4b, 4c (1)–(4), 4d, 4e, 4f and
GATE 4.

**GREEN (all built with make, -j1):**
- `Example/Rsa/RsaDivrem.v` (4a): `valid_drl_loop`, `valid_divrem`;
  `divremBlk` is the call-site block (out-cell public `o`).
- `Example/Rsa/RsaAdd.v` (4b): `valid_add_loop`, `valid_add`; `addBlk ta tb`.
- `Example/Rsa/RsaMuladd.v` (4c, 5.5 GB): the linked listing `ms_instrs`
  (function index = (addr-8)/4; divrem 171, memmove 221, add 235, sub 264),
  `valid_q_loop`, segments S (20) and T (134) plus T's negative control;
  vocabulary `ms_mlen`, `ms_mlen4`, `ms_limbs t p h V`, `ms_cell sp k`.
- `Example/Rsa/RsaMuladdM.v` (4c, 8.4 GB): segment M (30..79), local closer
  `solve_msM_vc` (clears the RelVals before rv_leaf).
- `Example/Rsa/RsaMuladdFn.v` (4c, 267 s / 9.56 GB): the function,
  `fnSpec`/`fnBlk`/`valid_fn` (stock `solve_mb_vc`, no ghosts). Blocks S 20,
  M 30, q-loop 105, T 134, divrem 171 (the jal at 85). NOTE: these names
  clash with `RsaMontymulFn`'s; a file importing both writes
  `RsaMuladdFn.fnBlk` (as RsaMuladdValid does).
- `Example/Rsa/RsaMuladdValid.v` (4c, heavy, 19.5 s / 7.46 GB): every block
  valid, ending in `ms_fn_valid : blkValid RsaMuladdFn.fnBlk`.

pet cannot open RsaMuladdFn.v (its RSS cap is 7656 MB): build it with one
`make` in the background plus the CPU/RSS watchdog.

**Open question for Emiel (not blocking):** `fn_pre` has the premise
`unsigned x + 8 <= maxAddr` (segment M's memmove needs s < s + 4 at
s = x + 4). D9 said callers need no extra premise; whether it can be derived
from the limbs' ownership instead is untested.

- `Example/Rsa/RsaMuladdReject.v` (4d, light, ~25 s): the unmodified
  listing `msu_instrs`; `reject_bne_s8_s3` / `valid_uq_pub` (q-step
  127..140) and `reject_beq_a4_a7` / `valid_ul_pub` (q-loop 141..165, head
  at the latch half). Residuals: §4 step 4d.

- `Example/Rsa/RsaTmont.v` (4e, light, 190 s user with its control /
  6.0 GB): the linked listing `tm_instrs` (function index = (addr-8)/4;
  muladd_small and its callees at 23, `skipn 23 tm_instrs = ms_instrs`),
  the do-while loop `tmlSpec`/`tmlBlk`/`valid_tm_loop` (function indices
  11..16; its code runs to the end of the listing; muladd_small a block at
  loop index 12; entry params c and VX), the function
  `tmSpec`/`tmBlk`/`valid_tm` (frame = 24 words below sp; domain
  0 < h < 2^16; muladd's `x + 8 <= maxAddr` premise passed on as
  `tm_x_range`), and the loop's negative control. No ghosts.
- `Example/Rsa/RsaTmontValid.v` (4e, heavy, 33 s / 7.5 GB):
  `tm_loop_valid`, `tm_fn_valid : blkValid tmBlk`.

pet cannot open RsaTmont.v either (it imports RsaMuladdFn): one `make`
under the watchdog.

- `Example/Rsa/RsaFmont.v` (4f, light, 107 s user / 6.5 GB): the linked
  listing `fmm_instrs` (harness 2 instrs; `fm_instrs := skipn 2`, function
  index = (addr-8)/4; br_i31_sub at 75, `fm_slice_sub`). FOUR VCs (the
  design talk said three; the rotated outer loop needs montymul's cut):
  inner loop `fmiSpec` (40..59, suffix form in montymul's vocabulary
  `mm_d`/`mm_bounds`), body `fmbSpec` (24..60, exit = the latch, inner at
  16; cuts x into done/window/rest and m at 1 by `split` on t2 = 1 BEFORE
  `beq n, 1`, so both paths reach the latch in one shape), loop `fmoSpec`
  (21..60, latch merge after the `sw`, body at 3), function `fmSpec`
  (`ExitRet "r"`, frame 5 cells below sp, blocks 21/24/75, no ghosts).
  m0i secret; domain 0 < h < 2^16. Controls: inner ×2, outer ×2.
- `Example/Rsa/RsaFmontValid.v` (4f, heavy, 14.8 s / 7.46 GB):
  `fm_inner_valid`, `fm_body_valid`, `fm_loop_valid`,
  `fm_fn_valid : blkValid fmBlk`.

**GATE 4 (§5 row "GATE 4"):** every Phase 4 function contract is valid
(divrem, add, muladd_small, sub, to_monty, from_monty), both rejections of
the unmodified muladd_small are recorded (4d), cost rows 4a–4f are in §5.

**NEXT:** (1) Emiel reviews GATE 4 (comprehension check before a merge,
memory `feedback_involve_in_planning`). (2) D8 lifts with Phase 4: merging
`issue/rsa-muladd` into `KatamaranRel` is Emiel's call (`branch-workflow`;
the RSA files lie outside Results.vo's closure, so the gate does not build
them — see `phase-check`). (3) Phase 5 `br_i31_modpow_opt`; read the
pre-Phase-5 note in §3 (x[0] public after the ccopy) first.

**Waiting on Emiel:** the GATE 4 review and the merge decision; the
open question above (muladd's `x + 8 <= maxAddr` premise, inherited by
to_monty as `tm_x_range`) is still untested.

**Uncommitted, deliberately (do not commit; do not delete without Emiel):**
`Example/Rsa/ZZArrvOfBytesAl.v`, `ZZMontymulFnEqs.v`, `ZZMontymulFnDbg.v`,
`plans/PLAN-triple-shape.md`, `plans/PLAN-cleanup.md`; `tools/reach.py`
(appeared 2026-11-16 22:59, NOT made by the 4e session — Emiel's or another
session's); `plans/PLAN-cleanup-2.md` (appeared during 4f, not made by
that session). The 4c probes (ZZMuladdMDbg/Path0/Path1/Whole,
ZZMuladdTCtl) were deleted after use; their numbers are in §5 4c (2).

## HANDOFF (2026-11-16, evening) — Phase 3 DONE: GATE 3 passed (`fn_valid : blkValid fnBlk`); Phase 4 is next

Branch `issue/rsa-montymul-fn`. Supersedes the "late" block below; its file
notes on `RsaMontymulFn.v` stay accurate.

**GREEN (committed `ae3c7611`):**
- `Example/Rsa/RsaMontymulCallees.v` (light, 22 s): the four callee VCs at
  montymul's tags, `valid_msl_loop_dd`, `valid_mfs_dd`, `valid_sub_loop_dd`,
  `valid_sub_dd`.
- `Example/Rsa/RsaMontymulValid.v` (heavy, 30 s / 7.45 GB): the blkValid
  chain, innermost first, ending in `fn_valid : blkValid fnBlk`.
  - Typed lists come from one helper, `withBlksV f l`. It re-tags each
    instruction of `l` with `f i`, built from `blkAt j b Hb` and `noBlk`.
    `_erase` and `_code` are both `reflexivity`.
  - It is reusable for any block-carrying annotation. `RsaSpikeNestValid`'s
    per-file `withBlkV` is the one-block case.
- GATE 3 cost row: §5, "Phase 3c (6)" and "GATE 3".

**NEXT: Phase 4** (Montgomery helpers + the rejection demo, §4). It has
design choices (re-cutting D/G/I/K/M/N with callees as blocks; which helper
first), so ask Emiel before writing a PLAN step. A montymul end theorem
(`blkValid` → noninterferent) was not asked for at GATE 3. It is a cheap
option if Emiel wants one: the `CountdownRecResult` pattern.

**Merge:** this branch is not merged into KatamaranRel. Ask Emiel
(branch-workflow).

**Uncommitted, deliberately (do not commit; do not delete without Emiel):**
`Example/Rsa/ZZArrvOfBytesAl.v`, `ZZMontymulFnEqs.v`, `ZZMontymulFnDbg.v`,
`plans/PLAN-triple-shape.md`. No background jobs are running.

## HANDOFF (2026-11-16, late) — 3c: the FUNCTION CONTRACT is GREEN; RsaMontymulValid.v is next (DONE, see above)

Branch `issue/rsa-montymul-fn`. Commit `e1213c32`. Supersedes the
"function is next" block below; that block's design notes stay accurate.

**GREEN (committed `e1213c32`).** `Example/Rsa/RsaMontymulFn.v`, in
`_CoqProject` after RsaMontymulOuter.v:
- `valid_fn : cfg_vc_loop (selfBlk fnRec) fn_annot`: solve_mb_vc 422 s, file
  10.5 min wall, 10.6 GB peak (coqc direct, -j1).
- Instructions: the linked listing copied inline (`mmf_instrs`), and
  `fn_instrs = skipn 2`. The slices are tied by `eq_refl` to `mmo_instrs`
  (index 48), `memset_instrs` (230) and `sub_instrs` (237).
- Ghosts (`fn_ghosts`):
  - 28 `to_bytes "dd"`;
  - 29 `of_bytes_al "dd"`, `add_first 4 4 "dd"`, `empty_at "xv" "xd"`,
    `flip 4 4 "xd"`;
  - 203 `flip 4 (-4) "xd"`, `join "xd" "xv" "xv"`;
  - 206 `take_first "dd"`.
- Blocks (`fn_block`): 48 `mmoBlk`, 53 `mmbBlk` (entered from the `j` at
  47), 230 `mfsBlk "dd"`, 237 `subBlk "dd" "mv"`.
- Contract: x, y, m and d in br_i31_sub's spelling (`fn_limbs`). The
  post's d is `sub_mem_out "dd" "mv"` (header h, any limbs). s0..s11, sp
  and ra are pinned. The frame is 16 secret `DCell`s below sp.
- Lint `fn_lint` is green.
- The one fix found: `fn_pre` needs `asn_in_range_at m`. m[0] is loaded
  through the bare pointer at indices 15 and 204. Without it, exactly one
  leaf failed; I found it with probe `ZZMontymulFnDbg.v`, mb_search with a
  printing leaf arm. That probe is a reusable recipe for a failing
  solve_mb_vc; keep it until Emiel decides.
- No `Fail` controls for the 7-minute VC: the observed in_range failure is
  recorded in a comment. The ghost steps have controls in
  `ZZMontymulFnEqs.v` (probes A–H2, all green, each with a failing
  control).

**NEXT: `Example/Rsa/RsaMontymulValid.v`** (heavy; pattern
`RsaSpikeNestValid.v` + `RsaSpikeSubResult.v`).
1. The callee VCs at montymul's tags, in this file or a light companion:
   - `cfg_vc_loop (mslBlk "dd") msl_annot`;
   - `cfg_vc_loop (selfBlk (mfsRec "dd")) (mfs_annot "dd")`;
   - `cfg_vc_loop (lnBlk (lnSub "dd" "mv") (@sub_scratch)) (ln_annot (lnSub "dd" "mv"))`;
   - `cfg_vc_loop (selfBlk (subRec "dd" "mv")) (sub_annot "dd" "mv")`.
   
   At "dv" / ("va","vb") these take 13 s and ~20 s.
2. Then the blkValid chain:
   - mmt and mmq (`valid_mmt_loop`, `valid_mmq_loop`, RsaMontymul.v);
   - mmb, with those two inside at its indices 16 and 122;
   - mmo, with mmb inside at its index 5;
   - memset (msl inside at 2);
   - sub (via `sub_valid_g "dd" "mv"`);
   - fn, with blocks at 48, 53, 230 and 237.

   Each list is a `withBlkV`-style typed annotation, plus `_erase` and
   `_code` lemmas.
3. GATE 3: a cost per VC in §5. RsaMontymul.vo (577 s / 10.2 GB) and
   RsaMontymulFn.vo (10.5 min / 10.6 GB) are already built; do NOT rebuild
   them for the Valid file.

**Uncommitted, deliberately (do not commit; do not delete without Emiel):**
- `Example/Rsa/ZZArrvOfBytesAl.v`;
- `Example/Rsa/ZZMontymulFnEqs.v`;
- `Example/Rsa/ZZMontymulFnDbg.v`;
- `plans/PLAN-triple-shape.md`.

No background jobs are running.

## HANDOFF (2026-11-16) — 3c FUNCTION HALF: blocker resolved by `clem_arrv_of_bytes_al`; the function is next

Supersedes the "PAUSED 2026-11-05" banner and the status line below: O5 and
PLAN-arrv-auto are DONE and merged (KatamaranRel `d6deaac0`). Branch
`issue/rsa-montymul-fn`.

**GREEN (committed).**
- `c0dbfeb4`: outer loop `mmoRec` latch fix (beq imm 600→604, exit 616→620);
  RsaMontymulOuter 118 s / 6.1 GB.
- `8413d8ae`:
  - `br_i31_sub` is TAG-PARAMETRIC (`subSpec ta tb`, `subBlk ta tb`, generic
    chain `sub_valid_g ta tb Hloop Hsub` in RsaSpikeSubResult.v); its VCs are
    proven at ("va","vb"), and montymul needs them at ("dd","mv").
  - `rw_land_negpow` closer (`x & -2^k`) in MuladdParamClose.v.
  - Phase check: LoopN, Sub, Sub2, SubResult, Sub2Result, LoopI, CSL1, CSL2,
    RsaCcopy, RsaMemset, RsaMontymul and RsaMontymulOuter were all rebuilt
    full. Make exited 0, there was no watchdog kill, and all negative
    controls still fail. Timings are in §5.

**BLOCKER (Emiel's decision, 2026-11-16).** The function's memset round trip
cannot be stated with existing machinery.
- Prologue: `a2 := ((h+31) >> 3) & -4` and `jal memset`, with `mfsBlk td`.
- `mfs_pre` lists `A2 ↦ᵣ n` before the array chunk, so the block's `n` is
  pinned to A2's TERM `land (shiftr (h+31) 3) -4`.
- `mfs_post`'s byte count is that land term. `clem_arrv_of_bytes` /
  `of_bytes_any` MATCH the count syntactically as `4 *ᵇ k` (PLAN-arrv D7),
  so the bytes cannot go back to words.
- The issue is SPELLING DEPENDENCE, not consume order (the scheduler fixed
  when pure atoms run, not which chunk pins an evar).

Rejected alternatives:
- a CLem reading k from a REGISTER. Emiel: "we don't want to affect the
  real program with our proving shenanigans. It would have to be a ghost
  register or something like that";
- reordering `mfs_pre` to fit the system. Emiel: make the system deal with
  natural pre/posts, not the reverse;
- a peval rewrite of `land (shiftr …) -4` into `4 * …`. It is
  program-specific spelling.

~~**Chosen: "Ghost-variable machinery".**~~ First chosen, then dropped once
it was costed (est. 1–2 weeks: annotation syntax, executor, refinement,
soundness).

**RESOLVED (Emiel, 2026-11-16: "Go with the cheap of_bytes CLem").** The
new CLem `clem_arrv_of_bytes_al t` (Verifier.v, appended after
`of_bytes_any`) is
`arrv 1 1 t a c e vs ∗ ⌜c & 3 = 0⌝ ⊢ ∃ v, arrv 4 4 t a (c >> 2) e v ∗ ⌜vs = regroup v⌝`.
- The count is ANY 4-aligned term, with no syntactic `4 *ᵇ k`, and no
  `<u 2^30` premise (c >> 2 < 2^30 by construction).
- Soundness: `clem_arrv_of_bytes_al_sound` in SpecIris (helpers `al_count`,
  `al_bound`, `al_shiftr2_bin`). Its body and of_bytes_any's share the new
  `interp_arrv_of_bytes_ex`, so of_bytes_any_sound is shorter, with an
  unchanged statement.
- Downstream, the word count `(land (shiftr (h+31) 3) -4) >> 2` must meet
  mmb's n `(h+31) >> 5` through the closer (`rw_land_negpow`, with the
  MuladdParamClose.v:229 Example as precedent).
- CONFIRMED by probe `Example/Rsa/ZZArrvOfBytesAl.v` (uncommitted): with
  memset's real count `((h+31)>>3) & -4`, `h <u 65536`, one NOP and the
  ghost, the post at mmb's n `(h+31)>>5` closes under `solve_mb_vc` in
  2.9 s. Both the count equation and `c & 3 = 0` are handled by the existing
  closer. Controls: no ghost FAILS; unaligned count `(h+31)>>3` FAILS.
- Phase check green (§5 row "3c (3)"); committed `4fab91db`.

**Function design notes (for when it resumes)**, function-relative indices:
- `.LBB0_2` = 48, `.LBB0_3` = 53, memset call = 230, sub calls 237 + the
  tail.
- Linked listing (montymul + memset + sub linked, 268 instrs): saved as
  `tools/bearssl/listings/linked/montymul_memset_sub.{dis,v}` (objdump +
  asm_to_ast output; montymul at byte 8, memset 928, br_i31_sub 956).
- d's pre is the natural sub_mem-like layout: a header cell at d, limbs at
  d+4 (Emiel: "whatever is most natural").
- Prologue ghosts: `to_bytes` on d's limbs before the jal, then `mfsBlk "dd"`
  (needs a `valid_mfs` VC at "dd"), then bytes back to words (THE BLOCKER),
  then `add_first` d's header cell, then the mmb_pre shape.
- x: an empty flipped "xd" at x via `empty_at` + `flip`. Epilogue:
  `flip 4 (-4) "xd"` + `join "xd" "xv" "xv"`, then `take_first "dd"` for the
  sub header cell. `subBlk "dd" "mv"` needs `valid_sub_loop` / `valid_sub` at
  that tag pair.
- n := `(sext h + 31) >> 5` as the code computes it; the caller supplies
  0 < h < 2^16. The n = 0 path (`beqz s6`) is infeasible, but the solver may
  not refute it, so it may need the closer (from 0 < h).
- The rest of 3c is unchanged: (3) heavy `RsaMontymulValid.v`, (4) GATE 3
  with a cost per VC.
- The HANDOFF rules of the 2026-11-05 block below still apply: lint before
  each first VC, watchdog, a §5 row per step.

Uncommitted, deliberately: `plans/PLAN-triple-shape.md` (an earlier draft,
not started; not part of this work).


Status 2026-11-04: Phases 0–2 DONE; the migration onto RelVal-as-pair is DONE
and merged (`2e7b0ead`, PLAN-relval-pair §12.7). Phase 3a (spike S3, a toy
nested loop) DONE on `issue/rsa-montymul` (`RsaSpikeNest.v` +
`RsaSpikeNestValid.v`; result under §4 Phase 3). **Phase 3b (montymul's two
inner loops as loop contracts) is next.** Update 2026-11-05: 3b's two
inner loops are GREEN (`valid_mmt_loop` 30 s, `valid_mmq_loop` 361 s / 9.9 GB);
negative control done. **Phase 3c (outer loop + function) is next — see
the HANDOFF below.** Survey (§1), decisions (§2),
phases (§4), timing log (§5).

**PAUSED 2026-11-05 (Emiel): Phase 3c waits for O5 (§3), "the principled
way", both parts: (a) the solver isolation change, then (b) cursor arrays
(TODOS "arrv ghost-lemma bloat" B), on a branch `issue/solver-o5` off
`KatamaranRel`.** State at the pause: `RsaMontymul.v` is back at its
committed contract (the `k = T - c` stopgap was reverted; with O5(a) it is
unnecessary). `RsaMontymulOuter.v` is a WIP draft (never compiled since
the `rv_chain` edits); its `x_state` orientation and the `param_eliminated`
lint are stopgaps that O5(a) should make unnecessary. On resuming: rebase the
3c work onto O5, revert the stopgaps, and re-run the HANDOFF below.

## HANDOFF (2026-11-05, after 3b) — Phase 3c: montymul's outer loop + the function

Start line: **Execute PLAN-rsa Phase 3c**

Read: this section, §4 Phase 3 (the 3a AND 3b results there), and the
files named below. Nothing else of the plan's history is needed.

**Preconditions.** Branch `issue/rsa-montymul`, at `d53bf49e` or later.
`RsaMontymul.vo` is current (built 2026-11-05). **Do not edit
`RsaMontymul.v` unless a contract there must change: every rebuild costs
8 min / 9.9 GB** (the unrolled VC alone 361 s). Do not rebuild the
closure; a stale dependency is STUCK, not a rebuild.

**Task (3c).**
1. The OUTER loop (header `.LBB0_3`, latch `.LBB0_2`) as a loop contract
   with BOTH inner loops as blocks (`mmtRec`, `mmqRec`), in a NEW light
   file `Example/Rsa/RsaMontymulOuter.v` that requires `RsaMontymul`.
2. The function `br_i31_montymul` (prologue with frame + `memset`, outer
   loop block, epilogue `d[0] := m[0]`, `call br_i31_sub`, tail call
   `br_i31_sub`), S1b's shape (`RsaSpikeSub2.v`); callees as blocks
   (`RsaMemset.v`'s memset contract, Phase 1's sub contract).
3. The `blkValid` chain in a HEAVY file `RsaMontymulValid.v` (pattern
   `RsaSpikeNestValid.v`; light files must not require `GenCompose`).
4. GATE 3: callee contract valid, cost per VC recorded (§5).

**Listing facts** (`tools/bearssl/listings/unmodified/i31_montmul.s`, line
numbers there; hardened is byte-identical):
- Outer body (l.65–78): `a0 := u+1`; `t3 := x[u+1]` (xu, SECRET);
  `t4 := ((d[1] + xu·y[1]) · m0i) & mask` (f, SECRET); `beqz a1, .LBB0_7`
  (a1 = L4 = len & ~3, public).
- `%bb.4` (unrolled entry): t5 = 0, s10 = 0, t6 = d+8, s8 = y+8, s9 = m+8 —
  i.e. `mmq_inv` at c = len, k = 0 (arrays: d+4.. are the limbs, d[0]
  the header). After the block: `bgeu t5, s6, .LBB0_2` (R = 0 → no tail).
- `.LBB0_7` (L4 = 0): s10 = 0, t5 = 0; `bgeu zero, s6` is never taken
  (len ≠ 0) → `.LBB0_8`.
- `.LBB0_8` (tail entry) RECOMPUTES the tail pointers from the counter
  t5 = k: `t5 := (d+4) + 4k` (now a POINTER), `t6 := [8(sp)] + 4k` (m+4,
  spilled to the STACK), `s8 := t1 + 4k` (y+4); t2 = d+4+4len. So the
  hand-over unrolled-post (offset 4, t5 counter) → tail-pre (offset 0, t5
  pointer) is plain arithmetic, checked at the tail block's entry.
- Four inner paths per outer trip: both loops; unrolled only (R = 0);
  tail only (L4 = 0); neither (impossible, len ≠ 0). All branch on public
  L4/R/len.
- `.LBB0_2` latch: `s7 := s10 + s7` (carry dh across outer trips),
  `d[len] := s7 & mask` (a4 = d + 4len), `s7 >>= 31`; `beq a0, s6` exits.
- Stack: `0(sp)` = d, `4(sp)` = m, `8(sp)` = m+4 (spills). The outer
  contract must own these three stack words (public pointers).

**DECIDED 2026-11-05 (Emiel), D6 + D7:**
- **D6 — the rotated outer loop.** The latch `.LBB0_2` (l.60–64) lies
  BEFORE the header `.LBB0_3` and the prologue enters with `j .LBB0_3`;
  a segment is entered only at its first instruction (`asn_pc_eq`). So:
  the outer BODY (l.68 .. `j .LBB0_2` l.224) is a plain segment `mmbRec`
  whose exit is its own base − 20 (= `.LBB0_2`; `exit_of_off` with
  offset 2³²−20, which `seg_exit_sync_off` covers as is); the outer LOOP
  `mmoRec` = latch + body from `.LBB0_2`, invariant "a trip just
  finished", the body a block at index 5. Function: `j .LBB0_3` → body
  block → loop block. Body verified once, used twice; no framework
  change. (Rejected: peeling trip 1 inline in the function; a segment
  entry offset in GenSegment/GenCompose.)
- **D7 — d WHOLE at the body's entry** (one array `"dd"`, len+1 cells,
  ∃ values; RsaSpikeNest's outer shape). The latch merges (window cell
  exposed for the `sw`, `add_last "dd"`, the empties eliminated); the
  body splits into dd/dw/dr before the `d[1]` load. Retag = `empty_at`
  seed + `join` (join picks the output tag). Toy-probe the CLem
  sequences first.

**The main design question (DECIDED, D7 above): d across outer trips.**
After both inner loops, d is `dd` (new d[0..len−1]) ++ window (old
d[len]) with the rest empty; the latch overwrites the window cell with
the new top limb. The next trip's inner precondition wants window = d[0]
++ rest = d[1..len] again. Candidate route with existing CLems
(`join`, `flip`, `take_first`/`add_last`, `empty_at`/`empty_elim`): add
the written cell to `dd`, then re-split one cell off the front. Check
with the toy-sized probe first if the CLem sequence is not obvious. y
and m are consumed by EVERY inner run, so per outer trip: seed their done
arrays before the inner blocks and `flip` + `join` after, so `VY`/`VM`
hold across the outer loop. Precedents, one level apart: RsaSpikeNest's
OUTER body seeds/eliminates its inner done array per trip (`empty_at`
before the block, `empty_elim` after); its FUNCTION seeds x's done array
around the outer block (`clem_arrv_empty`, then `flip` + `join`).

**Rules learned in 3b (apply them):**
- Every new invariant/post gets `Example … : unbare_exists … = [] :=
  eq_refl.` (`Example/InvLint.v`) BEFORE its first VC run. An existential
  that only occurs under an operator is never instantiated and fails
  slowly.
- A VC that runs long is more likely FAILING than big: print the failing
  leaves (the `mb_dbg` printer in untracked `ZZMmqLeaves.v`) before
  concluding "too big".
- Probe harness traps: a plain sentence after `solve_vc` acts on goal 1
  only (use `all:`); `idtac` prints even with zero goals; `Time (all: …)`
  is a syntax error.
- Run every heavy build under the memory watchdog (memory
  `feedback_compile_cutoff`); pet OOMs at 7.6 GB on `RsaMontymul.v`
  (file mode replays the proofs), so iterate in a separate file / preamble.

**Templates.** `Example/Rsa/RsaSpikeNest.v` + `RsaSpikeNestValid.v` (the
nesting, the seeds), `RsaSpikeSub2.v` + Result (function with callees),
`RsaMemset.v`, `RsaMemmove.v` (b). Skills: `cfgver-new-example`,
`cfgver-contracts` ("Arrays" and "Every existential must occur BARE"),
`rocq-implementation`.

**STUCK, not improvise:** a change to `Adequacy.v`, `SpecIris.v`, the
executor or the solver; a new ghost lemma (CLem); any design choice
between alternatives (the d re-split above is one). Set `NEEDS-EMIEL`
in `.claude/HANDOFF` for those.

**Check (phase-check).** The new files full; anything else touched full,
plus its users. No closure rebuild. `RsaMontymul.v` only if changed.

**On DONE**, the next phase is 4 (the Montgomery helpers + the rejection
demo).

## MIGRATION NOTICE (2026-10-30) — RESOLVED 2026-11-03 (merged `2e7b0ead`); kept for history

Emiel decided to move this plan onto `issue/relval-pair` before Phase 3:
pairs make `MUX(secret, h, h)` public by value, so O4's ad hoc
`clem_arrv_resync_head` (and probably `clem_arrv_take_any`) can go. (DONE
2026-11-01 on `issue/relval-rsa`: both deleted, together with `take_cons`,
`clem_mux_byte` and `pad`; `empty_elim` gives `vs = []` for w ≥ 1 and the new
`count0` keeps the array. See relval-pair-baseline/AUDIT.md.) The
migration is a MERGE of `KatamaranRel` into a new branch off
`issue/relval-pair`. Its hand-off -- decisions, timings, merge preview, the
R3 risk for arrv publicness, next steps -- is **§12 of
`theories/plans/PLAN-relval-pair.md` on `issue/relval-pair`** (worktree
`../katamaran-relval-pair`; `git show issue/relval-pair:theories/plans/PLAN-relval-pair.md`).
The RSA-era workarounds to revisit afterwards, and the arrv ghost-lemma
cleanup Emiel scheduled after the migration, are items in that branch's
`TODOS.txt`. Resume this plan's Phase 3 only once RSA is green on pairs.

## HANDOFF (2026-10-26) — SUPERSEDED by the 2026-11-05 handoff above; its file table and arrv toolkit are still useful background

**Where things stand.** Everything up to and including PLAN-arrv is on
local `KatamaranRel` (`bc7faac1`, merged `--no-ff --no-verify` on Emiel's
instruction) and `issue/rsa` is fast-forwarded to it — keep working on
`issue/rsa`, merge into `KatamaranRel` with `--no-ff` (skill
branch-workflow), NEVER push or merge to `main`. Verified at merge: the
gate's whole build (75 files, `arr` deleted) and its hole scan. NOT
verified: the gate's axiom probes (26 end theorems) — killed by the memory
reaper, not rerun. Run them once early, in the FOREGROUND (everything is
built, ~6 min): `GATE_JOBS=1 GATE_PROBE_BATCH=18 ./scripts/gate.sh`.
Phase 2's spike S2 turned into PLAN-arrv; read that plan's §1 (facts) and
HANDOFF once, but you do not need its history to continue.

**What exists now (all green).**

| file | what |
|---|---|
| `Example/Rsa/RsaSpikeSub{,Result}.v` | S1a: `br_i31_sub` as a FUNCTION contract (exit `r`), called as a block; its loop is LoopN; the post hands b back with its own value (`flip` + `join "db" "vb" "vb"`, PLAN-arrv D13); `sub_call_noninterferent` (∀ h) |
| `Example/Rsa/RsaSpikeSub2{,Result}.v` | S1b: a non-leaf function calling `br_i31_sub` twice (2nd a tail call); `sub_call2_noninterferent` |
| `Example/Rsa/RsaSpikeSb.v` | `sb` at width 1: memset's body into a secret / public byte array, memcpy's body between two byte arrays; controls |
| `Example/Rsa/RsaSpikeArrv.v` | a public header byte survives a VALUE-contract memcpy by framing (`valid_cl`); picolibc's real memcpy LOOP with `vs = done ++ rest` (`valid_mc_loop`, 0.4 s); controls |
| `Example/Muladd/MuladdParamLoopN.v` | the lockstep-loop template: tags as record fields `ln_tm ln_tx ln_tdm ln_tdx`, read-only array's value tracked as contract variable `VM = rev dM ++ rM` |

**The array toolkit (`arrv`; skill cfgver-contracts "Arrays").**
`arrv w s t [a; n; e; vs]`: values NAMED (`vs : list (bvec 8w)`), no
publicness flag (a public array is `arrv … vs ∗ secLeak vs`; framing keeps
a caller's facts), a Coq-level string TAG `t` that only disambiguates the
executor's angelic chunk match (D14; mismatch = failed match). Conventions:
top-level `DArr`/`DBytes` tag = its value name (D15); templates take tags
as Coq parameters (D16); every ghost lemma names the tag of EACH array it
matches — `join w s t1 t2 t`, `lockstep w s t1 t2`, `pad w s t t'`, others
one `t`, kept through `flip` (D17). Catalogue `clem_arrv_*`: take_first /
take_cons / take_last, add_first / add_last, nonempty, empty, empty_elim,
lockstep, drop, flip, join, pad, split, and the word ⇄ byte VIEW
`to_bytes` (`arrv 4 4 … ws ⊢ arrv 1 1 … (4·n) (regroup ws)`) / `of_bytes`
(pattern form, needs `k <u 2^30`). WORDS ONLY: the halfword/doubleword
regroups went with `arr`. Give two same-shape live arrays DIFFERENT tags —
untagged ambiguity cost ×3.7 on LoopN (`diagnostics/arrv-loop-cost-drivers.md`).

**The function-contract recipe** (S1a/S1b; skill
cfgver-gen-contract-internals, "The segment generator"):
- a function is `gen_seg_contract_at q q (term_var "r") code fl regs
  (secLeakvar "r" ∗ pre) post` with `X1 ↦ᵣ r` in pre and post; valid by
  `blkValid_of_seg_at` + `seg_exit_sync_pub`; a block on its first
  instruction in every caller (`MkBlkAnnotV blk valid` in the caller's
  typed annotation, as in the Result files);
- a NON-LEAF function's `code` is itself AND its callees as linked;
- pin `sp`, `s_i` to the SAME logic variable in pre and post; own the frame
  as `gen_data_at (t_add sp (-k)) [DCell Secret; …]`;
- the top level is ALWAYS `gen_prog_contract` (pointer args `PVVar`, data
  `DPtr`/`DCell`/`DArr … "v"`), so the end theorem is one
  `gen_prog_noninterferent` (templates: the RSA Result files;
  `CheckScalarParamResult`/`MuladdParamResult` for contiguous data, layout
  by `contig_data_layout` + `concretize_data_addrs`);
- a post NAMES the values it hands back (no ∃) when a caller needs a fact
  about them (Emiel, memory `feedback-framing-keeps-info`); an overwritten
  array's value is just ∃.

**Next step — the rest of Phase 2 (§4), in this order. ASK EMIEL the
marked design questions BEFORE writing the contracts (memory
`feedback-involve-in-planning`).**
0. **STATUS 2026-10-27:** memcpy, memset, memmove (a)+(b) and br_ccopy
   (header kept public under a secret ctl, O4) DONE as function contracts:
   `Example/Rsa/Rsa{Memcpy,Memset,Memmove,Ccopy}.v`, each with negative
   controls. Three new CLems (`empty_at`, `resync_head`, `take_any`), their
   SpecIris soundness BUILT (13a0b398). br_ccopy is EXPENSIVE: loop VC
   193 s, function VC 590 s, file 21.5 min / 9.6 GB (5-way header-phase
   invariant × angelic takes; local closer `solve_cc_all` in RsaCcopy.v).
   **GATE 2 PASSED 2026-10-27 (2444108b):** `ccopy_noninterferent`
   (`Example/Rsa/RsaCcopyGateResult.v`) -- br_ccopy over two WORD arrays
   from a word-accessing caller, the view change at the call site
   (`RsaCcopyGate.v`, three more CLems `regroup_cons`, `word_of_bytes1`,
   `of_bytes_any`, SpecIris-sound), the shared public header still public
   after a copy under a secret ctl; for every header h and 0 < ml < 2^29.
   Harness VC 22.7 s; Result 32 s / 7.7 GB. NOTE: Results.v now pulls in
   RsaCcopy.vo (23 min / 9.6 GB) -- the gate's build got that much longer.
   Phase 2 DONE. NEXT: revive relval-pair? NO -- decided ad hoc (O4); so
   Phase 3 (montymul). Emiel 2026-10-27: no gate needed; merge without it.
1. **memcpy as a FUNCTION** (picolibc 1.8.12 `-Os`, `tools/bearssl/
   picolibc.sh`), on the S1a template, over byte arrays (`arrv 1 1`). Its
   loop VC exists (`RsaSpikeArrv.valid_mc_loop`); what is new is the glue:
   entry seeds (`clem_arrv_empty` for the done array — in `ghost_after` of
   the instruction BEFORE the loop block), the `n = 0` path (the loop is
   skipped), exit glue (`pad`/`join`/`empty_elim` of the emptied rests),
   and a post `dst ↦ vs` naming the source's value. ASK: post shape — the
   destination holds exactly `vs` (value contract, as the spike's stand-in)?
2. **memset** the same way (its body is in `RsaSpikeSb.v`); post: the
   destination holds `repeat c n` — needs a list term for it, or a weaker
   post. ASK which.
3. **memmove**: its loop is ROTATED (entered at `.Lcopy`, mid-body) and
   walks +1 or −1 depending on overlap. ASK: one contract with a stride
   variable, or two (one per direction)? `arrv`'s stride is a Coq-level Z,
   so a stride variable would need a new form — two is the cheap route.
4. **br_ccopy** (`ctl ? src : dst`, word-wise MUX): needs a peval rule
   `MUX c x x ~> x` so that an EQUAL public header stays public under a
   secret `ctl`. ASK before touching `theories/` (Solver/PartialEvaluation
   builds take ~6 min and invalidate everything downstream).
5. **GATE 2:** `br_ccopy` over a WORD array called from a word-accessing
   caller, end to end — the word⇄byte view change at the CALL SITE
   (`to_bytes`/`of_bytes` ghosts around the call, D4/§2), a Result file on
   the S1b template. Then Phase 3 (`montymul`).

**Tooling.** `tools/bearssl/build.sh <BearSSL checkout> <out>` (clone
BearSSL into the scratchpad, pinned `7bea48e`); `tools/bearssl/spike/`
(`harness_sub.s`, `harness_sub2.s`, `sub2.c` — compile `sub2.c` with
build.sh's CFLAGS against a hardened tree: copy `inc/`+`src/`, apply
`hardening.patch`); link `ld.lld --relax -Ttext=0 harness … callees…`,
`llvm-objdump-18 -d --no-show-raw-insn`, `asm_to_ast.py --objdump
--tables-aliases --name <x>`. Exact recipe: the header comments of
`RsaSpikeSub.v` / `RsaSpikeSub2.v`. picolibc: `tools/bearssl/picolibc.sh`.

**Known traps (each cost time).**
- An instruction carrying a block runs the block INSTEAD of itself, ghosts
  included — put seeds in `ghost_after` of the instruction before.
- A block's precondition must use `chunk_angelic` (`clem_arrv_angelic`) for
  arrays whose address is a block variable — a plain chunk cannot search
  the heap.
- Debugging a red function/segment VC: `cfg_vc` erases to a bare `False`;
  dump `DebugCFGVerifierContract c annot` after `vm_compute` with `Set
  Printing Depth 100000` via a one-off `coqc` (proof temporarily replaced by
  `match goal with |- ?G => idtac "ZZ:" G end`), and grep the `amsg`
  `debug_string_message` + its path condition.
- MEMORY (14 GB box): the background-shell reaper kills long builds when
  RAM is short — `MuladdParamVC` needs ~9.4 GB (close Firefox), every
  `*Result.v` ~7.7 GB (build them `-j1`, never two at once), the gate's
  axiom probes ~7 GB (run that stage in the foreground). A reaped job is
  not a failure; ask Emiel before restarting it.
- Watchdogs: match `pgrep -x coqc` + the cmdline, never `pgrep -f <file>`
  (it matches the watchdog's own shell). Cutoff: kill above 1.5× a file's
  baseline USER CPU (memory `feedback-compile-cutoff`).
- Result files import iris proofmode: `rewrite` is SSReflect-style
  (`rewrite a -b`, not `rewrite a, <- b`); `cbn -[bv.of_N]` stops
  `bv.eqb (bv.of_N k) bv.zero` from computing (concretized `PVOff` regs).
- `Verifier.v` / `SpecIris.v` have implicit arguments ON: every helper needs
  `Arguments … w …` (Verifier) or `@` calls (SpecIris); SpecIris is proved
  in PREAMBLE mode (pet OOMs on it), preamble in the PLAN-arrv record.
- Result-file proofs: `repeat constructor` overshoots on `ForallOrdPairs`
  of disjunctions, use `repeat (first [apply FOP_cons | apply FOP_nil |
  apply List.Forall_cons | apply List.Forall_nil])`; a goal's `bv.bin h`
  can carry a differently spelled width index than the hypothesis — close
  with `exact` (conversion), not `lia`.
- `Bitvector.v`'s `Section Integers` opens `Z_scope`: write `{m n : nat}`
  and `%nat` in any new width lemma there.
- `Tables.v` has no `S4`–`S11` aliases yet (montymul's listing needs them).
- Rebuild costs: after a `Sig.v` edit ~1 h of serial rebuild; after a
  `theories/` edit the light chain to `RsaSpikeSub.vo` ~16 min at `-j2` and
  the heavy chain ~19 min at `-j1`. Prototype in preamble mode first.
- The `arr`-based ZZ probes (`Example/Rsa/ZZArrv{Cost,Ambig,AmbigSwap,
  Split}.v`, `Example/CheckScalar/ZZArrvInteract.v`,
  `Example/Muladd/ZZLoop{I,K,M}Arr.v`) no longer compile — rerun them at
  `f7fc0a65` if a measurement must be reproduced.

**Process (Emiel's standing rules).** Report before acting; ask at design
forks; light checks per phase, ONE full gate at the plan's end; no
per-phase `Print Assumptions`; commit `WIP (LLM):` freely with `git add -u`
+ named new files (never `git add -A`: untracked ZZ probes); log every
step in §5 (stamps, wait vs authoring, VC CPU/RSS, LOC, attempts).

Source: BearSSL `git clone https://www.bearssl.org/git/BearSSL`, HEAD
`7bea48e` (2026-04-06). The `src/int/i31_*` and `src/rsa/rsa_i31_priv.c`
files are unchanged since the paper's pinned commit `79c060e` for every file
checked in PLAN-muladd-full GATE 1; re-check the rest in Phase 0.

---

## §0. Glossary (names this plan introduces)

- **i31 integer** — BearSSL's bignum: a `uint32_t` array whose word 0 is the
  *header* (the "encoded bit length", public in every use below) and whose
  words 1..len are 31-bit *limbs* (secret when they hold key material).
  `len = (x[0] + 31) >> 5`.
- **callee contract** — a `CFGVerifierContract` for ONE C function, entered by
  `jal ra, f` and left by `ret` (= `jalr x0, 0(ra)`). Its logic context has a
  variable `r` with `ra ↦ r` in the precondition and `cfg_exit := term_var r`.
- **call-as-block** — using a callee contract as a `BlkAnnot` on the callee's
  first instruction, so every `jal` to it is ONE block step (`sexec_block`,
  `Verifier.v:1516`: consume pre under an angelic valuation, produce post,
  resume at `subst cfg_exit`). Not yet exercised for a return address.
- **core** — `br_rsa_i31_private` from just after its second `br_i31_decode`
  call to its `ret` (§2 D2). The statement starts there.
- **hardened build** — the BearSSL sources plus `opaque()` barriers
  (`__asm__("" : "+r"(v))`) at the sites PLAN-muladd-full GATE 1 found;
  **unmodified build** — the sources as cloned.

---

## §1. Survey (2026-10-21) — what the code is

### 1.1 Call tree of the core (i31, CRT)

```
br_rsa_i31_private
 ├ br_i31_decode ×2            ← before the core (D2), not verified
 ├ br_i31_zero (=memset), br_i31_mulacc ×2, br_i31_encode ×2, memmove
 ├ br_i31_ninv31 ×2
 ├ br_i31_decode_reduce ×3  → zero, br_i31_decode → br_i31_bit_length,
 │                             br_i31_muladd_small, br_i31_rshift
 ├ br_i31_modpow_opt ×2     → br_i31_to_monty → muladd_small (len times)
 │                             br_i31_montymul (4 sites), muladd_small,
 │                             memcpy ×3, memset ×2, br_ccopy,
 │                             br_i31_from_monty → br_i31_sub ×2
 ├ br_i31_reduce            → memcpy ×2, muladd_small
 ├ br_i31_sub, br_i31_add, br_i31_to_monty, br_i31_montymul
 └ muladd_small             → br_divrem ×2, memmove ×2, br_i31_add, br_i31_sub
```

### 1.2 Compiled shape (clang 18.1.3, `--target=riscv32 -march=rv32im -mabi=ilp32 -O2`, unmodified build, per-file, no LTO)

| function | instrs | cond. branches | mul | byte ops | calls |
|---|---|---|---|---|---|
| br_i31_sub / br_i31_add | 29 / 29 | 2 / 2 | 0 | 0 | — |
| br_i31_rshift | 26 | 3 | 0 | 0 | — |
| br_i31_bit_length | 72 | 2 | 0 | 0 | — |
| br_i31_decode | 45 | 5 | 0 | 1 | bit_length |
| br_i31_decode_reduce | 107 | 5 | 0 | 1 | memset, decode×2, muladd_small×2, rshift |
| br_i31_encode | 53 | 9 | 0 | 7 | memset |
| br_i31_ninv31 | 22 | **0** | 8 | 0 | — |
| br_i31_mulacc | 66 | 4 | 2 | 0 | — |
| br_i31_montymul | 230 | 7 | 22 | 0 | memset, sub×2 |
| br_i31_to_monty | 23 | 2 | 0 | 0 | muladd_small |
| br_i31_from_monty | 75 | 4 | 5 | 0 | sub×2 |
| br_i31_reduce | 72 | 6 | 0 | 0 | memcpy×2, muladd_small |
| br_i31_muladd_small | 166 | 7 | 2 | 0 | divrem×2, memmove×2, add, sub |
| br_divrem | 50 | 1 | 0 | 0 | — |
| br_ccopy | 14 | 2 | 0 | 3 | — |
| br_i31_modpow_opt | 253 | 19 | 1 | 1 | 13 call sites |
| br_rsa_i31_private | 218 | 12 | 2 | 4 | 20 call sites |

≈1,550 instructions in 18 functions, plus memcpy/memset/memmove (§2 D3).
Reproduce: the command above with `-ffreestanding -nostdinc -isystem
$(clang -print-resource-dir)/include -isystem <stub string.h> -I inc -I src -S`;
the stub only declares `memcpy/memmove/memset/memcmp/strlen`.

### 1.3 Findings that shape the plan

1. **Every loop bound is public header data** (`m[0]`, `elen`, `twlen`,
   `xlen`) — the pinned-`x[0]` pattern muladd already uses. Only VALUES are
   secret, so loop invariants need ownership + classification only, no
   functional correctness. This is what makes the whole thing plausible.
2. **The compiler-induced leak of the paper's Table 11 is present on this
   target**: `i31_muladd.s:147`, `bne s8, s3`, is `EQ(a0, b0)` reformed into
   a branch; `b0` is the top limb of the modulus, which in RSA-private is the
   secret prime. So the unmodified build is NOT constant time on rv32im -O2,
   reached through `to_monty`, `decode_reduce`, `reduce` and `modpow_opt`.
   `modpow_opt`'s own window lookup (`-EQ(u,bits)`) and `CCOPY(NEQ(bits,0))`
   compile to `snez`, branch-free. Branches of the other functions have NOT
   been audited by hand; the verifier is the audit (a secret branch makes the
   VC fail), so this is deliberately left to the phases.
3. **Secret-data wall before the core**: the leading-zero strip
   `while (plen > 0 && *p == 0)` branches on a key byte, and
   `br_i31_decode` sets `x[0] = bit_length(limbs)`, which bounds every later
   loop. BearSSL declares these lengths "not secret"; `val_spec` has only
   `Secret | Public | Known`. Hence D2. (Inside `decode_reduce`, decode's
   secret `x[0]` is overwritten with `m[0]` before use — no wall there.)
4. **Scale**: RSA-2048 → each prime 1024 bits → 34 words; window 5 → 33
   window tables; ~205 windows × 6 `montymul`s × ~1,100 inner iterations.
   Only loop contracts parametric in the length can work; the target is ONE
   theorem for every key size (precedent: parametric-mlen muladd).
5. **Reuse is heavy** (`montymul` 5 sites, `muladd_small` ≥5, `sub` ≥6,
   `modpow_opt` 2), so inlining (`-flto`, the muladd precedent) multiplies VC
   cost. Hence D1.
6. **Stack**: `br_rsa_i31_private` keeps all bignums in one stack array
   `tmp[1 + 8U]`, `U = 2 + (BR_MAX_RSA_FACTOR+30)/31` = 70 → 561 words
   (2.2 KB); callees spill callee-saved registers to their own frames.

---

## §2. Decisions (Emiel, 2026-10-21)

- **D1 — calls: callee-as-block.** Each helper gets a callee contract, verified
  once; call sites are block steps. Spike first (S1).
- **D2 — statement starts after the second decode.** Inputs: decoded `mq`,
  `p` (i31, public header, secret limbs) at their `tmp` slots; `dp`, `dq`,
  `iq` as secret byte strings with public lengths; `x` public input bytes
  (ciphertext / message representative). The strip loops, the two `decode`
  calls and `bit_length`'s use there are out of scope, said so in the writeup.
- **D3 — finish byte memory** rather than word-loop replacements: verify the
  real byte-wise `br_ccopy`, and byte-wise memcpy/memset/memmove.
- **D4 — both builds**: show the unmodified build REJECTED (a failing VC at
  the `muladd_small` q-step), then verify the hardened build.

- **D5 (2026-10-26, Phase 2 mem* contracts)** — facts first (BearSSL
  `7bea48e`): every `memset` call passes `c = 0`; both `memmove` sites have
  `dst > src` (backward only) — `i31_muladd.c:86,93` OVERLAPS (shifts
  `x[1..]` up one word, secret limbs), `rsa_i31_priv.c:136` is adjacent,
  disjoint, and moves `p` WITH its public header. Decided:
  memcpy post = EXACT value (`dst ↦ vs`, source unchanged, `a0 = dst`);
  memset post = `∃ vs. dst ↦ vs ∗ secLeak vs` under `secLeak c` (no
  `repeat` term); memmove = TWO backward contracts on the same code, the
  forward branch refuted by `src <u dst`: (a) disjoint with memcpy's value
  post (rsa_priv), (b) one-region overlapping shift with values ∃
  (muladd_small). br_ccopy: Emiel asked first WHY the existing bv rules do
  not reduce `((y^x)&m)^y` with `x ≡ y`, and whether earlier rules could
  have been more general — investigate before adding any rule.

Defaults taken without asking (say if wrong): key size parametric (∀ length);
leakage model = current `KatamaranRel` (no MUL leak); `-O2`.

---

## §3. Open — proposals, to decide at the named gate

- **O1 (Phase 2) — DECIDED 2026-10-22 (Emiel): picolibc 1.8.12's
  size-optimised RISC-V assembly.** BearSSL ships no memcpy/memset/memmove
  (it includes `<string.h>`; our freestanding build only declares them,
  `stubinc/string.h`), so the bodies are a choice. picolibc's
  `libc/machine/riscv/rv_string.h` picks, under `-Os` /
  `__PREFER_SIZE_OVER_SPEED`, hand-written byte loops; under plain `-O2`
  it picks C with a word fast path + alignment handling (and vector code
  with V). We take the `-Os` ones: real libc code, one loop each, byte
  access only. `tools/bearssl/picolibc.sh` assembles them (clang `-Os`
  rv32im; `LPAD` is empty without Zicfilp). Shapes:
  - `memset` (5): `mv a3,a0; beqz a2,done; L: sb a1,0(a3); addi a2,-1;
    addi a3,1; bnez a2,L; done: ret`
  - `memcpy` (7): same with `lbu a4,0(a1); sb a4,0(a3)` and `a1 += 1`
  - `memmove` (13): ONE loop, stride `a3 = ±1` chosen by `bltu a0,a1`
    (public pointers); the backward case first adds `n` to both pointers.
    The loop is ROTATED — entered at `.Lcopy` (`lbu; addi a2; sb; bnez`),
    back edge to `.Lincrement` (both pointers `+= a3`) — so its header is
    not its entry. Either one loop contract with a ±1 stride variable, or
    two (one per direction); decide when we get there.
  Writeup: "linked against picolibc's size-optimised mem*".
- **O4 (Phase 2/5, found 2026-10-26) — br_ccopy hits the RelVal TAG, not a
  missing rule.** `br_ccopy` byte = `((y^x) & −ctl) ^ y`. With `ctl` secret,
  `liftBinOpRV` (`TypeDecl.v:268`) makes the header byte `NonSyncVal h h`
  even when `x ≡ y ≡ h`, and `secLeak (NonSyncVal _ _) = False`
  (`Formulas.v:117`). So NO peval/solver rewrite to `y` is sound under ≡
  (it would turn NonSyncVal into SyncVal) — the same reason ring
  normalisation pads `0·a` and `x − x` is not `0`. Survey: no xor rule
  exists at all; the generic `peval_bvand`/`peval_bvor` are commented out
  (`9478b8d2`, soundness never re-proved after the RelVal migration
  `196eae12`), and `t & 0 → 0` among them is itself unsound for secret `t`;
  the live bitwise rules are idiom-specific (mask algebra, coalesce, mulx)
  and are sound precisely because they keep secret inputs secret.
  Consequence beyond ccopy: modpow2.c:152 `CCOPY(NEQ(bits,0), x, t1, mlen)`
  then `br_i31_from_monty(x, …)` → `br_i31_sub(x, m, …)`, which reads
  `x[0]` as a LOOP BOUND (`i31_sub.c:35`) — so Phase 5 needs `x[0]` public
  after the ccopy. Under the tagged model that is unprovable. The parked
  RelVal-as-pair branch (`issue/relval-pair`, PLAN-relval-pair.md) makes
  `secLeak` = equal projections, after which the MUX identity (and
  `x^x→0`, `x&0→0`, `x−x→0`) are plain per-projection bv identities.
  DECIDED (Emiel, 2026-10-26): mem* now; `br_ccopy` now with an ∃-valued
  destination (no public header) so the function and GATE 2's view change
  are still exercised; revive relval-pair (rebase onto current
  `KatamaranRel`) as its own step BEFORE Phase 5.
  REVISED (Emiel, 2026-10-27): "go for the somewhat ad hoc rule for now" —
  a RESYNC ghost lemma (a cell/array holding `((y^y)&m)^y` becomes one
  holding `y`), sound IF the Iris memory interpretation reads only the two
  projections (tag-free, as relval-pair's notes say of the Iris model —
  CHECK that first). relval-pair stays the principled fix, not scheduled.
- **O2 (Phase 7)** — how the top-level statement ends. The kernel's statement
  exits at a literal address; a function returns to `ra`. Proposal: a
  2-instruction harness `jal ra, br_rsa_i31_private; <exit>` in the program
  table, so nothing in `Noninterference.v` changes.
- **O3 (Phase 1)** — callee-saved registers. NI alone needs only publicness,
  but the CALLER dereferences pointers it keeps in `s0..s11`, so the callee
  contract must pin them: `s_i ↦ v_i` in pre AND post with the same logic
  variable. Proposal: a `gen_callee_contract` wrapper over `gen_seg_contract`
  that adds `ra`, `sp`, `s0..s11` pinning and the stack frame as `Gap`-style
  owned words below `sp`.
- **O5 (after Phase 3, found 2026-11-05 in 3c) — the solver generalisation
  behind "contract hygiene now, solver later" (Emiel).** Two contract-side
  workarounds stand in for solver work:
  (a) ORIENTATION: a demonic `param = compound(existentials)` eliminates the
  parameter, so x_state / mm_bounds were rewritten with the existential bare
  (rule in cfgver-contracts; lint `param_eliminated`). PRECISE CAUSE
  (corrected 2026-11-05): the isolation rule `try_isolate_inner`
  (Solver.v:3602, Phase 1) WOULD solve `T = k + c` for the innermost k, but
  `try_isolate_aux` is GUARDED by `secLeakT s` (Solver.v:3577), and in
  mmq_post c's only publicness fact, `c = R`, is produced AFTER mm_bounds.
  Formulas are simplified one at a time in production order and never
  revisited, so the guard fails, plain unification eliminates the bare T,
  and later `secLeak k` would need the upward step
  `secLeak (k + R) ∧ secLeak R ⇒ secLeak k`, which `secLeakT`
  (Solver.v:340) does not take. Fix options: a1 drop the guard (AUDIT.md
  relval-pair: "now only a cost filter", the inversion holds per projection
  for any s); a2 generalise isolation to any linear equation (solve for the
  innermost variable with an odd coefficient), needed when the other side is
  not a bare variable; a3 (rejected as primary) a closure over the path
  condition's equations for secLeak, a cost at every query. Chosen: a1 + a2,
  AFTER diagnosing why eliminating k slows valid_mmq_loop (>30 min, §5).
  (b) CHAINING: list value equations with compound sides are not chained
  (`cons x r = A`, `A = B` ⊬ `cons x r = B`); stopgap `rv_chain`
  (`congruence`) in RsaMontymulOuter.v. Root fix: the cursor array,
  TODOS.txt "arrv ghost-lemma bloat" B (this case is its EVIDENCE line).
  Decide after Phase 3 whether (a) becomes a plan, and fold `rv_chain` into
  `MuladdParamClose.rv_leaf` at the next rebuild of its users.
  **RESULT (2026-11-09).** (a) DONE by PLAN-bv-arith-solver: S2 `lin_isolate`
  (a1 + a2, unguarded) with `pick_pref` (solve for a NON-public unit
  variable or a constant-rest one, else the innermost (the all-public
  fallback, O6); 0c4cb85a, 2f6ad925); the orientation STOPGAP rule and the
  `param_eliminated` lint are deleted (a5ff7295, archive
  `.claude/archive/orient-stopgap-2026-11-09.md`); `try_isolate_inner` and
  the other pattern rules are removed (O6, archive
  `.claude/archive/old-bvadd-rules-2026-11-09.md`). (b) still OPEN:
  `rv_chain` stays until the cursor array.

---

## §4. Phases

Each phase records its timing rows (§5). "Light check" per phase, ONE full
gate at the end (feedback: light gates).

### Phase 0 — record the compiled shape (cheap)
- Commit a `tools/bearssl/` build script (the §1.2 command, both builds, LTO
  off), the hardening patch as a `.patch` (PLAN-muladd-full GATE 1's diff
  was never committed — reconstruct it from that section), and the `.s`
  listings of both builds.
- Extend `asm_to_ast.py` to translate a LINKED program (`ld.lld` of the
  objects, `llvm-objdump -d`), keeping function symbols as offsets, so `jal`
  targets resolve. Fix its `MUL` naming bug (PLAN-muladd-full GATE 2) while
  there.
- GATE 0: both listings committed; the unmodified/hardened diff in branches is
  exactly the known `muladd_small` sites (or the new ones are listed).

**GATE 0 PASSED, 2026-10-21** (branch `issue/rsa`). Delivered:
`tools/bearssl/build.sh` (pins `7bea48e`, both variants, `.s` + `.o`),
`tools/bearssl/hardening.patch` (reconstructed from PLAN-muladd-full GATE 1's
prose: `opaque()` in `inner.h`; `q`'s two `EQ`s, `tb`'s `EQ`, `over`/`under`
in `i31_muladd.c`; `ctl = opaque(ctl)` in `i31_add.c`/`i31_sub.c`),
`tools/bearssl/listings/{unmodified,hardened}/`, and `asm_to_ast.py --objdump`
(translates `llvm-objdump -d --no-show-raw-insn` of a LINKED ELF; labels per
address; emits `<name>_<fn>_off : N`) plus the `MUL` naming fix.
Only `i31_muladd/add/sub.s` differ between the variants. Branches:
- `muladd_small` unmodified 7 → hardened 5. The two removed are BOTH secret:
  `bne s8, s3` = `EQ(a0, b0)` in the q-step (our old `muladd_q` site) and
  `beq a4, a7` (`unmodified/i31_muladd.s:185`) = `tb = MUX(EQ(nxw, mw), …)`
  in the q·m loop — the paper's own Table-11 site. So BOTH reproduce on
  clang 18 rv32im -O2. The 5 left are public (`m_bitlen == 0`,
  `m_bitlen <= 31`, `mblr == 0`, two loop edges).
- `add`/`sub`: 2 branches each in both variants (header test, back-edge);
  the barrier changes no instruction count (29 → 29).
- Link check (spike S1's program, `ld.lld --relax`): the first call became
  `jal`, the SECOND became a tail call `j br_i31_sub` — so S1 also exercises a
  callee returning to its caller's `ra`, not to the call site.

### Phase 1 — Spike S1: call-as-block (the risk everything rests on)
- Target: the real tail of `br_i31_montymul`,
  `br_i31_sub(d, m, NEQ(dh,0) | NOT(br_i31_sub(d, m, 0)))` — two calls to a
  leaf with a loop, the second call's argument depending on the first's result.
- Build: (a) callee contract for `br_i31_sub` (loop + `ret`, exit `term_var
  r`, precondition `r ∉ [base, base + 4·29)` so the exit test is decidable);
  (b) a caller segment using it twice as a block; (c) its end theorem through
  the existing bridge.
- Things this must settle: `r` instantiated angelically from `ra`; the
  exit-test decidability; whether `blkValid`/`Validity.v` accept an exit term
  that is a variable; leakage of the callee covered by its own VC.
- GATE 1: green + axiom-clean, OR a written reason it cannot work (then STOP
  and revisit D1 with Emiel — the fallback is `-flto`).

**Status 2026-10-21 (in progress, `issue/rsa`).** Split into S1a (harness
`[jal ra, br_i31_sub ; j _etext]` + the real hardened `br_i31_sub`, no
caller frame) and S1b (the real `rsa_spike_sub2` caller: frame, callee-saved
registers, a TAIL call). Done so far:
- Facts checked: `Machine.v`'s JALR is `pc := rs1 + sext imm` (no `& ~1`, no
  alignment check), and `is_exit` is a syntactic `Term_eqb` after `peval`, so
  a callee stops exactly at `ret` and its VC needs NO "r ∉ code" premise.
  `blockSound`/`blkValid_of_loop_contract` accept any exit term; the only
  exit-specific obligation is `etable_rel` (the exit is a SyncVal).
- `GenSegment.gen_callee_contract` (exit := the return-address term, `secLeak
  ret` put in front of `extra_pre`, defined THROUGH gen_seg_contract so its
  precondition is a segment's by conversion) and
  `GenCompose.{callee_pre_ret, blockFaithful_of_callee, blkValid_of_callee}`.
  Compiled (heavy chain rebuilt: its `.vo`s predated the 10-15 imports merge).
- `Example/Rsa/RsaSpikeSub.v`: `valid_sub_loop` (the word loop on muladd's
  LoopN template, unchanged) **green first try, 9.2 s**.
- **OPEN, blocking:** `valid_sub` (the callee VC) fails at the loop block's
  entry: the angelic match of LoopN's PRIVATE source array
  `[4 + (eX − 4·mw); T; eX]` errors for every heap alternative, although the
  heap holds `arr false 4 4 [4 + xa; T; xa + 4·mw]` (dump: the
  `DebugCFGVerifierContract` recipe, scratchpad `dbg1.log`). Found on the way:
  the solver, given `4 + (eX − 4mw) = 4 + xa`, eliminates the PARAMETER `xa`
  (`tri_cons "xa" (eX − 4mw)`) rather than the evar `eX`. Four hypotheses
  tested and REFUTED in a preamble `combined_solver` harness: `sext h` vs `h`
  (fixed anyway, muladd's spelling), refutation of the start equation, of the
  end equation, and interference from the public array's residual
  `−4(−1+mw) + (xb + 4mw) = 4 + xb` (which the solver keeps undecided).
- **ROOT CAUSE (2026-10-21 23:40, preamble harness, all checks < 0.2 s):**
  the consume itself SUCCEEDS at construction; it emits
  `assert_vareq "xa" (eX − 4·mw)` -- the solver, given
  `4 + (eX − 4mw) = 4 + xa`, cancels the shared literal 4 and eliminates the
  one bare variable, which is the callee's ∀-PARAMETER `xa`, not the
  loop's angelic `eX`.  An assert_vareq on a demonic variable survives
  `cfg_postprocess` undischarged (`∀xa ∃eX. assert_vareq xa (eX − 4h)` stays;
  the eX-oriented `assert_vareq eX (xa + 4h)` postprocesses to `block`).
  The literal 4 appears on BOTH sides because the limb count is `mw − 1`, so
  `end − 4·count = end + 4 − 4mw`.  Muladd's tail never hits this by luck of
  literals: its counts are `mlen − 3` etc., so the constants differ, nothing
  cancels, no variable is bare, and the end argument binds eX first.
  Probes: `Example/Rsa/ZZCmpMuladdI.v`, `ZZCmpSub.v` (the latter has a
  `List.app` typo, unused).
- **FIXED 2026-10-22, two independent causes** (Emiel chose the solver fix):
  1. `Solver.v`: new `formula_propeq` rule `try_isolate_inner`: `x + s = y`
     (also under a shared literal `c + l = c + r`), x and y variables, x
     INNERMOST (smaller `ctx.in_at`), `secLeakT s` ⟶ `x = y + (−1)·s`.
     A completeness rule (both orientations state the same equation); the
     `secLeakT` guard is load-bearing (RelVal never normalises NonSyncVal v v,
     so `x + s = y ⇔ x = y − s` FAILS for a secret s; `relval_isolate`).
     Two placement/form lessons, each measured: it must run BEFORE
     `try_bvadd_cancel_val_propeq` (solver_generic unifies in the same pass
     as it simplifies, so a rule on that rule's OUTPUT never sees the
     equation), and it must emit `(−1)·s`, peval's ring normal form -- `bvsub`
     survives peval and the closers as a residual.
  2. Contract: an instruction carrying a block runs the block INSTEAD of
     itself, ghosts included (`Verifier.v`, the `Some b` branch), so the done
     seeds go in `ghost_after` of index 10, not `ghost_before` of 11 --
     muladd's tail places `build_i` the same way.
- **S1a VC side GREEN:** `valid_sub_loop` 13.4 s, `valid_sub` (the callee)
  3.0 s, `valid_s1a` (the whole program, callee as a block entered by the
  real `jal`) 0.1 s, under coqc; file 40.8 s / 4.9 GB. Two negative controls
  in the file (no block ⇒ fails; a post publishing a's secret limbs ⇒
  fails). The gate PASSED with the solver rule (2026-10-22 10:49, 24 end
  theorems axiom-clean, 76 min wall at GATE_JOBS=1). OPEN: the end theorem
  (Result file: `blkValid_of_seg_at` + `ValidCFGVerifierContract_intro` + a
  bridge with array memory), S1b.

- **ONE GENERATOR, 2026-10-22 (Emiel: "you should be able to do everything
  with the same contracts").** The separate callee API is GONE. There is one
  generator, `GenSegment.gen_seg_contract_at base base_a ex code fl regs
  extra_pre post`, with the exit a TERM; `gen_seg_contract … target …` is
  its abbreviation at `exit_of_off base target` (all 20 call sites
  unchanged; 5 `cbn [gen_seg_contract …]` lists gained `gen_seg_contract_at`).
  One faithfulness/validity pair, `GenCompose.blockFaithful_of_seg_at` /
  `blkValid_of_seg_at`, with a premise `Hex`: the precondition makes the
  exit a SyncVal -- the only exit-specific obligation (etable_rel), and not
  special to functions. Two lemmas discharge it: `seg_exit_sync_off` (offset
  exit, from the placement) and `seg_exit_sync_pub` (an exit made public by a
  leading `secLeak ex_a` in extra_pre, e.g. a return address).
  `blockFaithful_of_seg` and `blkValid_of_loop_seg` keep their signatures,
  re-proved through these. A function is just `gen_seg_contract_at … (term_var
  "r") … (secLeakvar "r" ∗ pre) …`. Spike VCs unchanged (14.0 / 3.1 / 0.1 s).

**GATE 1 CLOSED 2026-10-22** (Emiel): green + axiom-clean on light checks
(`sub_call_noninterferent`, `sub_call2_noninterferent`); the merge gate was
NOT run after `peval_sext` -- deferred to the plan's single final gate.

### Phase 2 — byte memory, the remaining parts (D3)
- `sb` at width 1 (`sep_contract_mem_write_value`, untested at width 1).
- Mixed width: a word array touched by `lw` in `montymul` and byte-wise in
  `br_ccopy`/memcpy. Spike S2: decide where the word⇄4-bytes view change
  happens — a ghost split/join annotation at the call site, or the callee
  contract stated over words with the split inside its own VC. Check
  `PLAN-byte-memory.md` §9 (ghost lemmas rejected there FOR LOADS; reasons may
  not carry over).
- `Layout.v` `Bytes` is rounded up to words (D22 TODO) — fine for D2's
  inputs, recheck once `encode` writes a byte-exact output.
- Callee contracts for `br_ccopy`, memcpy, memset, memmove (O1 decided here).
- GATE 2: `br_ccopy` over a word array, called from a word-accessing caller,
  end to end.

### Phase 3 — `br_i31_montymul` (riskiest loop shape)
- Three loops (outer `u`, 4-unrolled inner `v`, tail `v`), nested, 22
  `mul`/`mulhu`, a stack frame, calls to memset and `sub` ×2 (S1's result).
- Spike S3 first if not already exercised: a loop block nested inside another
  loop's body (check `PLAN-loop-rule.md` / `PLAN-loop-automation.md`; the
  merged examples have sequential loops only, as far as checked).
  CONFIRMED 2026-11-04 (reader survey): never exercised. Split (Emiel):
  - **3a** spike S3 on a TOY nested loop (`RsaSpikeNest.v`) — see HANDOFF.
    **3a RESULT (2026-11-04, phase-worker, DONE).** Files
    `Example/Rsa/RsaSpikeNest.v` (light: the toy, 3 VCs, 4 `Fail`
    controls) and `Example/Rsa/RsaSpikeNestValid.v` (HEAVY: the blocks'
    `blkValid`). The second file is new relative to the handoff, which named
    one file: `blkValid_of_*` live in `GenCompose.v` (Iris), and a light
    `Example/*` file must not require it (CFGVer/CLAUDE.md layering
    invariant); precedent `RsaCcopyGateResult.v` §1–2. Both files lie
    OUTSIDE `Results.vo`'s closure (phase-check skill list updated).
    - Toy as specified (below); registers u = T0, xu = T1, inner cursor =
      A3, v = A4, temp = A5 (only T0/T1 have aliases). 16 instrs; outer
      loop = instrs 1..14 (exit +56), inner = 5..11 (exit +28), `ret` at 15.
    - Inner contract `inRec`: d as done ++ rest at cursor r (both tag "dv",
      RsaMemset's shape), k done / c to go, `n = k + c` (MuladdParamLoopN's
      `T = k + n`), `T1 ↦ xu` named in inv AND post; post fixes c = 0, k = n.
      Ghosts: `take_first 4 4 "dv"` before the `lw`, `add_last 4 4 "dv"`
      after the `sw`.
    - Outer contract `outRec`: d whole (∃ values), x as rest (p, c, g) +
      done (p − 4, u, xe, stride −4) with `xv = rev xd ++ xr` (named);
      ghosts `take_first 4 4 "xv"` / `add_first 4 (-4) "xd"` around the
      `lw t1`, `empty_at 4 4 "dv" "dv"` after `li a4, 0` (the inner done
      seed), the inner loop as a BLOCK at outer index 4,
      `empty_elim 4 4 "dv"` before `addi a1` (index 11, the block's exit).
    - Function `fnRec` (`gen_seg_contract_at`, exit = return address):
      `clem_arrv_empty 4 (-4) "xd"` after `li t0`, the outer loop as a
      block at index 1, `flip` + `join` before `ret`; post: x with its OWN
      value xv, d with ∃ values.
    - VCs green FIRST try, all three: `valid_in_loop` 3.69 s (0.54 s
      interactively), `valid_out_loop` 1.15 s, `valid_fn` 0.09 s (coqc).
      File 23.2 s user / 4.9 GB; the heavy file ~12 s user / 7.6 GB.
    - `blkValid`: `in_loop_valid` (blkValid_of_loop_seg) →
      `out_loop_valid` (blkValid_of_loop_seg, LV = `out_annot` with
      `MkBlkAnnotV _ in_loop_valid` at index 4) → `fn_valid`
      (blkValid_of_seg_at, LV with `out_loop_valid` at index 1). **The
      spike's soundness question is answered: a loop block inside a loop
      body needs nothing new** — no new lemma, no change to GenCompose,
      Adequacy, executor or solver; the erase/code premises are
      `reflexivity`. The framing across the inner block (PLAN-loop-
      automation F1) is the ordinary block frame: x's chunks and the outer
      counters are simply not in the inner contract.
    - Negative controls (all rejected): (1) inner bound from secret `t1`;
      (2) `xu` stored into a PUBLIC d (twin with xu public ACCEPTED,
      `valid_in_loop_xupub`, so the rejection is the store); (3) function
      post claiming d unchanged; (4) outer loop without the inner block.
    - Traps: two paren-count slips (vos); `in_inv` clashes with stdlib
      `List.in_inv` in the heavy file (renamed `inner_*`); pet OOMs
      (7.6 GB) opening the heavy file, built with `make` instead.
    The toy, as handed off:
    **The toy (hand-authored; shape fixed, register choice free).**
    ```
    # a0 = d (len words, secret values), a1 = x (len words, secret values),
    # a2 = len (public), ra = return address
            li   t0, 0              # u
    outer:  beq  t0, a2, done       # OUTER loop head
            lw   t1, 0(a1)          # xu = x[u], secret, carried in a register
            mv   t2, a0             # inner cursor over d
            li   t3, 0              # v
    inner:  beq  t3, a2, idone      # INNER loop head
            lw   t4, 0(t2)
            add  t4, t4, t1
            sw   t4, 0(t2)
            addi t2, t2, 4
            addi t3, t3, 1
            j    inner
    idone:  addi a1, a1, 4
            addi t0, t0, 1
            j    outer
    done:   ret
    ```
    It mirrors montymul's nesting: inner loop over the whole of `d`, outer cursor
    over `x`, a secret value read in the outer body and used in the inner loop.
  - **3b** montymul's two inner loops (`.LBB0_5` 4-unrolled, `.LBB0_9` tail)
    as loop contracts; in-place shift `d[v] := f(d[v+1])`.
    **3b RESULT (2026-11-04/05, DONE; commits `65eecb01`, `4463953f`,
    `d53bf49e`).** File `Example/Rsa/RsaMontymul.v` (light; S4..S11 added
    to `Tables.v`). `mmt_instrs` 26 (`.LBB0_9`, exit +104), `mmq_instrs` 96
    (`.LBB0_5`, exit +384), generated by `asm_to_ast.py --tables-aliases`
    from `.s` snippets (the objdump route was down: BearSSL git 502).
    - Shared: `mmCtx = [q; eY; eM; eD; yE; mE; dS; T; xu; fm; VY; VM]`;
      `mm_arrays c k …`: y as rest `"yv"` (c, end eY) + flipped done
      `"yd"` (stride −4, k, end yE), m likewise (`"mv"`/`"md"`), d as done
      `"dd"` (from dS, k) ++ one-cell WINDOW `"dw"` ++ rest `"dr"` (memmove
      (b)'s pattern). y, m NAMED (`VY = rev yd ++ yr`, D13); d overwritten,
      ∃. NB the window starts at d[0], the HEADER slot: montymul writes
      d[v] for v = 0.. and restores d[0] = m[0] after the outer loop.
    - Tail loop `mmtRec`: ∃ c k; S8/T6/T5 = `ln_back e c 0` (POINTERS),
      T2 = eD, T3 = xu, T4 = fm, A3 = mask31; `mm_bounds` (c, k, k+c <
      2^30, T = k + c), c ≠ 0; post c = 0. `valid_mmt_loop` 29.8 s.
    - Unrolled loop `mmqRec` (ctx `mmqCtx = mmCtx ▻ L4 ▻ R`): ∃ c k BARE;
      S8/S9/T6 = `ln_back e c 4` (offset 4!), **T5 = k (a COUNTER here, a
      pointer in the tail loop)**, A1 = L4, A2 = −1; `R <u c`,
      `unroll_cong 4 c R`, `T = L4 + R`, `R <u 4`; post c = R.
      `valid_mmq_loop` **361 s, file 499 s / 9.9 GB** (8 min per build).
    - Scratch (∃, overwritten): T0, S0, S1, S11, X1, S10 (= the carry
      `cy`, which the outer latch reads: ∃ is fine, it is secret data).
    - LESSON (cost ~1 day): the first unrolled invariant counted trips j
      (c = 4j + R). j occurred only under ×4/×16, so the back edge never
      instantiated the next j; every leaf with ?j failed after all closers
      → 11 GB kill. Fix = bare counts + the congruence fact. General
      support (commit `4463953f`): `bv_lin` reads any ones-mask
      (`rw_land_ones`), `unroll_cong` (MuladdParamLoopN), lint
      `unbare_exists` (`Example/InvLint.v`; `mm_lint` checks all four
      montymul assertions), rule in `cfgver-contracts`.
    - Negative control (untracked `ZZMmqNegCtl.v`, not in the tracked file:
      +~2.5 min per build): without `unroll_cong` the VC fails (127 s),
      first leaves `c−1`, `c−2`, `c−3 ≠ 0` (no room for the 4 reads).
    - Cost shape (probes): within one trip, vm_compute + solve_vc grow
      ≈ quadratically with the number of unrolled copies (8 / 12 / 32 /
      70 s for 1–4). If the outer loop makes this a problem, cut the trip
      into 4 step blocks (one template instantiated per copy).
  - **3c** the outer loop with both inner loops as blocks, then the function
    (memset before, `br_i31_sub` ×2 after, S1b's shape) + GATE 3.
  Listing facts (2026-11-04, `listings/{hardened,unmodified}/i31_montmul.s`,
  byte-identical): every conditional branch tests a public length or counter.
- GATE 3: callee contract valid, cost per VC recorded.

### Phase 4 — the Montgomery helpers + the rejection demo (D4)
- `br_divrem`, `muladd_small` as a callee (re-cut the existing D/G/I/K/M/N
  segments with add/sub/divrem/memmove as calls instead of inlined),
  `to_monty`, `from_monty`.
- Rejection demo: the unmodified `muladd_small` q-step's VC fails, with the
  failing residual recorded (expected: `secLeak` on the top modulus limb —
  see `secret-data-walls`).
- GATE 4.

**Survey (2026-11-16, branch `issue/rsa-muladd` off `2c48ea93`).**
- "Re-cut" is not literal. `Example/Muladd/*` verifies the LTO build: 301
  instructions with every callee inlined, m's limbs PUBLIC, mlen ≥ 3.
  RSA's per-file `muladd_small` (`listings/hardened/i31_muladd.s`) is
  different code: 166 instructions, its own register allocation, and the
  callees as real calls. The mapping is:
  - D/D0 → two `memmove` calls (contract (b), overlapping shift, exists);
  - G → `br_divrem` (50 instructions, a leaf, one loop of G's shape), at
    two call sites;
  - K → `br_i31_add` (new, the twin of sub);
  - M → `br_i31_sub` (tag-parametric `subSpec`, exists).

  Only I, the q-step loop, stays inline, on the `LoopN` template. New files
  go in `Example/Rsa/`; `Muladd/*` is left as it is.
- In RSA, m is the PRIME: its limbs are secret and its header is public. The
  muladd_small contract takes m that way. A public-m caller still satisfies
  it, and framing keeps the caller's publicness.
- The unmodified per-file build has TWO secret branches, and the hardened
  build has neither:
  - `bne s8, s3`: the q-step's `EQ(hi, b0)`, Table 11;
  - `beq a4, a7`: inside the q-loop, tb's compare.

  `br_divrem`, `to_monty`, `from_monty`, add and sub are byte-identical in
  the two builds (add and sub differ only by empty `#APP` markers).

**Decisions (Emiel, 2026-11-16).**
- **D6 — order: riskiest first.** The order is: divrem + add →
  muladd_small (hardened) → rejection → to_monty → from_monty.
- **D7 — rejection demo: BOTH branches, pinpointed.** Each branch's VC
  fails under `Fail`. The failing residual is recorded via the debug-leaf
  recipe (`ZZMontymulFnDbg.v`).
- **D8 — no montymul end theorem and no merge before Phase 4.** Work
  continues on `issue/rsa-muladd`.
- **D9 — muladd_small's domain: FULL, 0 < h < 2^16** (as sub/montymul).
  The 1-limb path (h ≤ 31: divrem with its out-cell at sp+20, x[1]
  written) is covered, not refuted; callers need no extra premise.
- **D10 — muladd_small as SEGMENT BLOCKS**, not one monolithic VC
  (montymul's valid_fn was 422 s and a debug run cost the whole VC). The
  straight-line code is cut into `ExitOff` segment blocks (entry → divrem
  per path; the post-loop ctl + add + sub tail), each a small VC; the
  function VC composes blocks.

**Steps.**
- **4a `br_divrem`** (`Example/Rsa/RsaDivrem.v`). A function contract via
  `gen_seg_contract_at … (ExitRet "r")`, register-only, with its k-loop as
  a loop block (MuladdParamLoopG's invariant as the model). `hi`, `lo` and
  `d` are secret, and the `*r` out-cell is secret.
- **4b `br_i31_add`** (`Example/Rsa/RsaAdd.v`). Mirrors `RsaSpikeSub.v`'s
  tag-parametric `subSpec`.
- **4c `muladd_small`, hardened**: the linked listing (muladd + divrem +
  memmove + add + sub), the q-loop on `LoopN`, the function contract with
  callees as blocks, callee VCs at its tags, and the blkValid chain
  (`withBlksV`). Split light VC / heavy validity files as for montymul.
- **4d rejection** (D7): DONE (`Example/Rsa/RsaMuladdReject.v`, light).
  One `Fail` per branch on the unmodified linked listing, each with an
  ACCEPTED public twin over the same code, and each with exactly ONE
  failing leaf (debug-leaf recipe):
  - `bne s8, s3` (function index 127): `secLeak (bop.neq hi b0)`, hi =
    x's top limb (S8), b0 = m's (S3), both secret RelVals.
  - `beq a4, a7` (160): `secLeak (bop.eq m[u] ((x[u] - ((cc + lo(m[u]*q))
    & s5)) & s5))`, the m limb against the limb just stored.
  The q-loop is rotated in this build, so its block's head is the latch
  half (141) and its exit (91) lies before the block.
- **4e `to_monty`**: DONE (`Example/Rsa/RsaTmont.v`, `RsaTmontValid.v`).
  The loop is a do-while with a public count; its contract needs no fact
  about the count, and muladd_small's contract is used as it is.
- **4f `from_monty`**: DONE (`Example/Rsa/RsaFmont.v`, `RsaFmontValid.v`).
  Emiel 2026-11-16: a new inner invariant in montymul's vocabulary (`mm_d`,
  `mm_bounds`; RsaMontymul.v unchanged), m0i SECRET, full domain
  0 < h < 2^16. FOUR VCs, not the three discussed: the rotated outer loop
  needs montymul's cut (inner loop 40..59; body 24..60 with the inner loop
  at 16; loop 21..60 = latch + body as a block; the function with the
  loop at 21, the body at 24 (the prologue jumps into it) and br_i31_sub
  at 75). The body cuts x into done/window/rest and m at 1 (`split` on
  t2 = 1) before `beq n, 1`, so both paths reach the latch in one shape;
  the latch's `sw` merges both back.
- GATE 4: every function contract valid (blkValid), both rejections
  recorded, and the §5 cost rows.

### Phase 5 — `br_i31_modpow_opt` (main milestone, publishable alone)
- Six loops, nesting depth 3 in its own code once callees are blocks
  (`while` → {squaring `for i<k`, lookup `for u` → `for v`}), window table
  `33·mwlen` words walked by `base += mwlen`.
- Statement: `x`, `m` i31 with public header and secret limbs, `e` secret
  bytes with public `elen`, `m0i` secret, `tmp`/`twlen` scratch, public.
- GATE 5: `modpow_opt_noninterferent` axiom-clean, ∀ length.

**Survey (2026-11-17, listing `listings/hardened/i31_modpow2.s`, 253
instrs; the unmodified listing is IDENTICAL — the patch does not touch
modpow).**
- Its own code is constant time: all 18 conditional branches are public
  (window-size chain `bgeu a6,·` on twlen; `beqz s7` elen; `bge s6,s10`
  acc_len vs win_len; the u-loop `beq a0,s9` vs `1<<k`; the v-loop pointer
  bound `bne a3,s2`; the latch `bgtz s6` / `bnez s7`). `mask = -EQ(u,bits)`
  is `xor; snez; addi -1` on secret data (as hardened muladd's EQ);
  `NEQ(bits,0)` is `snez` → br_ccopy's secret ctl.
- 13 calls: to_monty ×2 (one per win_len path), memcpy ×3, montymul ×3,
  memset ×2 (inlined `br_i31_zero`, count `((h+31)>>3)&-4` = montymul's,
  so `clem_arrv_of_bytes_al` applies), muladd_small ×1 (`x, 0, m`), br_ccopy,
  from_monty. Raw `lw 0(m)` reads → `asn_in_range_at m`.
- Window precompute `.LBB0_8`: do-while, `montymul(base+mwlen, base, x)`
  (three distinct arrays), exit test `u >> win_len = 0`. The slot stride is
  the PADDED mwlen (`mwlen += mwlen & 1`); memcpy lengths are the UNPADDED
  word count ×4 — each slot has a never-written padding word.
- Squaring loop `.LBB0_18`: `montymul(t1, x, x)` — x and y ALIAS. Phase 3's
  `RsaMontymulFn.fn_pre` owns `fn_limbs "xv" x` ∗ `fn_limbs "yv" y`, two
  disjoint chunks, so the stock contract cannot be used here.
- Link layouts conflict: each Phase 3/4 function was proved for its OWN link
  with sub at a fixed distance (`skipn 75 fm_instrs`, `skipn 237 fn_instrs`,
  `skipn 264 ms_instrs` = `sub_instrs`, `skipn 23 tm_instrs = ms_instrs`);
  jal immediates fix those distances, and one `ld` link has one sub.

**DECIDED 2026-11-17 (Emiel), D11–D14:**
- **D11 — link with per-caller COPIES.** The modpow binary is
  modpow ++ to_monty family (`tm_instrs` = tm ++ muladd ++ divrem ++
  memmove ++ add ++ sub) ++ montymul family (`fn_instrs` = mm ++ memset ++
  sub) ++ from_monty family (`fm_instrs` = fm ++ sub) ++ memcpy ++ br_ccopy,
  linked from symbol-renamed object copies. Every proved block is reused
  unchanged at its offset; modpow's direct muladd_small / memset calls
  target the copies inside the tm / mm families. Paper caveat: a real
  linked binary, not plain `ld`'s (sub ×3).
- **D12 — a SQUARE VARIANT of montymul** (same code, second contract, one
  array for x = y): rejoin x's done/rest cut before the inner-loop blocks,
  re-cut after; new outer-body, outer-loop and function VCs; the inner
  loops reused.
- **D13 — FULL domain**: ∀ twlen, both the `win_len = 1` path and the
  2..5 path, loop bounds `1 << k` symbolic; 0 < h < 2^16 as the callees.
  muladd's `x + 8 <= maxAddr` (to_monty's `tm_x_range`) is carried forward
  (Emiel, 2026-11-17: not investigated now).
- **D14 — the window table is ONE flat, secret, value-untracked word array**
  over tmp, cut at the cursor into done / current slot / rest as
  from_monty's body does. Slot headers are never read (the lookup copies
  limbs v ≥ 1 only; t2's header is re-set by `br_i31_zero` each trip).

**DECIDED 2026-11-17 (Emiel), D16–D17 (5c survey):**
- **D16 — the symbolic slot stride: a PRODUCT invariant.** The u-cursor
  moves by `s11 = 4·mwlen` (the first loop with a non-literal stride; 5e
  has it too). The table is cut into done "td" / slot "ts" / rest "tr"
  (D14) with rest count `kr = mwlen *ᵇ (s9 − u)` and `kd + kr = K`.
  peval's bv ring normaliser makes the latch's `kr − mwlen` syntactic;
  the split's `mwlen ≤u kr` is nonlinear and gets a LOCAL closer arm in
  the lookup file (Z + nia; bounds mwlen < 2^12, s9 ≤ 32). Rejected: a
  split-ready ∃ (more disjuncts), a symbolic-stride arrv (theories change).
- **D17 — 5c's scope: 4 VCs.** v-loop (mp 193..203, exit 204), u-body
  (190..204, exit to the latch 187), u-loop (187..204, body block at 3,
  exit 205), and the lookup's ENTRY segment 181→205 (clamp `s9 :=
  max(1<<k, 2)`, `u := 1`, `a1 := 12(sp)`, `j 190`), so 5f fires one block.
  The v-bound is the PADDED mwlen: the v-loop also reads each slot's
  never-written padding word (fine: the table is owned whole, secret).

**DECIDED 2026-11-17 (Emiel), D18–D19 (5d):**
- **D18 — x's header is an ENTRY parameter `hx`.** Pre `x ↦ₘ hx`, post
  `x ↦ₘ h`: the caller's x arrives with any header, every trip leaves it
  h (memcpy copies t1's, which montymul wrote). t1's header `hd` likewise.
- **D19 — of_bytes' bound `t_mw h <u 2^30` as an invariant fact,
  discharged by the caller.** SUPERSEDED by 5d's build (Emiel: "drop
  it"): the solver derives it from the shift `(63 + h) >> 5` alone, and
  `t_mw h ≠ 0` (take_first) from `0 <u h`; both facts are gone from the
  invariant, the callers owe neither.

**Steps (risk first, as D6):**
- **5a** the linked listing (D11): harness + families in the order above,
  `skipn` slice examples for every family and for memset/memcpy/ccopy;
  check that Phase 2's memcpy/memset/br_ccopy contracts are stated over
  exactly the code that lands in the link.
  **5a RESULT (2026-11-17, DONE, GREEN).** `tools/bearssl/link_modpow.sh
  <out>` assembles the COMMITTED `listings/hardened/*.s` + `spike/*.s` (no
  BearSSL / picolibc checkout needed — the earlier links did the same),
  `llvm-objcopy-18 --redefine-sym br_i31_sub=br_i31_sub_{tm,mm,fm}` on one
  sub copy per family and on its caller (muladd / montymul / from_monty;
  sub is the ONLY shared function), `ld.lld --relax -Ttext=0`. All calls
  relax to `jal` (no `auipc` left). New inputs: `spike/harness_modpow.s`,
  `spike/{memset,memcpy}_picolibc.s` (transcribed from `msf_instrs` /
  `mcf_instrs`, as `memmove_picolibc.s` was; the slices below check them).
  Listing `listings/linked/modpow_linked.{dis,v}` (964 instrs).
  `Example/Rsa/RsaModpowLink.v` (light, in `_CoqProject` after
  `RsaFmontValid.v`): `mpm_instrs`, `mp_instrs` (= skipn 2, 962),
  `mpo_instrs` (modpow's own 253), `mp_at_*` indices, and eq_refl slices:
  tm 253 = `tm_instrs`, muladd_small 276 = `ms_instrs`, mm 569 =
  `fn_instrs`, memset 799 = `memset_instrs`, fm 835 = `fm_instrs`, memcpy
  939 = `memcpy_instrs`, ccopy 948 = `ccopy_instrs` (suffix). Since
  `mfSpec`/`ccfSpec_g` are stated over `memcpy_instrs`/`ccopy_instrs`, the
  Phase 2 contracts are over exactly the linked code. `make` 36.7 s,
  4.76 GB (incl. a stale `RsaMemcpy.vo` rebuilt first).
- **5b** montymul square variant (D12) — the riskiest; RsaMontymul scale
  (~10 min, ~10 GB). Light file + heavy validity file.
  **D15 (Emiel, 2026-11-17) — the square shape: ONE WHOLE array, a LOCAL
  cut.** x = y is one array (tag "yv", value VX) through the body, outer
  loop and function contracts; `A0 ↦ u` + counter facts replace x_state's
  done/rest arrays. x's single read (body index 3, `lw x[u+1]`) is cut
  locally: `split "yv" "ya" "yb" A0` before index 0 (A0 = u), auto-open
  takes x[u+1] from "yb", `add_first "yb"` + `join "ya" "yb" "yv"` after 3;
  index 4 and the split at 9 / latch join as stock. The function loses its
  x ghosts at 29/203. (Rejected: D12 literal, keep x_state and re-cut in
  every latch.) Files: NEW `Example/Rsa/RsaMontymulSq.v` (light) +
  `RsaMontymulSqValid.v` (heavy), importing the stock pieces (`mmb_regs`,
  `mmb_scratch`, `mmb_facts`, `mmo_merge`, `fn_frame`, the inner blocks);
  the green stock files untouched.
  **5b RESULT (2026-11-17): DONE as D15, no admits.**
  - `RsaMontymulSq.v`: `valid_msb` (body; split "yv" A0 before 0,
    take_first "yb" before 3, add_first + join after 3), `valid_mso`
    (outer loop, msb at 5), `valid_fns` (function `fnsSpec`, the stock
    `fn_instrs`/fuel 120/`fn_regs`; pre `A1 ↦ x ∗ A2 ↦ x`, one
    `fn_limbs "yv" x h VX` kept in the post; ghosts 28/29/206 on "dd"
    only; blocks mso 48, msb 53, memset 230, sub ("dd","mv") 237).
  - `RsaMontymulSqValid.v`: `msb_valid`, `mso_valid`, `fns_valid :
    blkValid fnsBlk` by `blkValid_of_spec`, inner blocks and callees the
    stock `mmq_valid`/`mmt_valid`/`mfs_valid_dd`/`sub_valid_dd`.
  - The one obstacle: the split at 0 substitutes VX := ya ++ yb, so the
    stock take at 4 (`y`'s head) and the cut at 9 meet in a value CHAIN
    (`ya ++ (c::r) = c'::r'`, `c'::r' = y1 ++ y2`); no side is a variable,
    the solver substitutes neither, `rv_leaf` had no transitivity → 2
    leaves of `valid_msb` failed. Emiel: the fix goes into the SHARED
    `rv_leaf` (`MuladdParamClose.v`): a last arm `solve [congruence]` on
    the original leaf, tried only when the stock arms fail. Sentinels
    (phase-check): see the §5 row.
  - Cost (`-vok`, deps `.vos`): msb 70 s, mso 6.6 s, fns 431 s (stock
    `valid_fn` 422 s); RsaMontymulSq.v 719 s user / 11.5 GB peak;
    RsaMontymulSqValid.v ~18 s / 2.4 GB. The `.vo` chain (RsaMontymul →
    Outer → Fn → Callees → Valid → Sq → SqValid, ~40 min, ~11 GB peaks) is
    NOT built: both files are outside `Results.vo`'s closure (phase-check
    "Files the gate never builds"), so nothing builds them but an explicit
    make.
- **5c** the lookup: v-loop (depth 3, `t2[v] |= mask & base[v]`) and u-loop
  over the table with slot cuts (D14).
  **5c RESULT (2026-11-17): DONE as D16/D17 (light half), no admits.**
  `Example/Rsa/RsaLookup.v` (485 lines; requires Prelude, GenSegment,
  MuladdParamClose, MuladdParamLoopN, InvLint, RsaModpowLink):
  - `valid_vl_loop` (v-loop, mp 193..203, `ExitOff 44`): suffix form as
    LoopN/mmt — slot "ts" read-only, t2 "t2" overwritten, no ghosts;
    stock `solve_mb_vc`.
  - `valid_ulb` (u-body 190..204, exits to the latch, `ExitOff -12`, the
    RsaFmont rotated pattern): the cut `split "tr" "ts" "tr" S8;
    take_first "ts"` after 2, vlBlk at 3, `add_first "ts"` before 14.
  - `valid_ulo` (u-loop 187..204, `ExitOff 72`): ulbBlk at 3, latch merge
    `join "td" "ts" "td"` after 1; the exit needs nothing extra
    (solver substitutes s9 = u+1, auto-close's count0 empties "tr").
  - `valid_es` (entry segment 181..204, `ExitOff 96`): clamp, u := 1,
    a1 := 12(sp), seed `empty_at "tr" "td"` after 5, uloBlk at 6,
    ulbBlk at 9 (the `j 190` lands in the body).
  - **D16 as built, simpler:** no kd/kr variables — the counts are
    `m·(u−1)` (done) and `m·(s9−u)` (rest) directly, so the latch
    arithmetic is ring-syntactic through peval. Two LOCAL closer arms,
    tried after `rv_leaf` in a local copy of mb_search (`solve_lu_vc`):
    `lu_leaf` (`lu_split_le`, the split's `m ≤u m·(s9−u)`, Z + nia) and
    `lu_clamp` (on `li s9,2`'s path the solver has `2 ≤u s9 ∧ s9 ≤u 2`
    but not `s9 = 2`; `lu_ule_antisym`, subst, rv_leaf). Literal bv
    constants after vm_compute are not syntactically equal, so the arm
    matches `?c`/`?d` and closes by `exact` (conversion).
  - The stack cell `12(sp)` needs `asn_in_range_at` in es_pre
    (`unsigned x + 4 ≤ maxAddr`, GenSegment's cell read).
  - Controls (8, all fail): vl (c1) t2 claimed unchanged, (c2) no
    `c ≠ 0`; ulb (c1) no cut,
    (c2) no `u < s9`; ulo (c1) no merge, (c2) td count `m·s9`; es (c1)
    no seed, (c2) no `2 ≤u s9`.
  - Cost (`-vok`, deps `.vos`): vl 5.7 s, ulb 1.2 s, ulo 1.3 s, es
    10.1 s; controls 0.5–4.9 s; file 53.6 s user / 5.2 GB. The deps'
    `.vos` chain cost 411 s user / 6.75 GB (RsaTmont's sectioned proofs
    run under vos, ~100 s).
  - Heavy half (`RsaLookupValid.v`) NOT written: needs the real `.vo`
    chain (HANDOFF).
- **5d** squaring loop (`i < k`: 5b's block + memcpy block, view change).
  **5d RESULT (2026-11-17): DONE (light half), no admits.**
  `Example/Rsa/RsaSquare.v` (requires Prelude, GenSegment,
  MuladdParamClose, InvLint, RsaMemcpy, RsaModpowLink, RsaMontymulOuter,
  RsaMontymulFn, RsaMontymulSq, RsaSpikeSub LAST so its `t_end` shadows
  RsaMemcpy's):
  - `valid_sq : cfg_vc_loop sqBlk sq_annot`: one self-calling block, the
    loop mp 150..161 (exit 162), segment mp 150..947 (798 instrs: the
    callees must lie in the table, `blk_code_in`). Fixed `[q; sp; m; m0i;
    x; t1; h; v2; v6..v9; v11; VM]`, entry `[c; hx; hd]` (D18).
  - Blocks: 5b's `fnsBlk` at 419 (mp 569), `mfBlk "dd" "yv"` at 789 (mp
    939; t1 the source, x the destination). The VIEW CHANGE as two ghost
    lists on plain instructions: before 6 (`mv a0,s3`, after montymul)
    `add_first` + `to_bytes` for "dd" and "yv"; before 10 (after memcpy)
    `of_bytes` + `take_first` for both. Count `clem_x4 (t_mw h)` = the
    prologue's s4.
  - Invariant facts: `0 <u h`, `h <u 65536` (montymul's); NOT
    `t_mw h <u 2^30` nor `t_mw h ≠ 0` (solver-derived, D19 superseded);
    NOT `c ≠ 0` (partial correctness: c = 0 wraps and still calls itself).
  - Closer: a local arm `sq_chain` after `rv_leaf` in a local copy of
    mb_search (`solve_sq_vc`), 5c's precedent. Two leaves `vh = SyncVal h`
    (x's and t1's header after the round trip) reached through chains of
    RelVal equations (cons, regroup, memcpy's source = destination, the
    takes); the arm splits every RelVal equation into its projections and
    closes by congruence (5b's debug arm `ms_chain`). The shared rv_leaf
    is unchanged.
  - Controls (3, all fail): (c1) no to-bytes view change (memcpy finds no
    byte arrays), (c2) no `h <u 65536` (montymul's block not consumed),
    (c3) x's header claimed unchanged (`hx`). The first (c2), "no
    `t_mw h <u 2^30`", and its replacement "no `t_mw h ≠ 0`" both PASSED:
    that is how D19's redundancy was found.
  - Cost (`-vok`, deps `.vos`): `valid_sq` 168.9 s; controls 73.5 /
    251.8 / 252.7 s; file 707 s user / 10.0 GB.
  - **Qed STACK OVERFLOW on the default 8 MB stack (the tactic is fine).**
    Cause: the executor quantifies the instruction words as ONE variable
    `"w" ∷ ty.bvec (words_width n)` (Verifier.v `words_ctx`,
    `sexec_triple_addr`), 32 bits per instruction. After `vm_compute` its
    width is a UNARY nat, 25536 deep here (a probe found `ty.bvec 25536`
    under `Erasure.edemonicv` in the vm_computed goal), and the kernel's
    re-check of the cast recurses through it. Isolated probe (`mk (N.to_nat
    k)`, vm_compute, Qed): 6560 deep passes, 25536 overflows. Every later
    Phase-5 VC (5e–5g, the end theorem; ~950 instrs) is above the limit.
    FIX (Emiel): `scripts/coqc-stack.sh`, a 64 MB-stack coqc wrapper set as
    `COQC` by `Makefile.coq.local` (so make and gate.sh's build get it).
    Not covered: rocq-mcp's pet (an interactive Qed of these lemmas would
    overflow). REAL FIX, TODO after RSA: chunk the word variable (bounded
    width each) or keep its width from reducing; a theories/ change through
    VerifierRel/Adequacy (`words_of_env`).
  - Heavy half (`blkValid_of_spec sqSpec`) NOT written: needs the stale
    `.vo` chain (HANDOFF), and its Qed is the same size.
- **5e** precompute loop (`.LBB0_8`, stock montymul block, slot cuts).
  **Survey (2026-11-18).** mp 69..72 setup (`s9 := tmp + 12·m` = slot 2,
  `s2 := 3`), body 73..83: `montymul(s9, s8, s3, s0, s1)` (d = slot u,
  x = slot u−1, y = the program's x: three distinct arrays, the STOCK
  `fnBlk`), then `srl a0,s2,s10; s2++; s9 += s11; s8 += s11; beqz a0 → 73`
  (s2 = u+1, s10 = k = win_len ∈ 2..5); exit 84. Slot j at `eT + 4m(j−1)`
  (5c's layout; s8 starts at slot 1, the memcpy'd x). montymul owns d's
  header cell + limbs and only x's / y's LIMBS (`fn_limbs`), so each trip
  carves two padded slots into header / `t_limbs h` limbs / padding. No
  register holds m or `t_mw h` in WORDS (s2 was m, overwritten at 72):
  only `s11 = 4m` and `s4 = 4·t_mw h`, in bytes.
  **DECIDED 2026-11-18 (Emiel), D20–D21:**
  - **D20 — the table is a BYTE array inside 5e.** Counts in bytes
    (`s11·(…)`). Per trip: split at S11 twice (slot u−1, slot u), each
    slot split at S4 (header+limbs | padding), `of_bytes_any` (count
    `4·t_mw h`, 5d's) + `take_first` (the header); the reverse after the
    call. Catalogue lemmas only. The 5e post (bytes, `s11·(N−1)`) does not
    match 5c's word count `m·(s9−1)` syntactically: that conversion is a
    5f/5g task (`of_bytes_al` + a local arm, or restate). Rejected: bytes
    everywhere (reopens 5c), a byte-count split on word arrays (theories).
  - **D21 — the bound N is a FIXED VARIABLE with the fact `N = 1 << k`**
    (the caller proves it); `2 ≤u k ≤u 5`. Two local lemmas against N for
    the exit test: `shiftr a k = 0 → a <u N` (latch) and `shiftr a k ≠ 0 ∧
    a ≤u N → a = N` (exit).
  **5e SHELVED (2026-11-18, Emiel): tactic green, Qed blows up; file
  committed OUT of `_CoqProject`.** `Example/Rsa/RsaPrecomp.v`:
  - One self-calling block, loop mp 73..83 (exit 84), segment mp 73..834
    (762 instrs; montymul's STOCK `fnBlk` as a block at index 496). Fixed
    `[q; sp; m; m0i; x; h; eT; W; N; k; v5..v7; VM; VY]`, entry `[j]`
    (j = s2 = u+1). Table as three BYTE arrays "td" (done slots) / "sx"
    (slot u−1) / "tr" (the rest); ghost lists `pc_cut` after index 4
    (split "tr" at S11, both operand slots at S4, `of_bytes_any`,
    `take_first`) and `pc_back` before 6 (the reverse; x's slot joins "td",
    d's slot becomes "sx"). Values not tracked.
  - D21 as built, deviations: N is spelled `1 << k[4:0]` (the program's
    sll); the invariant has `N ≤u 32` instead of `2 ≤u k ≤u 5`; no `3 ≤ j`.
    The latch/exit lemmas ARE needed, stated on bv with `s : bv 5`:
    `pc_latch_core : x >> s = 0 → x <u 1 << s`, `pc_exit_core : j ≤u 1 << s
    → j >> s ≠ 0 → j = 1 << s` (both Qed).
  - The chain (vm_compute 46 s, solve_vc 118 s, hyp cbn 48 s; ~365 s CPU,
    9.2 GB) leaves ONE goal whose search hits 13 leaves: (1) split
    premise `W ≤u W·(N−(j−1))` → `pc_split` (`pc_split_le`, Z
    arithmetic); (2–9) `t_mw h <u 2^30` / `t_mw h ≠ 0` for both operands,
    left and right → `pc_mw` (clear every hyp mentioning `bv.shiftl`, then
    `rv_leaf`; 2.0–5.5 s each); (10–11) latch `1 + j ≤u N` from `0 = j >>
    k[4:0]`, (12–13) exit counts (td `W·(N−2)`, tr 0) from `j >> k[4:0] ≠
    0` ∧ `j ≤u N` → `pc_shift` (restricted cbn keeping the shifts folded,
    RelVal eqs to projections, the core lemma, N generalized opaque, then
    `rv_leaf`; verified in rocq-mcp on reconstructed leaves only).
    Why the arms: `rv_leaf`'s blanket `cbn in *` hangs (> 490 s) when
    `bv.shiftl [bv 1] (bv.vector_subrange 0 5 k)` on a symbolic k is in
    scope; the restricted cbn takes 7 ms.
  - **THE OPEN PROBLEM.** `Time solve_pc_vc` succeeds (454.4 s / 460.9 s
    CPU in two runs); the `Qed` then ran ~930 s more CPU, peak 13.3 GB RSS
    + ~32 GB swap, 0 available, killed (exit 143). Controls c1–c4 never
    ran. Cause NOT diagnosed. Suspects: (a) `pc_shift`'s `cbn … in *` /
    `change` casts on hyps holding the symbolic shift, which the kernel
    may unfold (the rv_leaf hang's mechanism); (b) `pc_mw`'s rv_leaf
    (less likely: shift hyps cleared first); (c) the chain's own Qed
    (never reached before; 5d's Qed was cheap, but 5d has no shift).
    NEXT STEP when resumed: one probe run wrapping each leaf closer in
    `abstract` with `Time`, so the kernel checks each leaf at once and the
    log names the culprit (all 13 cheap ⇒ (c)); RSS watchdog ~12 GB.
  - Out of the build because any `make`/gate run would hit that Qed and
    swap the machine. Not compiled during the refactor, so a rename of
    `rv_leaf`, `mb_eq_evar`, `clem_arrv_*`, `SegSpec`, `fnBlk`, `fn_limbs`,
    `t_mw`, `clem_x4` … breaks it silently: grep it with the skills.
- **5f** the rotated `while` loop: window fetch (`lbu` from secret e),
  both `acc_len < win_len` paths, 5c/5d, montymul, br_ccopy keeping x[0]
  public (Phase 2's resync; CHECK its post says so for word arrays).
- **5g** the function: prologue (win_len chain, both paths, to_monty,
  x := 1 via memset + store + muladd_small), the loop, from_monty; plus
  the heavy validity file.
- **5h** GATE 5 end theorem — statement design WITH Emiel first (memory
  picture, define-before-use), then the Result file.

### Phase 6 — remaining helpers for the core
- `ninv31` (straight line), `rshift`, `bit_length`, `decode`,
  `decode_reduce`, `reduce`, `mulacc`, `encode`, `add`.

### Phase 7 — the core (`br_rsa_i31_private` after the second decode)
- Statement design WITH Emiel first (memory picture of the `tmp` slots,
  define-before-use): O2 decided here.
- GATE 7: end theorem, axiom-clean, both builds reported (unmodified fails
  in `muladd_small`).

### Phase 8 — writeup
- The timing table (§5), the per-function VC costs, the finding of §1.3.2.

Stretch, not planned: (a) the ARM7TDMI MUL-latency model (branch
`issue/mul-latency-leak`), where BearSSL's own `BR_CT_MUL31` variant is the
expected pass and the default `MUL31` the expected fail; (b) the strip/decode
prologue with a statement for "secret, known bit length" (revisits D2);
(c) `br_rsa_i31_public` (all public — NI is trivial, not worth it).

### Rough size

≈20 callee contracts and ≈35 loop contracts (counted from the C source:
modpow 6, muladd_small ~6 segments, montymul 3, from_monty/mulacc/reduce 2
each, the rest 1). Existing per-loop VC costs for comparison: muladd loops
K (`br_i31_add`) 21.4 s / 4.94 GB, M (`br_i31_sub`) 19.2 s / 4.94 GB
(PLAN-muladd-composed). No estimate is made for authoring time — that is
what §5 is for.

---

## §5. Timing protocol and log

Emiel wants both the RUN TIME of the proofs and the TIME TO WRITE the
annotations. Per step, record:

| column | how |
|---|---|
| start / end | `date -Iseconds` at the first and last tool call of the step |
| wall | end − start, minutes |
| wait | time spent in compiles/VCs inside the step (sum of their wall) |
| authoring | wall − wait — the annotation/spec/proof-writing time |
| VC CPU / peak RSS | `/usr/bin/time -f '%U %M'` on the file's `coqc`, or rocq-mcp's reported time; RSS in GB |
| annot LOC | lines of contracts, loop specs, invariants, glue added (`git diff --stat` on the phase's files, excluding the `*_instrs` lists, which are generated) |
| attempts | failed VC/compile attempts before green |
| user | time waiting on Emiel (questions), excluded from authoring |

Caveat to state in any writeup: authoring is MY wall-clock (an LLM session),
not a human's; LOC and attempts are the more transferable measures.

### Log

| date | step | start | end | wall | wait | authoring | VC CPU / RSS | annot LOC | attempts | notes |
| 2026-11-18 | 5e the precompute loop, SHELVED (D20 byte table, D21 N fixed; `RsaPrecomp.v`: one self-calling block over mp 73..834, stock fnBlk, ghost lists `pc_cut`/`pc_back`, local arms `pc_split`/`pc_mw`/`pc_shift` + `pc_latch_core`/`pc_exit_core`; Qed blows memory, out of `_CoqProject`) | 11:56 | 23:15 | ~680 (incl. a power loss ~22:00 and idle) | most of it: many ~370–460 s chain runs (confirming runs, size probes ×3, step probe 218 s, leaves/arm probes ~405 s), plus the killed Qed run (1387 s user, 3481 s wall in swap) | not separable (power loss, idle) | tactic 454.4 s / 460.9 s CPU; chain ~9.2 GB; Qed > 40 GB (13.3 GB RSS + ~32 GB swap), killed | 372 (new file) | many (13 leaves found by probes; rv_leaf cbn hang on shiftl → pc_mw/pc_shift; Qed blowup open) | user: 5 questions (table view, loop bound, memory, stuck VC, shelve); controls never ran |
|---|---|---|---|---|---|---|---|---|---|---|
| 2026-10-21 | survey: prior work + clone | 18:13:32 | 18:14:50 | 1.3 | 0.1 | 1.2 | — | — | — | clone ~10 s |
| 2026-10-21 | survey: read C sources + infra | 18:14:50 | 18:17:21 | 2.5 | 0 | 2.5 | — | — | — | |
| 2026-10-21 | compile + shape table + branch audit | 18:17:21 | 18:18:52 | 1.5 | <0.1 | 1.5 | — | — | 0 | 18 files compile in seconds |
| 2026-10-21 | decisions D1–D4 | 18:18:52 | ~18:27 | ~8 | — | — | — | — | — | user time |
| 2026-10-21 | byte-memory status + write plan | ~18:27 | 18:31:02 | ~4 | 0 | ~4 | — | — | — | |
| | **planning total** | 18:13:32 | 18:31:02 | 17.5 | ~0.2 | ~9 | | | | + ~8 min user |
| 2026-10-21 | Phase 0 (build script, patch, listings, `--objdump`, GATE 0) | 18:34:12 | 22:37:29 | 243 | <0.5 | **not measured** | — | ~60 tool + ~70 script, 71 patch | 0 | an idle gap of unknown length (approval prompt or pause) sits inside this step; ~25 tool calls. From here on: a `date` stamp every few calls, so a gap is bounded |

| 2026-10-21 | Phase 1: read executor/soundness for calls (JALR, is_exit, blockSound, etable_rel) | 22:37:53 | 22:43:00 | 5 | 0 | 5 | — | — | — | |
| 2026-10-21 | Phase 1: `gen_callee_contract` + 3 GenCompose lemmas | 22:43:00 | 22:47:58 | 5 | 0.1 | 5 | heavy-chain rebuild 459 s wall / 356 s user / 7.4 GB (stale `.vo`s, one-off) | GenSegment +33, GenCompose +109 | 3 (name, `[%H _]` pattern, notation in `change`) | interactive checks 0.1 s each; pet OOMs replaying GenCompose to line 2300 |
| 2026-10-21 | Phase 1: S1a link + `--tables-aliases` + spike file | 22:38 | 22:51:21 | ~10 (interleaved with the above) | 0 | ~10 | deps 35 s / 4.6 GB | spike 181 lines (31 generated instrs), tool +~30 | 0 | |
| 2026-10-21 | Phase 1: loop VC | 22:57:05 | 22:57:51 | 1 | 0.15 | 0.6 | `valid_sub_loop` 9.2 s | — | 0 | green first try |
| 2026-10-21 | Phase 1: callee VC debugging (OPEN) | 22:57:51 | 23:09:42 | 12 | ~2 (2 debug compiles ~1 min each) | ~10 | VC construction ~11 s | — | 4 hypotheses refuted | stopped to report |
| 2026-10-21 | Phase 1: root cause (muladd comparison + harness) | 23:19:13 | 23:40:33 | 21 | ~14 (muladd tail rebuild + 2 probes, 23:20→23:37) | ~7 | — | probes only | 0 | waiting dominated |
| 2026-10-22 | Phase 1: explain the rule to Emiel | 07:42:40 | ~08:28 | — | — | — | — | — | — | user time |
| 2026-10-22 | Phase 1: solver rule v1 (prototype + port + build) | 08:28:27 | 08:41:17 | 13 | 5.75 (Solver.vo 345 s) | 7 | Solver.vo 345 s / 3.66 GB | Solver.v +161 | ~8 preamble attempts (Equations bullets, `&&` notation, implicit args) | prototyped under `zz_` names, all proofs checked before the build |
| 2026-10-22 | Phase 1: v1 does not fire -- diagnose, v2 (shared literal, hook before val-cancel) | 08:41:17 | 08:58:20 | 17 | 13 (deps 389 s + Solver.vo 388 s) | 4 | — | +~45 | 1 (`ring` not declared at generic width) | |
| 2026-10-22 | Phase 1: deps rebuild killed by the low-memory reaper; restarted at -j1 | 08:58:20 | 09:08:03 | 10 | ~8 | — | deps -j1 216 s / 4.9 GB | — | — | user approval in between |
| 2026-10-22 | Phase 1: still red -- 2nd cause (ghosts on a block instr are skipped), `(−1)·s` output form, v3 | 09:08:03 | 09:30:36 | 22 | 13 (debug dump 117 s, Solver.vo 365 s, deps 418 s) | 9 | `valid_sub` 6.2 s | Solver.v +~40, spike 4 lines | 2 (ARopp argument order, numeral `-1`) | |
| 2026-10-22 | Phase 1: whole-program VC + negative controls + file compile | 09:30:36 | 09:32:33 | 2 | 0.7 | 1.3 | file 40.8 s / 4.9 GB; VCs 13.4 / 3.0 / 0.1 s | spike +~70 | 0 | `valid_s1a` green first try |
| 2026-10-22 | gate #1 (solver rule) | 09:33:23 | 10:49:33 | 76 | 76 | 0 | 4569 s wall / 3442 s user / 10.0 GB (axiom probes) | — | — | PASSED, 24 theorems axiom-clean |
| 2026-10-22 | explain "why callee contracts differ" to Emiel | ~10:00 | ~10:20 | — | — | — | — | — | — | user time; Emiel: do it with one contract |
| 2026-10-22 | unify generators (gen_seg_contract_at, one lemma family) | 10:21:23 | 10:55:53 | 35 | 1.5 (GenCompose 34 s, spike 46 s) | ~33 | spike VCs 14.0 / 3.1 / 0.1 s, unchanged | GenSegment +~20 net, GenCompose ±~150 (callee lemmas deleted), 5 cbn lists, spike 6 lines | 0 | GenCompose and spike green FIRST try |
| 2026-10-22 | gate #2–#4 (unified generator): two reaper kills (MuladdParamVC 10 GB; axiom probes), heavy file built in between, last stage in the foreground | 10:54:51 | 13:19:41 | 145 | ~120 | — | MuladdParamVC 698 s / 9.1 GB; final gate 344 s / 9.8 GB | — | — | PASSED, 24 theorems axiom-clean; ~60 min of the window was a usage-limit pause |
| 2026-10-22 | Phase 1: S1a end theorem -- read handoff + templates, probe route A (VC via gen_prog_contract) | 13:24:55 | 13:28:06 | 3 | <0.1 | 3 | probe VC 0.2 s | — | 1 (missing solve_mb_vc import) | then the two decisions to Emiel |
| 2026-10-22 | Phase 1: S1a end theorem -- restate s1aRec, validity steps, statement, end theorem, gate list | ~13:29 | 13:46:14 | ~17 | ~2 (spike 46 s, Result compiles) | ~15 | spike file 29.4 s user / 4.9 GB; Result file 18.7 s user / 7.5 GB; VCs 13.5 / 3.0 / 0.1 s | spike ±~20, Result 330 lines (~200 proof) | 6 (notation `∗` out of scope, `secLeakvar` notation, `repeat_length` in two hyps, two `lia` on mismatched `bv.bin` width index -- fixed by `exact` up to conversion) | end theorem green on its FIRST full compile; axiom-clean |
| 2026-10-22 | Phase 1: S1b listing (clone, build, link, asm_to_ast) + caller contract + first VC run | 13:48:14 | ~14:05 | ~17 | ~1 | ~16 | — | spike2 ~120 | 1 (VC red) | |
| 2026-10-22 | Phase 1: S1b diagnosis (two coqc dumps: residual False, then DebugCFGVerifierContract → `sext r` exit miss) | ~14:05 | ~14:20 | ~15 | ~5 | ~10 | debug compiles ~1 min each | — | — | then explain to Emiel (3 options, then "why is the sext there") |
| 2026-10-22 | explain sext + options to Emiel | ~14:20 | 14:54:36 | — | — | — | — | — | — | user time |
| 2026-10-22 | peval_sext rule (preamble prototypes, Bitvector + PartialEvaluation edits) | 14:54:36 | 15:00:04 | 5.5 | 2.6 (3 builds) | 3 | PartialEvaluation.vo 46 s | Bitvector +15, PartialEvaluation +53 | 3 (Z_scope `m n : Z`, `I` for IsTrue, none in the proofs) | proofs first try after preamble |
| 2026-10-22 | rebuild light chain (Solver.v etc.) -j2 | 15:00:27 | 15:16:12 | 16 | 16 | 0 | 945 s wall / 1025 s user / 4.9 GB | — | — | S1a VCs unchanged 13.9 / 2.9 / 0.1 s |
| 2026-10-22 | S1b VCs green + negative controls; harness contract written during the rebuild | 15:00:51 | ~15:20 | — | ~0.3 | — | valid_sub2 6.8 s, valid_s1b 0.3 s; file 37.8 s user / 5.0 GB | spike2 ~210 total (51 generated instrs) | 0 | both VCs green FIRST try after the rule |
| 2026-10-22 | heavy chain rebuild -j1 (in background) + S1b Result file | 15:19:23 | 15:44:22 | 25 | ~19 (rebuild 1119 s) | ~6 interleaved | Result 21.5 s user / 7.5 GB | Result ~280 lines | 4 (`repeat constructor` overshoot, `repeat f_equal` on N, bv.unsigned_of_N_small missing, rewrite comma syntax) | axiom-clean |
| 2026-10-22 | Phase 2: O1 (explain + survey picolibc, pin 1.8.12, `picolibc.sh`, plan) | ~16:00 | 16:19:11 | ~19 | <0.5 | ~7 | — | script 30 | 0 | ~15 min of it user time (3 clarifying rounds: BearSSL has no mem*, which libc, why byte loops) |
| 2026-10-22 | Phase 2 step 2: `sb` width 1 (RsaSpikeSb.v: 3 VCs + 4 controls) | 16:19:11 | 16:23:53 | 4.7 | 0.5 (full compile 22 s) | 4.2 | VCs 0.08 / 0.04 / 0.10 s; file 15.9 s user / 4.7 GB | ~110 | 0 failed VCs; 1 control replaced (name-mismatch, not secrecy) | all green first try; one coqc-guard block (file appended after session start) |
| 2026-10-22 | Phase 2 S2: options + explanations (view change, mixed publicness, framing, value-carrying arrays) | 16:24 | ~16:45 | — | — | — | — | — | — | user time; decisions (a) call site, (b) arrv replacing arr, spike first |
| 2026-10-22 | S2-arrv v1+v4: Sig/IrisInstanceBinary arrv, 4 CLems, caller VC | 19:19:44 | 19:35 | ~16 (a gap 16:45→19:19 is idle, not counted) | ~8 (Sig→IrisInstanceBinary 188 s, Spec 44 s, light chain 76+94 s) | ~8 | v4 VC 0.56 s | Sig +12, IrisInstanceBinary +20, Verifier +75, spike ~110 | 4 (implicit `w`, block pre needs chunk_angelic, take_cons n≠0 premise, one `vos` round) | framing works; stock solve_mb_vc finds the cons witnesses |
| 2026-10-23 | S2-arrv v2+v3: bv lemmas + 2 peval rules (preamble prototypes), memcpy loop VC | ~13:50 | 14:27:29 | ~37 | ~17 (PartialEvaluation compile ~1 min, rebuild theories→light 889 s wall / 975 s user / 4.96 GB, spike files 58 s) | ~20 | valid_mc_loop 0.40 s, valid_cl 3.6 s (0.56 s interactively); files 44.5 s user / 4.9 GB | Bitvector +18, PartialEvaluation +70, spike +110 | 6 (Stdlib path, IsTrue import, noeqns blocks funelim, existT injectivity, cbn unfolds peval_binop', 3 paren-count rounds) | v3 green FIRST try once the rules existed; heavy chain red (clemSem) |
| 2026-10-23 | S2-arrv Iris soundness (4 step lemmas in preamble, 4 ValidLemma wrappers, interp count via of_nat) | 14:27:29 | 14:57 | ~30 | ~13 (IrisInstanceBinary chain 508 s user / 7.1 GB, Soundness deps 145 s, ShallowSoundness 28 s, SpecIris compile ×3 ~2 min each) | ~17 | — | SpecIris +230, IrisInstanceBinary ±4 | 7 (Stdlib/notation preamble ×3, cbn `in` syntax, of_Z_negate direction, length_zip name, skill-path-guard block, implicit args ×2) | pet OOM on SpecIris.v → preamble; heavy rebuild past SpecIris killed by the memory reaper |
| 2026-10-23 | heavy-chain rebuild (foreground, after the reaper kill) | 15:28:27 | 15:33:21 | 5 | 5 | 0 | EndToEnd 45 s / 7.6 GB; RSA Results 151 s user / 7.6 GB | — | 0 | green; VerifierRel..GenCompose had already been built by the reaped run |
| 2026-10-23 | arrv O1–O3 asked; O2 re-examined (Emiel: framing should do it) + probe ZZArrvPubTake.v | ~15:46 | 15:52 | ~6 | <1 (probe 0.05 s ×2) | ~3 (+~2 user) | valid_pt 0.05 s | probe 50 | 0 | plan §1.2 was WRONG: propeq is Leibniz on RelVal, plain take already yields public parts; arrv_take_first_pub dropped |
| 2026-10-23 | arrv Phase A: 10 CLems (take_last, nonempty, empty, empty_elim, lockstep, drop, flip, join, pad, split) + peval_rev + soundness (incl. pigeonhole length bound for pad), probe ZZArrvCatalogue.v | 15:52 | 16:58 | ~66 | ~30 (PartialEvaluation 47 s ×2, theories→Spec+IrisInstanceBinary ~26 min mostly overlapped, light chain ~5 min overlapped, SpecIris 282+145 s, heavy chain 508 s / 7.7 GB) | ~36 | probe VCs all < 1 s; SpecIris 137 s user / 8.9 GB | Verifier +~130, SpecIris +405, PartialEvaluation +27, probe ~150 | 3 builds (PartialEvaluation ssreflect-vs-std rewrite, probe seed plain-vs-angelic chunk + loop-VC ∃ artifact, SpecIris implicit args) + ~12 interactive (lia/ring hidden-index atoms) | pad needed a design choice (Emiel: bound lemma over exact count); everything else as drafted |
| 2026-10-23/24 | arrv Phase B: uop.regroup (generic list op; fixed-type op breaks Terms' Equations), bv.le_bytes, clem_arrv_to_bytes/of_bytes (+ k <u 2^30, found while proving), soundness, GATE B probe ZZArrvWords.v | 17:05 | 01:50 | ~159 active (a ~6 h gap 19:15→01:09 during the Solver.vo build is a machine suspend, not counted) | ~55 (Bitvector→Terms ~4 min, Solver.vo ~6 min est. [wall polluted by the suspend], theories→IrisInstanceBinary 970 s / 865 u, light chain ~5 min, SpecIris 333 s / 299 u / 9.1 GB, heavy chain 480 s / 402 u / 7.8 GB) | ~104 (incl. 3 user decisions) | valid_w 4.6 s; probe VCs < 1 s | Bitvector +11, UnOps +24, Terms +10, Solver +5, Verifier +~35, SpecIris +230, probe ~85 | 2 builds (Solver position-mode timeout → blind build OK; none failed) + ~20 interactive (implicit args ×3, lia/ring hidden-index atoms ×6, simpl over-unfolding) | decisions D6 pattern-form of_bytes, D7 count 4·k, D8 generic regroup; of_bytes needed a bound the plan had not foreseen |
| 2026-10-24/25 | arrv Phase C (D12 positional V, D13 value tracking): GenSegment data_spec/gen_data_at/gen_prog_contract, EndToEnd data_vals + ImplPre, GenProg bridge, LoopN arrv+VM, RSA spikes + Results, GATE C | ~09:58 | ~09:55 (+1 day) | ~3 h active (wall includes a ~23 h machine suspend during a Fail control) | ~35 (GenSegment 600 s TIMEOUT = the Subst-instance hang, then 2 min; EndToEnd ×3 ~4 min each; GenCompose, GenProg, LoopN; spikes 2×~2 min; probe ~2 min) | rest | valid_sub_loop 13.0 → 36.6 s, valid_sub 3.2 → 22.4 s (matched baseline ZZArrvCost.v), valid_s1a 0.1, valid_sub2 6.7, valid_s1b 0.3 | GenSegment ±~90, EndToEnd +~250 −~150, GenProg ±~60, LoopN ±~40, spikes ±~60, probe ~330 | ~25 interactive (instance-mismatched inst rewrites ×6, implicit args, String.length shadowing in a preamble) + 4 builds | 2 user decisions (positional V; track values) + 1 (accept the cost) |
| 2026-10-25 | arrv Phase D step 1: RsaSpikeSb ported (memset + memcpy bodies); valid_cpy exposed the unsplit-secLeak-after-substitution bug; traced (mem_read `secLeak inv` → solve_evars literal assert blocks the hoist; angelic same-shape arrays too); 2nd-replay fix tried + reverted; solver fix `ResimpSecLeak` (prototyped + proved in preamble, Solver.v) | ~09:50 (not stamped; RsaSpikeSb.v written 09:56:51) | 10:58:39 | ~68 | ~19 (baseline compile 0.3 min; Solver.vo 298 s FAILED on implicit args + 360 s; closure → RsaSpikeSb 437 s / 5.0 GB, 18 files) | ~49 incl. 5 user decisions | valid_sb_sec 0.080 → 0.281 s (0.103 s interactively), valid_sb_pub 0.035 → 0.041 s, valid_cpy 0.091 → 0.122 s (matched: old file compiled against the same build before the port) | RsaSpikeSb +50 −37, Solver +112 | 1 build (Local Set Implicit Arguments, absent from the preamble) + ~12 interactive (dependent-index destruct, unification reducing peval → timeouts ×3, flaky `now`) | the rule is secLeak-only by decision; the full rebuild is deferred to the Phase D/E gate, so other VCs have not yet seen it |
| 2026-10-25 | re-verify the green arrv set against ResimpSecLeak (heavy chain, GenCompose/GenProg/EndToEnd, LoopN, RsaSpikeArrv, RSA spikes + Results, 4 ZZArrv probes) | 11:10 | 22:31 | ~5 active (wall includes a ~10.5 h machine suspend inside RsaSpikeSub.vo: 40084 s real / 105 s user) | 27 files, user ~27 min, peak 9.1 GB (SpecIris); ZZ probes ~1 min | ~5 | UNCHANGED within noise, matched (same build): o_valid_sub_loop 13.2 s, o_valid_sub 2.9 s, nv_valid_sub_loop 31.7 s, valid_sub_loop 36.9 s, valid_sub 23.6 s, valid_sub2 6.8 s, valid_cl 3.7 s, valid_mc_loop 0.39 s, valid_w 4.7 s, valid_pt 0.05 s | 0 | 1 (hand-rolled coqc flags mangled `-arg "-w all"`; used rocq_compile_file) | all Fail controls still rejected; the solver rule is cost-neutral here |
| 2026-10-25 | arrv Phase D step 2: check_scalar (Loop1, Loop2, Param+VC, Ptr+VC, both Results); array values ∃ (no post mentions them); Param's `cs` restated as gen_prog_contract (Emiel) so its end theorem is one gen_prog_noninterferent, hand-written ImplPre deleted | ~22:33 | 23:14:36 | ~41 | ~6 (baselines 2 × ~25 s; Loop1/Loop2/Param/ParamVC×2/Ptr/PtrVC (51 s)/ParamResult 29 s / 7.7 GB/PtrResult 30 s / 7.7 GB; Instrs stale .vo rebuilt) | ~35 incl. 1 user decision | valid_l1 9.83 → 9.83 s, valid_l2 14.05 → 17.25 s (matched, coqc); valid_cs 8.9 s + Qed 3.7 s, valid_csp 16.6 s + Qed 11.5 s (no matched baseline: the old Param no longer typechecks) | +104 −140 over 6 files (ParamResult −87 +40) | 0 failed VCs; 2 tool slips (stale CheckScalarParamInstrs.vo; a guessed state id) | every VC and both end theorems green first try; ZZCspDebug.v (untracked) not ported |
| 2026-10-26 | arrv Phase D′: string tag on arrv (D14–D17) — Sig, IrisInstanceBinary, Verifier CLems, SpecIris, GenSegment, EndToEnd, RSA spikes, RsaSpikeSb, check_scalar, LoopN; rig ZZArrvTagged.v; diagnostics §7 | not stamped (Sig.v/IrisInstanceBinary last edited 14:09) | 15:49 | — (not stamped) | light chain + examples (one -j2 build, output truncated by tail); heavy chain to GenProg -j2 killed by the memory reaper while two Result files ran (~7.7 GB each); Result files -j1 4 × 16–22 s user / 7.7 GB | — | valid_sub_loop 36.9 → 14.8 s, valid_sub 23.6 → 3.4 s (cold, as shipped); LoopN warm 31.7 → 9.7 s (arr 8.6 s); surviving value ∃ 72 → 0 | +210 −197 over 14 .v files (Verifier ±150, SpecIris ±64) | 2 guard denials (skill-path-guard on Verifier.v Edit — an earlier Bash edit had bypassed it; skill-bash-write-guard on a SKILL.md) + 1 memory kill; no failed VC | prediction confirmed; every Fail control still rejected; 1 user decision (D17 per-array tags) |
| 2026-10-26 | arrv Phase D step 3: muladd on tagged arrv (LoopD/DAng/D0, I/K/M tags, Tail + hand_over from the LoopN records, sym6 → gen_prog_contract, Result → one gen_prog_noninterferent); 3 matched arr baselines ZZLoop{I,K,M}Arr.v | ~16:00 (not stamped) | ~18:30 (not stamped) | — | Instrs+LoopG 75 u, TailVC 388 u / 8.1 GB, MuladdParamVC killed once by the memory reaper during Qed (VC already closed, 375 u), rerun 533 u / 9.4 GB after Firefox closed; Result 4 builds × ~21 u / 7.7 GB | — | matched cold: DAng 5.77→5.76, D0 8.66→8.89, I 17.63→18.65, K 13.46→14.45, M 13.34→14.20 s; unmatched: TailVC 365→388 s, MuladdParamVC solve 483→366 s, file 657→533 s | +144 −165 over 9 muladd files (Result −110 +~50) | 0 failed VCs; Result 3 rounds (ssreflect `rewrite -`, cbn blocking bv.of_N, missing GenProg import); 1 watchdog self-match (pgrep -f) caught before it mattered | trusted statement unchanged; 1 user decision (restate via gen_prog_contract) |
| 2026-10-26 | arrv Phase E: delete arr (Sig, IrisInstanceBinary, 15 CLems in Verifier, −836 lines SpecIris keeping 9 shared helpers; skills + archive) + gate E | not stamped | not stamped | — | light chain Sig→SpecIris ~6 min (SpecIris 112 u / 8.7 GB); gate prebuild 75 files -j1 (MuladdParamVC 538 u, TailVC 375 u, InvMixColumns 135 u, BearSSLCheckScalarLoop1 130 u); gate.sh build no-op + hole scan PASSED, axiom probes KILLED by the memory reaper | — | unchanged | −~1000 lines | 0 build failures | merged into local KatamaranRel on Emiel's instruction without the axiom step |
| 2026-10-26 | Phase 2 resume: handoff, mem*/ccopy call-site survey, D5 questions | 18:34 | 18:39 | 5 | 0 | ~3 | — | — | — | +user time on 4 questions |
| 2026-10-26 | ccopy: bv-rule survey (Explore agent) → O4 (tag wall, not a missing rule); "why relval-pair" | 18:39 | ~19:00 | ~20 | ~2 (agent) | ~10 | — | plan only | — | 2 user decisions (mem* now, pair before Ph5; later: ad hoc resync CLem instead) |
| 2026-10-26 | gate (axiom probes) started; turned into a FULL rebuild (the 18:23 merge/switch touched every source) | 18:39 | ~23:58 | — | — | 0 | rebuilt theories→MuladdParamTailVC; 18:43→22:55 a machine suspend | — | — | REAPED by the memory killer at MuladdParamVC while idle; Emiel: the gate is not needed, merge without it |
| 2026-10-26/27 | memcpy as a function (RsaMemcpy.v): picolibc link + asm_to_ast, loop/function/harness VCs; n = 0 path red → debug dump → new CLem `clem_arrv_empty_at` (Verifier.v; SpecIris case written, NOT YET BUILT) | ~23:00 | 00:33 | ~50 active | ~6 (debug coqc 236 s / 9.2 GB, light chain 81 s + GenSegment 15 s, file 20 s) | ~44 incl. 2 user questions | valid_ml_loop 5.1 s cold (1.35 s warm), valid_mf 0.27 s, valid_mcf 0.04 s; file 4.8 GB | RsaMemcpy 238 (11 generated instrs), Verifier +12, SpecIris +12 | 2 (loop arrays need chunk_angelic — the known trap; n = 0 seeds at an unbound address) | both Fail controls rejected (secret source; dst keeps old value) |
| 2026-10-27 | memset as a function (RsaMemset.v, D5 post: ∃ vs public) | 00:33 | ~00:37 | ~4 | ~0.5 (file 20 s) | ~3.5 | valid_msl_loop 4.4 s cold (1.0 s warm), valid_mfs 0.11 s, valid_msf 0.03 s | RsaMemset 202 (9 generated instrs) | 1 (paren count, vos) | green first full compile; both Fail controls rejected (secret fill value; loop without secLeak v) |
| 2026-10-27 | memmove (a) DISJOINT backward as a function (RsaMemmove.v): arrays flipped to stride -1 before the beqz, memcpy's loop at stride -1, value eq. vs = rev (done ++ rest) | ~00:37 | 00:41 | ~4 | ~0.5 (file 22 s) | ~3.5 | valid_mvl_loop 5.3 s cold (1.5 s warm), valid_mvf 1.05 s, valid_mmf 0.06 s | RsaMemmove ~250 (16 generated instrs) | 0 | green first try; both Fail controls rejected; no new lemma (peval_rev already has rev (rev v) ~> v) |
| 2026-10-27 | memmove (b) OVERLAPPING shift by 4 bytes (muladd_small): window M kept flipped, T seeded by empty_at on flipped M, values unnamed | 00:41 | 00:47 | ~6 | ~2 (pet restart at 5.3 GB, file 30 s) | ~4 | valid_mwl_loop 1.27 s, valid_mwf 0.90 s (coqc) | +~150 in RsaMemmove | 1 (paren count, vos) | green first try; Fail control rejected (window not at the low 4 bytes); no harness for (b) yet -- its caller is Phase 4 |
| 2026-10-27 | br_ccopy (RsaCcopy.v, header phase in the invariant): resync CLem `clem_resync_mux` + `clem_mux_byte` (stored term probe-checked); 5-way `asn.or` invariant; range residuals → `bv.zero` case in MuladdParamClose's bv_consts + `nl ≠ 0`; header identity lost by take_first (cons not injective under the tag) → choice CLem `clem_arrv_take_any` (match_bool on an angelic bool, probe-checked both ways + control); local closer (rv_app_nil_l, guarded case split, sub/negate in bv_lin) | 00:47 | 11:31 (a long overnight idle gap inside; active ~2.5 h) | — | ~35 (probe coqc runs ~3.5 min / 9 GB each ×8, light chain ×2 ~100 s, one runaway closer killed at >10 min) | ~2 h | loop VC: vm_compute+solve_vc 61 s, 9.0 GB; STILL RED: 8 failing leaves, the genuine one apparently `c − 1 ≠ 0` at the limb back-edge | Verifier +~60, MuladdParamClose +4, RsaCcopy ~280 | ~10 | 3 user decisions (header phase; residual closer; choice CLem). SpecIris soundness cases for empty_at / resync_mux / take_any NOT written/built |
| 2026-10-27 | br_ccopy GREEN: limb-phase probe isolated the closer gaps (sub/negate in bv_lin for hypotheses, `[] ++ v`, list assoc, subst of `sl = sd ++ sr`, evar fill); function VC: cell resync → 64^4 unrefuted angelic branches (vm_compute >900 s) → deterministic `clem_arrv_resync_head` (2.2 s); shelved block-entry obligation (eexists on `∃ (_:P), Q`) → `solve_cc_all` with unshelve; SpecIris soundness of the 3 CLems (mux_byte_same over zext', NonSyncVal bool by its halves) | ~11:35 | 14:09 | ~154 | ~95 (probe coqc runs 1–20 min each at 6–9.7 GB, swapping; SpecIris ×10 at ~2 min) | ~60 | loop 193 s, function 590 s, file 21.5 min wall / 788 s user / 9.6 GB; SpecIris 129 s / 8.8 GB | RsaCcopy ~390, Verifier ±60, SpecIris +~70 | ~15 compiles (closer leaves ×6, SpecIris ×10) | 1 user decision (keep debugging ccopy); negative control (no resync) rejected |
| 2026-10-27 | GATE 2: view-change CLems (regroup_cons; regroup_uncons replaced by word_of_bytes1 once the way back was worked out; of_bytes_any), probe round trip 1.5 s first try, harness RsaCcopyGate.v (22.7 s first try after a `++` notation slip), SpecIris soundness (le_bytes_32, bytes_to_words + flat_b2w in preamble, then 7 SpecIris compiles: lia vs differently-spelled length indices, a `change` defeated by a literal's spelling), RsaCcopy.vo 23 min, heavy chain 6.7 min (RsaSpikeSubResult still green), Result file (data reordered so the headers lead; cells ≡ₚ via Permutation_middle; nat literals > 5000 opaque to lia -> bounds in N) | 14:20 | 16:08 | ~108 | ~55 (RsaCcopy.vo 23 min, SpecIris ×7 ~2.5 min, heavy 6.7 min, Result ×11 ~30 s) | ~53 | harness 22.7 s / 6.6 GB; Result 32 s / 7.7 GB | RsaCcopyGate ~150, RsaCcopyGateResult ~330, Verifier +~50, SpecIris +~110 | ~20 compiles | 1 user decision (ghost lemma for the header view) |
| 2026-10-30 | migration prep: duplicate-goal fix on `issue/relval-pair` (solve_vc + rv_leaf) | not stamped | ~17:40 | — | — | — | LoopI 34.96 -> 29.66 s user (KatamaranRel 28.67); matched probe 28.68 vs 28.76 s | ~70 (Contracts.v, MuladdParamClose.v) | 3 builds lost to traps | NOT stamped (a protocol miss); details PLAN-relval-pair §12.1 |
| 2026-11-04 | Phase 3 planning (interactive): montymul listing read, reader survey of nesting support (55 s, 51k tokens), 2 decisions (toy spike first; runner executes), `.vo`s copied from the byte-identical relval-rsa worktree instead of a rebuild, branch `issue/rsa-montymul`, HANDOFF for 3a | 14:33:56 | ~14:41 | ~7 | ~1 (reader agent) | ~4 | — | plan only | 0 | ~2 min user (2 questions) |
| 2026-11-04 | Phase 3a (phase-worker): handoff + skills, reader (blkValid uses, LoopN VM), templates, `RsaSpikeNest.v` (3 VCs, 4 controls), `RsaSpikeNestValid.v` (3 blkValid), bookkeeping | 14:50:41 | ~15:07 | ~16 | ~3 (reader ~1 min; builds 28.6 s + 19.5 s (failed: name clash) + 45.6 s; interactive VCs ~2 s; pet OOM ~0.5 min) | ~13 | valid_in_loop 3.69 s, valid_out_loop 1.15 s, valid_fn 0.09 s, twin 0.62 s; light file 23.2 s user / 4.9 GB; heavy file ~12 s user / 7.6 GB | RsaSpikeNest 322 (16 instrs hand-written), RsaSpikeNestValid 124 (~70 non-import) | 0 failed VCs; 2 vos (paren count), 1 build (name clash `in_inv`), 1 pet OOM, 1 guard denial (bookkeeping) | every VC green first try; no new lemma; no user time |
| 2026-11-04 | Phase 3b: S4..S11 in Tables.v; tail loop `.LBB0_9` as a loop contract (d shifted via done + one-cell window + rest) | not stamped | ~16:30 | — | rebuild 298 s wall / 225 s user / 7.7 GB (Tables.v touched) | — | valid_mmt_loop 29.8 s; file 47.7 s user / 5.3 GB | ~120 (RsaMontymul.v, excl. instrs) | 0 | green FIRST try (`65eecb01`) |
| 2026-11-04/05 | Phase 3b: 4-unrolled loop `.LBB0_5`, first invariant (trip count j, c = 4j + R): VC killed by the watchdog | not stamped | — | — | file killed at ~390 s / 11 GB | — | — | ~90 | 1 | assumed "VC too big"; it was not |
| 2026-11-05 | Phase 3b: diagnosis, 6 probe runs (stage timing; prefixes 1–4 steps with trivial post; goal dumps; per-branch mb_search; hand witness; failing-leaf printer) | 12:12:14 | ~13:15 | ~63 | ~45 (probes 2–8 min each, ~9.5 GB) | ~18 | prefixes: vm+solve_vc 8 / 12 / 32 / 70 s (≈ quadratic within a trip); full: vm_compute 40.5 s, solve_vc 54.3 s | probes only (ZZMmq*.v, untracked) | 3 harness bugs (`Time (all:)` syntax; `idtac` prints with 0 goals → a wrong "unprovable leaf" claim, retracted; preprocessing on goal 1 only) | ROOT CAUSE: j occurs only under ×4/×16, so the back edge never instantiates the next j; every leaf with ?j fails after all closers (slow). Not size. |
| 2026-11-05 | general fix: `bv_lin` reads any ones-mask (`rw_land_ones`, 3 regression examples), `unroll_cong` (MuladdParamLoopN), lint `unbare_exists` (Example/InvLint.v), rule in cfgver-contracts | ~13:15 | ~13:35 | ~20 | ~2 (chain build 94 s / 5.3 GB) | ~18 | tail VC unchanged 31.1 s | MuladdParamClose +~50, LoopN +~22, InvLint 60 | 4 interactive (`[bv` lexes as a literal, ssr `rewrite … by`, test constants via of_Z) | negative control: the examples fail without the rewrite |
| 2026-11-05 | Phase 3b: unrolled loop rewritten over bare counts c, k (R <u c, unroll_cong 4 c R, T = L4 + R); lint example `mm_lint` | ~13:38 | 13:53 | ~15 | ~8.5 (file 499 s) | ~6 | **valid_mmq_loop 361 s**; file 499 s wall / 478 s user / **9.9 GB** | ±~60 | 0 | green FIRST try after the rewrite; cost ≈ 12× the tail loop (step blocks would cut it) |
| 2026-11-05 | Phase 3c: survey (listing, templates, CLem tags, exit terms, BearSSL reachable) + 2 design questions | ~14:20 | 14:41 | ~21 | 0 | ~17 | — | — | — | found the ROTATED outer loop (not in the handoff); D6 + D7 decided by Emiel (~4 min user) |
| 2026-11-05 | Phase 3c: D7 toy probe ZZMmD.v (d split + merge CLem sequences, 1-instr segments) | 14:41 | 14:45 | ~4 | 0 | ~3 | split 3.3 s, merge 0.03 s | 6 + 4 CLems | 1 | green first try; merge negative control (count n+2) rejected |
| 2026-11-05 | Phase 3c: outer body `mmbRec` (149 instrs, D6/D7), contract + annot + lint; VC attempt 1 | 14:53 | 15:01 | ~8 | ~1.3 (VC 64 s user) | ~10 | VC FAILED (No applicable tactic) | RsaMontymulOuter.v ~350 | 1 | lint green; failure → leaf dump |
| 2026-11-05 | Phase 3c: leaf dump of valid_mmb (ZZMmbLeaves.v) + question to Emiel | 15:01 | 15:19 | ~18 | ~4.3 (252 s user / 8.9 GB) | ~12 | 4 leaves: sp+8 range fact (mine); mmq block R evar → 0 (×2); secLeak k after mmq | probe only | — | Emiel: k public must come by FRAMING, closer patch not principled → diagnose block ctx instantiation |
| 2026-11-05 | Phase 3c: hyp dump of the mmq-block leaves (mb_dbg prints hypotheses) + root cause + question | 15:19 | ~16:01 | ~42 | ~4 (241.6 s user / 8.96 GB) | ~8 (+~30 user) | root cause: x_state's `n = u + cx` made the solver substitute the PARAMETER n := u + cx, so mmq's `T = L4 + R'` had no variable side and R' was never solved | probe only | — | Emiel: "contract hygiene now, solver later" -- orient equations so an EXISTENTIAL is eliminated, rule into cfgver-contracts, lint, solver generalisation as a plan item |
| 2026-11-05 | Phase 3c: x_state reoriented (`cx = n - u`), sp+8 range fact; probe 2 | 16:01 | 16:06 | ~5 | ~5 (Outer .vo ~1 min; probe 276.8 s user / 8.89 GB) | ~1 | 3 leaves left: secLeak k after mmq (×2), an mmt-path array value equation | Outer +6 | 1 | leaves 1-3 of probe 1 gone; k: mm_bounds' `T = k + c` (RsaMontymul.v) eliminates the parameter T, and `c = R` comes later, so k is never isolated |
| 2026-11-05 | Phase 3c: probe 3 (ZZMmbOrient.v): local copy of mmq's contract with `k = T - c` | 16:10 | 16:20 | ~10 | ~7 (385.5 s user / 9.88 GB) | ~3 | k now public by framing (both secLeak k leaves gone); 1 leaf left: `cons x r = rev yd.1 ++ yr.1` at mmb_post, = H25 (mmq post) chained with H33 (mmt post) | probe ~90 | 2 | VY eliminated by take_first's `vs = cons x r` (instr 4); the value identity of y across TWO blocks needs a 2-step equation chain -> question to Emiel |
| 2026-11-05 | Phase 3c: Emiel picks the stopgap over pausing for A/B; mm_bounds reoriented `k = T - c` in RsaMontymul.v (rebuild), local rv_chain closer (congruence over the reduced hyps) + mb_search_ch in RsaMontymulOuter.v; TODOS B gets this leaf as evidence | 16:20 | 16:28 | ~8 | — | ~6 | first rebuild failed in 11 s (`tv` lives in Outer): literal inlined | RsaMontymul +6, Outer +35, TODOS +5 | 1 | waiting on the rebuild |
| 2026-11-05 | Phase 3c: RsaMontymul.v rebuild with mm_bounds `k = T - c`; meanwhile param_eliminated lint (bv-only, compound side) + negative control in Outer, cfgver-contracts rule, PLAN O5 | 16:28 | 16:41 | ~13 | 13.0 (751 s user / 10.15 GB, KILLED by watchdog at the 1.5x cap) | ~10 | valid_mmt_tail 29.3 s (= baseline); valid_mmq_loop ran > ~700 s vs 361 s baseline: the reorientation slows the 4-unrolled loop's VC | skill +27, PLAN +17, Outer +50 | 1 | old RsaMontymul.vo (13:46) still on disk; question to Emiel |
| 2026-11-05 | Phase 3c: Emiel: diagnose the mmq slowdown first; ZZMmqOrientTime.v (mmq loop VC on the `k = T - c` copy, every leaf timed) | 16:45 | ~17:20 | ~35 | ~30 (1805 s user / 10.5 GB, KILLED at the 1800 s cap) | ~3 | vm_compute+solve_vc 87 s; first goal: 4 leaves OK at 1.7 / 4.1 / 6.7 / 10.8 s (GROWING), then the first disjunction's left branch searched ~1700 s without a print | probe only | — | not yet diagnosed; Emiel asked for a full explanation first |
| 2026-11-05 | Explanations for Emiel (the function, C vs textbook vs asm, problems (a)/(b), O5 options); re-reading Solver.v corrected O5's cause (isolation GUARD + production order, not only the one-hop secLeakT) | ~17:20 | ~18:00 | ~40 | 0 | ~6 | — | O5 text corrected | 0 | Emiel: pause 3c, do O5 (a) then (b2) on `issue/solver-o5` off KatamaranRel; stopgap in RsaMontymul.v reverted |
| 2026-11-05 | Pause: baseline timing probe ZZMmqBaseTime.v (committed `T = k + c` contract, every leaf timed) under the watchdog (900 s / 11.5 GB), for comparison with ZZMmqOrientTime | 18:02 | 18:09 | ~7 | 6.5 (376 s user / 9.3 GB) | ~4 | BASELINE: vm_compute+solve_vc 101.5 s (orient copy: 87 s); leaves 0.6 / 2.2 / 4.4 / 7.4 s (orient: 1.7 / 4.1 / 6.7 / 10.8, ~1.5-2.5x); 1st disjunction: LEFT FAILS in 76 s, right succeeds in 87 s (orient: left still searching at ~1700 s); 2nd disjunction 66 s; goal total 244 s. So the slowdown is the closer's search in a WRONG branch that no longer fails fast, not VC construction | PLAN +PAUSED banner, O5 corrected | 0 | committed 0fb05d04 meanwhile |
| 2026-11-05 | Pause: traced-left probe ZZMmqOrientLeft.v (reoriented `k = T - c` copy; first disjunction forced LEFT under `timeout 420`, every nested disjunction/leaf logged) under the watchdog (1300 s / 11.5 GB) | 18:19 | 18:32 | ~13 | 12.3 (727 s user / 11.5 GB, KILLED at the RSS cap) | ~3 | vm_compute+solve_vc 92 s; top leaves 1.6 / 3.8 / 6.6 / 10.5 s; LEFT branch: NOT ONE leaf finished in 420 s and no nested disjunction was reached -- the FIRST leaf (a propeq `q = _ + _`, false in this branch) does not fail within 420 s. So mechanism = a false leaf no longer fails fast (rv_leaf ends in up to 5 bv_lin/lia attempts, each refuting by exhaustion), NOT a wrong leaf succeeding + nested backtracking. Right branch then hit the 11.5 GB cap after ~190 s (baseline: 87 s / 9.3 GB) -- unclear whether its own cost or residue of the aborted left | none | 0 | ZZ probe untracked |
| 2026-11-05 | Pause: leaf-pin probe ZZMmqLeafPin.v (same reoriented copy; the wrong branch's first leaf printed after rv_leaf's preprocessing, each rv_leaf alternative timed separately at 60 s, bv_lin split into Z translation + lia) under the watchdog (1300 s / 11.5 GB) | 18:41 | 18:59 | ~18 | 17.4 (1045 s user / 10.5 GB) | ~6 | THE FALSE LEAF is the block-exit pc equation `q = 0x180 + q` (decidable from its own syntax: a nonzero constant difference). Every bv_lin-based alternative TIMES OUT at 60 s; the Z translation alone is 16-33 s and yields 430 hyps / 58 quotient+remainder vars (29 mod-2^32 divisions, from hyps with `0xffffffff * c` / `0xfffffffc * l4` terms that the goal never mentions); then lia > 60 s. Contrast, a TRUE leaf (2nd disjunction, `0xfffffffc + l4 <u 0x40000000`): f_equal;bv_lin 17-21 s, of which lia 0.2 s and translation ~17 s. So (1) lia only stalls when REFUTING; (2) the closer sends a ground-decidable control-flow fact to lia with the whole context; (3) even successful leaves spend >98% translating irrelevant hyps | none | 0 | ZZ probe untracked |
| 2026-11-05 | Pause: does the SOLVER decide that leaf? `combined_solver` on `q = 0x180 + q` (preamble, vm_compute) | 19:30 | 19:33 | ~3 | 0.0 | ~1 | NO: `q = 0x180 + q`, `q = q + 0x180`, `q + 0x180 = q` all come back as a residual formula; `q + 4 = q + 0x180` IS refuted (None). try_bvadd_cancel_propeq needs an add on BOTH sides -- a bare var is not read as `var + 0`. A solver gap, not a closer one | none | 0 | |
| 2026-11-16 | Phase 3c (1): mmoRec latch fix (beq imm 600→604, exit 616→620), `c0dbfeb4` | not stamped | not stamped | — | RsaMontymulOuter 118 s / 6.1 GB | — | green | Outer ±2 | — | protocol miss: session not stamped |
| 2026-11-16 | Phase 3c: `& -2^k` closer (`unsigned_land_negpow`, `rw_land_negpow` after `rw_land_ones`, 4 regression Examples) | not stamped | not stamped | — | interactive only | — | — | MuladdParamClose +71 | ~3 interactive (SSReflect `rewrite A, B`/`by`, `0%N`, explicit implicit args) | Emiel chose the closer route |
| 2026-11-16 | Phase 3c: br_i31_sub tag-parametric (Emiel: tag-parametric subSpec) + generic blkValid chain; phase check under the watchdog, `8413d8ae` | not stamped | not stamped | — | -j1 batch user: LoopN 9, Sub 20, Sub2 27, SubResult 19 (7.3 GB), Sub2Result 20, LoopI 43, CSL1 12, CSL2 11, RsaCcopy 49, RsaMemset 13, RsaMontymul 577 (10.2 GB), Outer 111 s (6.4 GB) | — | LoopI / RsaCcopy within PLAN-consume-scheduler §9 baselines (40.0 / 51.3 s) | Sub ±32, SubResult ±43, Sub2 / Sub2Result ±3 | 0 | all negative controls still fail |
| 2026-11-16 | Phase 3c (2): function design (linked listing, prologue/epilogue ghost sequence) → BLOCKER: memset's byte count is pinned to A2's `land (shiftr (h+31) 3) -4` spelling; of_bytes needs `4 *ᵇ k` syntactically | not stamped | not stamped | — | 0 | — | — | none | — | 3 user decisions: d's shape "most natural"; no register-reading CLem; ghost-variable machinery (framework change, planned separately; montymul waits) |
| 2026-11-16 | Phase 3c (3): Emiel chose the cheap CLem over ghost vars → `clem_arrv_of_bytes_al t` (`arrv 1 1 a c e vs ∗ c & 3 = 0 ⊢ ∃ v, arrv 4 4 a (c>>2) e v ∗ vs = regroup v`, no `<u 2^30` premise; soundness via a shared `interp_arrv_of_bytes_ex`, which also shortens `of_bytes_any_sound`). Phase check -j1 under the watchdog: Verifier 18 s, SpecIris 82 s / 7.9 GB, RsaCcopy 52 s, RsaCcopyGate 26 s, RsaSpikeSub 21 s, Sub2 28 s, Memset 13 s, RsaMontymul 562 s / 10.1 GB, Outer 115 s / 6.4 GB, InvLint 7 s; 17:46 wall, no KILL. Probe `ZZArrvOfBytesAl.v` (uncommitted): memset's real count → words at mmb's n `(h+31)>>5` GREEN 2.9 s (the existing closer does the count equation and `c & 3 = 0`; exact `cnt>>2` 2.5 s); controls (no ghost, unaligned `(h+31)>>3`) FAIL | not stamped | not stamped | — | as listed | 3 (2 probe-setup typing errors, 1 preamble) | green | none | — | 1 user decision (cheap CLem) |
| 2026-11-16 | Phase 3c (4): `RsaMontymulFn.v`, the function contract (linked listing inline, slice checks, ghost/block tables from probes ZZMontymulFnEqs A–H2); 1st run FAILED at one leaf (401 s / 10.5 GB), found by a printing mb_search (`ZZMontymulFnDbg.v`, 2 × 7.5 min): missing `asn_in_range_at m` for the bare m[0] load; fixed → `valid_fn` GREEN, `e1213c32` | not stamped | not stamped | — | VC 422 s, file 10.5 min wall, 10.6 GB | 2 (ElemOf inference on a context-generic helper → notation; the missing range) | green | none | — | — |
| 2026-11-16 | Phase 3c (5): callee VCs at montymul's tags, light `RsaMontymulCallees.v` (msl "dd", mfs "dd", sub loop ("dd","mv"), sub ("dd","mv")) | not stamped | 13:49 | — | stale heavy chain after the SpecIris rebuild: TablesRel, VerifierRel, Adequacy, Validity, GenCompose, EndToEnd, GenProg, RsaSpikeSubResult 5:45 wall, 299 s user, 7.6 GB | — | msl 0.23 s, mfs 0.13 s, sub loop 5.8 s, sub 1.8 s; file 22.3 s / 4.8 GB | 33 | 1 | the same proofs as at "dv" / ("va","vb"), unchanged. RsaMontymulFn.vo had only a comment newer than the .vo (glob offsets identical up to fn_annot) → touched instead of a 10.5-min rebuild |
| 2026-11-16 | Phase 3c (6): heavy `RsaMontymulValid.v`, the blkValid chain mmt, mmq → mmb (16, 122) → mmo (5); msl → mfs (2); sub (`sub_valid_g`); fn (48, 53, 230, 237) = `fn_valid : blkValid fnBlk` | 13:54 | 13:58 | ~4 | 0.5 | ~3 | rocq-mcp: whole chain 0.5 s (fn_erase 0.11 s); make: 29.8 s wall, 18.2 s user, 7.45 GB (imports) | 174 (helpers `withBlksV`/`noBlk`/`blkAt` = 11) | 1 | green first try |
| 2026-11-16 | **GATE 3** cost per VC (br_i31_montymul and callees): `valid_mmt_loop` 29.8 s; `valid_mmq_loop` 361 s (RsaMontymul file 577 s / 10.2 GB); `valid_mmb` + `valid_mmo` together RsaMontymulOuter 111–118 s / 6.4 GB (not split); `valid_fn` 422 s (file 10.5 min / 10.6 GB); callees at montymul's tags 8 s total; validity chain 18 s | — | — | — | — | — | as listed | — | — | callee contract valid (`fn_valid`). GATE 3 PASSED; no end theorem yet |
| 2026-11-16 | Phase 4 survey + plan (D6–D8, Emiel ~3 min) + 4a `RsaDivrem.v`: br_divrem k-loop (G renamed, d secret) + function contract `ExitRet "r"`, 2 Fail controls | ~14:03 | 14:19 | ~16 | ~0.6 (make 29.5 s + interactive ~5 s) | ~12 | loop 2.0 s / fn 2.7 s interactive; make: 25.2 s user, 5.08 GB (loop 5.4 s, fn 2.6 s) | 82 (non-comment, excl. 54 instr lines) | 1 (vos: inline MkSegSpec could not infer F/E → typed builder `drlSpec_with`) | both controls rejected (A7 pinned to 1; secret out-pointer) |
| 2026-11-16 | 4b `RsaAdd.v`: br_i31_add, the twin of sub (LoopN x ptr A3, carry A0, regs A2..A6, no A7), tag-parametric `addSpec`, Fail control (a unchanged) | 14:19 | 14:23 | ~4 | ~0.5 (make 25.1 s + interactive ~7 s) | ~3.5 | loop 2.1 s / fn 2.0 s interactive; make: 20.0 s user, 4.85 GB (loop 6.4 s, fn 1.8 s) | 75 (excl. 32 instr lines) | 0 | green first try; control rejected (No applicable tactic, 2.7 s) |
| 2026-11-16 | 4c (1) `RsaMuladd.v`: muladd_small listing (linked, memmove at 0x37c), D9 full domain 0<h<2^16, D10 segment blocks; segments S (0..19), q-loop (105..), T (134..) | not stamped | not stamped | — | — | — | q-loop 8.4 s, S 4.1 s, T 8.2 s; make 49.5 s wall, 45.3 s user, 5.54 GB | — | — | T control (x's limbs unchanged) rejected, 13.6 s |
| 2026-11-16 | 4c (2) `RsaMuladdM.v`: segment M (30..79, both shift paths L0/L1, memmove (b) block at the callee entry 221); stock `solve_mb_vc` OOM (>8.5 GB, rv_leaf bounds ~30 destructed RelVals incl. the 6560-bit code word, ~18 s/leaf); diagnosed by per-path ZZ probes (L0 8+40 s / 5.7 GB, L1 15+86 s / 7.1 GB, whole 18+120 s / 7.8 GB, clearing leaf); Emiel: keep M whole → local `solve_msM_vc` (clears RelVals before rv_leaf) | not stamped | not stamped | — | ~8 coqc probes, 2–5 min each | several probe-syntax slips (`all: Time`, `Show` in Ltac) | `valid_msM` 138 s; make 169.5 s wall, 163.6 s user, 8.39 GB | 136 | 1 (OOM) | green; MuladdParamClose.v untouched |
| 2026-11-16 | 4c (3) `RsaMuladdFn.v`: br_i31_muladd_small as a function (`fnSpec`, ExitRet, fuel 80; blocks S 20, M 30, q-loop 105, T 134, divrem 171; frame 20 secret cells at sp-80; segment posts S/T/M gained `gen_regs_at a msX_regs` so the function keeps the scratch) | not stamped | not stamped | — | 1 make, 4:36 wall (pet cannot open the file: RSS cap 7656 MB) | — | `valid_fn` 169.2 s (stock `solve_mb_vc`); make 267 s user, 9.56 GB | ~120 (0 ghosts) | 0 | green first try; `fn_pre` carries `unsigned x + 8 <= maxAddr` (from M's memmove), not tested whether droppable (D9) |
| 2026-11-16 | 4c (4) `RsaMuladdValid.v` (heavy): blkValid of drl, divrem, mwl, mwf, add loop, add, q-loop, S, M, T, fn (`ms_fn_valid`), each one `blkValid_of_spec` with `eq_refl` code/erase | not stamped | 16:00 | — | 1 make, 31 s wall | — | make 19.5 s user, 7.46 GB | ~100 | 0 | green first try; reuses `withBlksV`/`blkAt`/`noBlk` of RsaMontymulValid and `sub_valid` of RsaSpikeSubResult |
| 2026-11-16 | 4d `RsaMuladdReject.v`: the UNMODIFIED build rejected (D7). Listing `listings/linked/muladd_small_unmodified_linked.{dis,v}` (RsaMuladd's recipe on `unmodified/i31_muladd.s`; the recipe first reproduced the hardened `.dis` byte for byte). Q-step 127..140 (exit 152): `reject_bne_s8_s3`, one failing leaf `secLeak (hi ≠ b0)`; twin `valid_uq_pub` (hi, b0 public). Q-loop 141..165, rotated (latch half first), head 141, exit 91 = offset 2^32-200, invariant with the pointers one cell behind the n cells to do (n may be 0), LoopN's post: `reject_beq_a4_a7`, one failing leaf `secLeak (m[u] = new x[u])`; twin `valid_ul_pub` (both arrays + q, carry, half-trip values, mask public) | not stamped | 22:46 | — | pet only, ~10 compiles of ≤ 20 s | — | twins 1.9 s + 3.6 s, Fails 4.8 s + ~1.5 s; file ~25 s | ~75 | 2 | attempt 1: LoopN's own ln_pre at the head (cursor ON the first cell) died at a bare `False` in BOTH versions — after the latch's += 4 the load reads the suffix's 2nd cell, auto-open takes only the head cell; found by the debug leaf. The two pieces do not compose (the code enters the loop at 152, not at its head 141): a rejection needs no composition |
| 2026-11-16 | 4e `RsaTmont.v` + `RsaTmontValid.v`: `br_i31_to_monty` (23 instrs + muladd_small linked; listing `listings/linked/to_monty_linked.{dis,v}`, harness `spike/harness_tmont.s`; the link recipe reproduced the muladd `.dis` first). Do-while loop as a self-calling block with `RsaMuladdFn.fnBlk` inside, function with the loop as a block; blkValid chain | 22:51 | 23:01 | ~10 | ~7 (3 makes) | ~3 | loop 16.1 s, fn 21.6 s, control 95.8 s; RsaTmont 190 s user (86 s without the control) / 6.0 GB; Valid 32.7 s / 7.46 GB | ~110 | 0 | green on the first run; pet OOMs opening the file (7.6 GB cap), so make + watchdog; control (x's limbs unchanged) rejected |
| 2026-11-16/17 | 4f `RsaFmont.v` + `RsaFmontValid.v`: `br_i31_from_monty` (103 instrs incl. br_i31_sub at 75, `fm_slice_sub`; listing `listings/linked/from_monty_linked.{dis,v}`, harness `spike/harness_fmont.s`). Design (Emiel, 3 questions): new inner spec in montymul's vocabulary, m0i secret, full domain. 4 VCs: inner loop (suffix form, 2 ghost pairs), body (x split + m `split` at t2, inner at 16), rotated outer loop (latch merge, body at 3), function (21, 24, 75; no ghosts); 4 negative controls | ~22:45 (design) / 23:46 (file) | 11:35 (next day; overnight idle + model switch) | — | ~2.5 (2 makes) | ~60 (precedent reading + design, before a compaction) | inner 16.9 s, body 2.2 s, outer 0.6 s, fn 34.4 s; controls inner 6.2 + 7.5 s, outer 2.0 + 2.1 s; RsaFmont 107 s user / 6.5 GB; Valid 14.8 s / 7.46 GB | ~330 (excl. 105 instr lines) | 0 | green on the first build of each file. Controls rejected: inner (done count stays k; no `c ≠ 0`), outer (m's value changed; no latch merge) |
| 2026-11-17 | **GATE 4**: function contracts valid — divrem, add, muladd_small (`RsaMuladdValid`: `ms_fn_valid` and its callees), br_i31_sub (`sub_valid_dd`), to_monty (`tm_fn_valid`), from_monty (`fm_fn_valid`); the unmodified muladd_small's rejections recorded (4d: `reject_bne_s8_s3`, `reject_beq_a4_a7`, each with an accepted public twin); cost rows 4a–4f above | — | — | — | — | — | as in the rows above | — | — | GATE 4 met, pending Emiel's review; no end theorem (that is Phase 5) |
| 2026-11-17 | GATE 4 review presented; Emiel: "continue on to phase 5" (GATE 4 accepted, no merge yet, `x + 8` premise carried) | 11:42 | 11:55 | ~13 | 0 | ~10 | — | — | — | ~2 min user |
| 2026-11-17 | Phase 5 survey (C source re-cloned at 7bea48e, listing: branches, calls, aliasing, link layouts) + 4 design questions; D11–D14 decided by Emiel (all recommended options) | 11:56 | 12:15 | ~19 | 0 | ~17 | — | plan only | 0 | found the x = y aliasing and the link-layout conflict; ~2 min user |
| 2026-11-17 | 5a linked listing (link script, 3 `.s` inputs, `RsaModpowLink.v` slices) | 12:17 | 12:29 | ~12 | ~1 | ~11 | make 36.7 s / 4.76 GB | ~60 (`.v` minus the listing) + ~65 script | 1 (stale `RsaMemcpy.vo`, not the file) | start time reconstructed (no stamp at the first call) |
| 2026-11-17 | 5b montymul SQUARE variant (D15: one array "yv", local cut at 0/3; `RsaMontymulSq.v` + `RsaMontymulSqValid.v`; rv_leaf congruence arm) | 12:49 | 15:03 | ~134 | ~30 (builds: failed 62 s, admitted, vok 110 s, vok 719 s, SqValid 18 s, probes, sentinels) | ~104 (incl. user) | -vok: msb 70 s, mso 6.6 s, fns 431 s; file 719 s / 11.5 GB; SqValid 18 s / 2.4 GB | 277 + 111 (new files) + 9 (rv_leaf) | 1 (`valid_msb`: 2 chain leaves → congruence arm) | user: 3 questions (D15 ×2, where the closer goes), not stamped; sentinels (watchdog, -vok, deps .vos) user: LoopI 40.5 (VC 8.7), CSL2 20.0 incl. CSL1 vos (proof 2.9), RsaCcopy 51.8, RsaCcopyGateResult 80.5 incl. RsaCcopy+Gate vos (7.46 GB); all green vs 43 / 11+CSL1 / 49 / —, RsaCcopy Fail controls still fail |
| 2026-11-17 | 5c the lookup (D16 product counts, D17 4 VCs; `RsaLookup.v`: v-loop, u-body, u-loop, entry segment; local arms lu_leaf + lu_clamp) | ~15:11 (session start; survey + D16/D17 questions before) | 15:50 | ~39 | ~11 (Close.vo 24 s, stopped cascade, vos chain 487 s wall, vok 58 s) | ~28 (incl. user) | -vok: vl 5.7, ulb 1.2, ulo 1.3, es 10.1 s; file 53.6 s user / 5.2 GB; deps vos 411 s user / 6.75 GB | 485 (new file) | 2 (`valid_es`: 5 leaves — stack cell range → `asn_in_range_at`, clamp → `lu_clamp`; first lu_clamp pattern too syntactic) | user: 2 questions (D16, D17), not stamped; heavy half deferred (needs the stale .vo chain, ask Emiel) |
| 2026-11-17 | 5d the squaring loop (D18 hx entry param; D19 dropped; `RsaSquare.v`: one self-calling block over mp 150..947, fnsBlk + memcpy block, view change as ghost lists, local arm `sq_chain`; Qed stack overflow → 64 MB coqc wrapper) | ~16:10 | 17:48 (+ confirming run, finished 2026-11-18 after a suspend) | ~98 | ~45 (vos 25.5 s; vok1 168.8 s; dbg ~175 s; vok2 Qed overflow 178.7 s; vok3 1 GB stack 480 s; vos 273 s ×2; vok4 707 s; stack probes ~50 s each) | ~53 (incl. user) | -vok: valid_sq 168.9 s; controls 73.5 / 251.8 / 252.7 s; file 707 s user / 10.0 GB (1 GB stack); wrapper run 699 s / 9.87 GB (valid_sq 169.1 s) | 206 (new file) + 31 (wrapper, .local) | 3 (`valid_sq`: 2 header chain leaves → `sq_chain`; Qed stack overflow → wrapper; control (c2) passed twice → D19's facts redundant) | user: 4 questions (D19, the stack problem ×3); the confirming wrapper run's wall time (17 h) is a machine suspend, CPU as listed |

Protocol amendment (2026-10-21): wall time between two stamps is only
attributable to authoring if no idle gap can hide in it, so stamp at least
every ~5 tool calls and before/after anything that may wait on approval.
