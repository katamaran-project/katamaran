# PLAN-consume-scheduler: the engine, not the author, decides when a pure atom runs

Status: DONE. Phases 0–3 GREEN (3f20e8bd); Phase 4 docs done (see §10).
**HANDOFF (2026-11-15, after Phase 4). READ THIS FIRST.**
- Phase 4 DONE (Emiel "Go"): order rules removed from cfgver-contracts, core-solver, cfgver-solve-vc (verbatim in `.claude/archive/consume-order-rules-2026-11-15.md`); new "Consume scheduler" section in core-monads; asn_canon table marked a hint in cfgver-gen-contract-internals. One finding, §10: written order is still the TIE-BREAK, so the docs keep a reduced rule.
- ZZ probes `ZZSched.v`, `ZZHoistD0.v`, `ZZHoistD0Dbg.v` deleted (Emiel "Delete them"; untracked, their results are in §8–§9).
- Commit: 9b0d0c9e (docs only; no `.v` touched, so nothing rebuilt; the last build state is Phase 3's full GREEN rebuild, 3f20e8bd).
- NEXT: mmoRec, the montymul outer loop (PLAN-arrv-auto P3 montymul entry, ~line 131; design "Latch joins", Emiel). It was BLOCKED on ∗-order (PLAN-order-free-consume §1). First step: re-run the untracked probe `Example/Rsa/ZZMmo.v` (mmo_pre/mmo_post + stand-in tests; imports RsaMontymul AND RsaMontymulOuter, both .vo's built in Phase 3) to confirm the scheduler unblocks the R·X·D order. It still says `clem_arrv_angelic`, merged into `clem_arrv` by order-free Phase 3: rename first. Where mmoRec's real definition lands (the probe sits downstream of RsaMontymulOuter.v, which is not in `_CoqProject`) is decided when it is written. No decision is waiting on Emiel.
- No background jobs running.

**HANDOFF (2026-11-15 late, after Phase 3).** (superseded by the HANDOFF above)
- Phase 3 DONE, GREEN (commit 3f20e8bd): full `make -j1 TIMED=1 -k` of `_CoqProject` (nothing left in `make -n`) + `RsaMontymulOuter.v` by hand. Every `Fail` control still fails; sentinels at baseline. One fix: `PaddedLoopResult.v` (missed by old Phase 2's `asn_canon`, not a scheduler regression). Numbers in §9 "Phase 3 result".
- NEXT: Phase 4 docs (§4), then mmoRec (PLAN-arrv-auto). Ask Emiel first: Phase 4 GO, and whether the ZZ probes (`Example/Rsa/ZZSched.v`, `Example/Muladd/ZZHoistD0.v`, `ZZHoistD0Dbg.v`) can now be deleted.
- No background jobs running.

**HANDOFF UPDATE (2026-11-15, after (D) pins-first, commit b0e55f99).** (superseded by the HANDOFF above)
- LANDED (b0e55f99): (D) pins-first in Symbolic/Monads.v + `refine_pins_first` in Refinement/Monads.v (§9 "(D) pins-first"). (L): no rv_leaf arm (Emiel).
- GREEN (built): theories/Symbolic/Monads.vo, theories/Refinement/Monads.vo; light chain Signature … Spec, Verifier, Tables, Contracts, GenContract, Example/Prelude.vo (make -j1, 3:50, 4.9 GB). Probe ZZSched.v: every §8 bad row = good row (D: 11 nodes, no ∨), N1/N2 ERROR.
- STALE: everything else downstream of Monads.v (VerifierRel, Adequacy, GenSegment, all Examples/Results).
- NEXT (Emiel already said GO: "Go, after D/L edits"): the Phase 3 full rebuild, `make -j1 TIMED=1 -k` with a 1.5× user-CPU watchdog (memory feedback_compile_cutoff) against the post-2c baselines (PLAN-order-free-consume §9); then `RsaMontymulOuter.v` by hand (not in `_CoqProject`); read every negative control (§8 list) and the sentinels. Load `rocq-implementation` + `phase-check` first. Then Phase 4 docs, then mmoRec.
- No background jobs running. ZZ probes as below (ZZSched.v re-run this phase; keep until Phase 3).

**HANDOFF (2026-11-15, after Phases 1–2, commit d7a253b5).** (superseded by the UPDATE above where they differ)
- LANDED (d7a253b5): Phase 1 consume scheduler + Q1(b) evar plumbing; Phase 2 produce `secLeak` hoist; decision (a): concrete produce blocks on a `pattern_match` with `pattern_match_relval = None`. All of them PROVED: `refine_produce` via `produce_hoist`. Results in §9.
- GREEN (light builds, 2026-11-15): theories/{Symbolic,Shallow,Refinement}/Monads.vo; the light chain up to Example/Prelude.vo; GenSegment, MuladdParamLoopD, MuladdParamClose, MuladdParamLoopD0 (D0 tactic 6.9 s, was ~17.8 s). **VerifierRel.vo NOT rebuilt** (it is modified: `rconsume_at` evs plumbing). Everything else downstream of Monads.v is STALE.
- NEXT: (1) Emiel's answers to the two questions below. (2) Then the Phase 3 full rebuild, which needs Emiel's explicit OK: `make -j1 TIMED=1 -k`, 1.5× watchdog; VerifierRel/Adequacy are in it. Load `rocq-implementation` + `phase-check` first.
- WAITING ON EMIEL:
  - **(D)** §8 row D is still worse: bad order gives 19 nodes plus an angelic ∨; good gives 11. The agenda defers formulas, never chunks. Options: accept it / a static pins-first pre-pass / defer chunks whose inputs mention an unpinned evar.
  - **(L)** Give `rv_leaf` a `secLeak` arm, `unfold secLeak in *; cbn; bv_lin` (§9)? It would close leaves an elimination order left as `secLeak (N − c)` ⊢ `secLeak N`, e.g. secLeaks inside an `or`, which the hoist does not cross.
  - The OK for Phase 3.
- **ANSWERED (Emiel, 2026-11-15, after the handoff):** (D) **"Dynamic pins-first"**: before consuming a sep-spine, scan it and assert every pin (under the current evs) ahead of its chunks; soundness via the existing `*_and_l` commutation. (L) **"No, not needed yet"**: no `rv_leaf` secLeak arm. Phase 3: **"Go, after D/L edits"**: implement D, light-check it (§8 row D must equal its good row), then start the full rebuild. **D DONE + light-checked (§9 "(D) pins-first"); Phase 3 full rebuild is next.**
- Still open from the old PLAN: the ≈11.5 GB SIGKILL source (old §9); raw `asn.chunk_angelic` in MuladdParamLoopD(0/Ang)/MuladdParamTail (not in scope).
- ZZ probes (untracked, keep until Phase 3): `Example/Rsa/ZZSched.v` (§8), `Example/Muladd/ZZHoistD0.v` + `ZZHoistD0Dbg.v` (§9).

Branch: `issue/arrv-auto`, a follow-up of PLAN-order-free-consume (§9 "the real fix", §10, HANDOFF). It blocks mmoRec (PLAN-arrv-auto).
The Coq below is a SKETCH and has not been checked.

Decisions already taken (Emiel, 2026-11-14), copied from the PLAN-order-free-consume HANDOFF:
1. **"Consume + produce hoist".** `consume` gets a dynamic agenda. `produce` gets a STATIC rule: each `secLeak` is assumed as soon as its variables are in scope.
2. **"Rescan after each pin".** A pin runs at once. Any other pure atom that mentions an unpinned evar is deferred. The agenda is retried after every chunk, pin and pattern_match, and flushed in order at the end.
3. **"Core SHeapSpec.consume"** in `theories/Symbolic/Monads.v`, like T1.
4. Scheduler BEFORE mmoRec ("Draft and do next"). The full rebuild also checks PLAN-order-free-consume Phase 3 ("Fold into scheduler").

## 1. Problem

After PLAN-order-free-consume, the order of `∗` decides only one thing: when a PURE atom of a consume runs, relative to the chunks and pins that instantiate its evars. Chunks are order-free (T1). Generated segment contracts get a fixed order (T2 `asn_canon`). But:
- hand-written contracts (`Spec.v` `SepContract`s, lemma contracts, `gen_contract*` outputs) are still consumed left to right, so the authoring rule "pure conjuncts last" is still live for them (rescoped in Phase 3, not deleted);
- `asn_canon`'s class table is a STATIC guess at a good run order. It looks at one conjunct's syntax and cannot see which evars are pinned at run time;
- produce has its own order rule. A `secLeak` must be assumed before an equation over the same variable (because `pick_pref` decides from the facts known at assume time, §9 of the old PLAN), and before a `pattern_match` or `checked_mem_read` on it.

## 2. Terms

- **evar**: an angelic variable whose value consume is still choosing. Two sources: the `asn.exist` binders met inside the consume (`SPureSpec.angelic`), and (§6 Q1) the Σ variables a caller created with `angelic_ctx` just before calling consume.
- **evar list** `evs : list {σ & Term w σ}`: those evars as terms, persisted along every accessibility step θ.
- **unpinned**: an entry of `evs` whose persisted term is still a bare `term_var`. Once the solver substitutes the evar away (assert_triangular), its persisted term becomes the solution.
- **mentions**: the formula contains the variable of an unpinned entry (via `OccursCheckFormula`, `Syntax/Formulas.v:264`, or a cheaper free-variable test).
- **pin**: `formula_relop bop.eq x t` or `formula_propeq x t` (either side) with `x` an unpinned evar and `t` mentioning no unpinned evar. The same shape as `Canon.is_pin` (`GenSegment.v:389`), but tested at run time on world terms instead of on binder depth.
- **agenda** `ag : PathCondition w`: the deferred formulas, in insertion order, persisted along θ.

## 3. Design

### 3a. Consume with an agenda (`theories/Symbolic/Monads.v`)

```coq
(* SKETCH *)
Definition consume' : forall {Σ} (asn : Assertion Σ),
  ⊢ Sub Σ -> EvList -> PathCondition -> SHeapSpec (EvList * PathCondition)
(* formula F:    if F mentions no unpinned evar, or F is a pin: assert F, then rescan ag
                 else return (evs, ag ▻ F)
   chunk c:      consume_chunk_angelic c, then rescan ag
   pattern_match: as now, then rescan ag (the match may have pinned an evar)
   sep a1 a2:    thread (evs, ag) through a1 then a2
   or a1 a2:     angelic_binary, the same (evs, ag) into both branches
   exist ς τ a:  t <- angelic; consume' a (ζ ► t) (evs ▻ t) ag
   debug:        unchanged *)

Definition consume {Σ} asn {w} ζ : SHeapSpec Unit :=
  ⟨θ⟩ '(evs, ag) <- consume' asn ζ [] [ctx] ;; flush evs ag.
(* flush: rescan until nothing moves, then assert the rest in insertion order *)
```

`rescan` asserts every agenda entry that no longer mentions an unpinned evar, re-runs pins first, and repeats while something was asserted. The signature of `consume` does not change. So `call_contract`, `call_lemma`, `cext_consume`'s users and VerifierRel (`rconsume_at`, `factors_consume_tail`) keep compiling against the same interface.

### 3b. Produce hoist (static)

```coq
(* SKETCH *)
Definition hoist_secleak : forall {Σ}, Assertion Σ -> Assertion Σ.
(* In each sep-telescope under one binder: move every formula_secLeak to the
   front.  Lift a secLeak out of an `asn.exist` when it does not mention the
   binder (occurs_check strengthens it).  Do NOT lift out of a pattern_match
   branch or an `or` branch. *)
Definition produce {Σ} asn {w} ζ := produce_raw (hoist_secleak asn) ζ.
```

Because the hoist is static it costs nothing at run time beyond one pass over the assertion, and there is nothing dynamic to prove.

### 3c. Why this is sound: the proof plan (`Refinement/Monads.v`, `Shallow/Monads.v`)

**Key fact.** Concrete `CHeapSpec.consume` is built only from ANGELIC primitives: `angelic` (∃), `assert_formula` (∧), `consume_chunk` (∃ over heap extractions), `angelic_pattern_match`, `angelic_binary` (∨). For each of these, a constant `P` commutes out of the continuation:
```
  m (λ a h'. P ∧ Φ a h') h  →  P ∧ m Φ h        (and ← by mon_*)
```
New concrete lemmas: one per primitive (`*_and_l`), all one-liners.

**Generalised refinement.** Relate a symbolic agenda `ag` to the concrete Prop `instprop ag ι`, and ignore `evs` entirely, since no concrete counterpart is needed:
```
refine_consume' : ζ ~ ι  →  ag ~ P  →
  (∀ ag' P' h', ag' ~ P' → sΦ (evs', ag') h' ⇒ P' ∧ cΦ tt h')   (□, persisted)
  →  consume' asn ζ evs ag sΦ sh  ⇒  P ∧ CHeapSpec.consume asn ι cΦ ch
```
By induction on `asn`:
- formula asserted now: `refine_assert_formula`;
- formula deferred: the continuation gets `ag ▻ F ~ P ∧ F`, which is the goal up to reassociation;
- chunk / angelic / pattern_match: the existing refinement lemma, instantiated with continuation `λ… P ∧ cΦ`, plus the matching `*_and_l` lemma;
- sep: IH1 with IH2 as its continuation, with no commutation needed;
- or: IH on both branches, `P ∧ (A ∨ B)`;
- rescan / flush: repeated `refine_assert_formula`.
Then `refine_consume` = `refine_consume'` with `ag = [ctx]`, `P = True`, plus flush. Its statement is unchanged.

**Produce.** The concrete `produce` primitives are demonic: ∀, `assume` (→), ∧, and the deterministic `produce_chunk`. So `m (λ… P → Φ) h ↔ (P → m Φ h)`. Lemma `produce_hoist_secleak : CHeapSpec.produce (hoist_secleak a) ι Φ h → CHeapSpec.produce a ι Φ h`. Then `refine_produce` = the old proof on `produce_raw (hoist_secleak a)` plus that lemma (weakening on the concrete side).

**Scheduling choices never affect soundness.** The pin test, the `evs` contents, which atoms are deferred, and the flush order are free parameters of the proof. Getting them wrong costs completeness or speed, never soundness. That is why §6 can choose them on measurement alone.

`cext_consume` (Symbolic/Monads.v:1568) is re-proved for `consume'` with result type `EvList * PathCondition` (cext_bind is already generic).

## 4. Phases

**Phase 0: probe and baseline (light).**
- Probe `Example/Rsa/ZZSched.v` (Verifier-only, light): hand-written assertions consumed in several orders. Cases: `∃x. F(x) ∗ chunk(x)` versus `∃x. chunk(x) ∗ F(x)`; `secLeak c ∗ reg ↦ c` at a block firing; mmb's `VY = y1 ++ y2` before its arrv's; `c0 = 0` after the `ln_back … c0` arrv's. Record which orders fail or leave residuals TODAY, using `zz_haserr` and the residual count. The ZZMmo stand-ins are reused where they fit.
- Baselines: the post-2c numbers in PLAN-order-free-consume §9 (no re-measurement unless a file is missing).
- Negative controls: the 15 non-ZZ CFGVer files with `Fail` (old PLAN §4 Phase 0), plus RsaSpikeArrv's.

**Phase 1: consume scheduler.**
1. `EvList`, `rescan`, `flush`, `consume'`, new `consume` in Symbolic/Monads.v; `cext_consume'`.
2. Concrete `*_and_l` lemmas in Shallow/Monads.v.
3. `refine_consume'` + `refine_consume` in Refinement/Monads.v. Write it case by case with small lemmas, not one `rsolve` (the T1 `rsolve` run already took 145 s, 3.7 GB).
4. Check: `make` on theories/Symbolic/Monads.vo, Shallow/Monads.vo, Refinement/Monads.vo; the probe under Verifier.vo only (the Verifier chain is light and needs `.vo`s for Verifier and its dependencies, not SpecIris).
5. If §6 Q1 = (b): plumb `evs` from `call_contract`/`call_lemma` (core) and `sexec_block` (`Verifier.v:1835`), with `refine_consume_ev` in VerifierRel's `rconsume_at`.

**Phase 2: produce hoist.** `hoist_secleak`, `produce_hoist_secleak`, `refine_produce`, `cext_produce`. Probe: a post with `secLeak k` written AFTER `T = k + c`, then the D0-style `rv_leaf` close (the old Phase 2 failure).

**Phase 3: full rebuild (needs Emiel's OK).** `make -j1 TIMED=1 -k`, 1.5× watchdog against the post-2c baselines. Then `RsaMontymulOuter.v` by hand (it is not in `_CoqProject`). This also checks PLAN-order-free-consume Phase 3.
- Every negative control is read. A newly passing control means either a true lemma or a soundness alarm, and is reported before anything else.
- Sentinels against their baselines. Watch RsaMontymul (`valid_mmq_loop`, the ≈11.5 GB kill region) and RsaCcopy (`or`).

**Phase 4: docs.** Delete the order rules for good: the rescoped text in cfgver-contracts, core-solver and cfgver-solve-vc (Emiel's "Rescope now, delete later"), archived verbatim. Add a scheduler section to core-monads. Record in the cfgver-gen-contract-internals asn_canon table that the class order is now only a performance hint.

**Then:** mmoRec (PLAN-arrv-auto).

## 5. Risks

- **R1 Proof effort of `refine_consume'`.** The relation on the continuation is new: it mixes an agenda Prop with the usual `□ᵣ`/forgetting. The first fallback is to state it in plain `RProp` terms, as VerifierRel's `rconsume_at` does. If it stalls, stop and report.
- **R2 Deferral can hurt `pick_pref` in a consume.** An asserted `secLeak` informs later asserted equations, and deferring it removes that information. In the consumes we have today, the `secLeak` atoms over unpinned evars are exactly the ones whose early assert was useless. To be measured.
- **R3 "Pinned to a variable" counts as unpinned.** If `x = y` with `y` a fixed variable eliminates `x`, the entry becomes `term_var y`, and atoms on it wait until the next rescan or the flush. That costs completeness or speed, not soundness (§6 Q2).
- **R4 VC shape changes everywhere.** solve_vc/rv_leaf scripts that depend on the order of residuals may need touching. The hoist puts publicness facts earlier, which is what `rv_leaf` wants.
- **R5 Build cost.** One full rebuild (Monads.v invalidates everything). The merge gate later costs another.

## 6. Open questions for Emiel

- **Q1 Evar seeding.** (a) Only the `∃` binders met inside the consume; no interface change. (b) `consume_ev asn ζ evs` with `consume := consume_ev []`; `call_contract`/`call_lemma` pass their `angelic_ctx` evars, and CFGVer's `sexec_block` passes the block's Σ evars. Recommended: (b). Without it the scheduler does not see the Σ variables of a block firing, which is the main place generated contracts are consumed. Cost: plumbing in Verifier.v and VerifierRel, but no new soundness argument (§3c).
- **Q2 Pinned test.** Recommended: the simple rule (still a bare `term_var` ⇒ unpinned), measured in Phase 3. Refine it to "a `term_var` of a variable some consume created" only if R3 shows up.
- **Q3 `or`.** Recommended: both branches inherit the agenda (simplest; soundness holds either way).
- **Q4 Flush order.** Recommended: rescan until nothing moves, then insertion order.
- **Q5 `asn_canon`.** Keep it in this PLAN, where it now only sets the order of chunks and the initial order of the agenda. Retiring it is a later, separately measured step. Recommended: keep.
- **Q6 A `pattern_match` on a scrutinee with an unpinned evar** still splits angelically at once, because the rest of the assertion lives inside its branches and cannot be deferred. Recommended: leave it, and note it in core-monads.

## 7. Decisions (Emiel, 2026-11-15)

- Q1: **(b) callers pass evars.** `consume_ev asn ζ evs`, `consume := consume_ev []`; `call_contract`/`call_lemma` and CFGVer `sexec_block` pass their `angelic_ctx` evars (Phase 1 step 5 is IN scope).
- Q2, Q3, Q4, Q6: **the recommendations as written** (bare `term_var` ⇒ unpinned; `or` branches inherit the agenda; flush = rescan to a fixpoint, then insertion order; a `pattern_match` on an unpinned scrutinee still splits at once, documented).
- Q5: **keep `asn_canon`.** Retiring it is a later, separately measured step.
- **GO for Phases 0–2, light builds only.** Report before the Phase 3 full rebuild.

## 8. Phase 0 result (2026-11-15)

Probe `Example/Rsa/ZZSched.v` (untracked; needs only `Example/Prelude` + `Contracts`, compiles in seconds). Harness: `run (∀Σ ; produce H ; ∃Σe (angelic_ctx, as a block firing / call_contract) ; consume Q)`, measured raw and after `cfg_postprocess`. Columns: raw has-error, raw node count, raw residuals (`∃x` angelic binder, `=x` vareq, a formula kind = an `assertk` left in the VC), then postprocessed has-error and residuals.

| case | bad order (raw) | good order (raw) | postprocessed |
|---|---|---|---|
| A `∃x. (x≠0 ∗ secLeak x) ∗ pc↦x` | 8; `relop`, `secLeak` left | 6; none | both clean |
| B block, Σe=[c]: `secLeak c ∗ pc↦c` | 6; `secLeak` | 5; none | both clean |
| C mmb-style `VY = y1++y2` before the 2 arrv's | 14; `propeq` | 13; none | both clean |
| D `arrv (ln_back e c0) c0 ∗ c0 = 0`, heap with TWO "t" arrays | **19; angelic `∨` over both arrays**, `propeq` | 11; no branch | both clean |
| E fetch shape, pc ↦ p+8 | 6; `secLeak` | 5; none | both clean |
| F checked_mem_read shape `secLeak inv ∗ match_bool inv …` | 12 = the good order: the angelic match on `inv` asserts `secLeak inv` itself; its `ERROR` is the dead readonly branch | 12 | both clean |
| N1/N2 control `∃x. pc↦x ∗ x≠v` (both orders) | ERROR | ERROR | ERROR |

Reading. In isolation, NO bad order fails today: the deferred-too-late atoms become residuals over evars that `solve_evars` substitutes away in postprocessing, and in D the unpinned search costs an extra angelic branch per candidate chunk. That matches old §9: the mmb failure appeared only inside a large VC (wrong leaves, no error node) and the mmq problem was cost (≈11.5 GB). So the Phase 1 unit check is SHAPE, not pass/fail: with the scheduler every bad row must equal its good row (no evar residual, no extra branch), and N1/N2 must still ERROR.

Negative controls for Phase 3 (unchanged from the old PLAN, 15 non-ZZ files with `Fail`): CountdownRec, MuladdParamLoop{D,G,I}, RsaCcopyGate, RsaCcopy, RsaMemcpy, RsaMemmove, RsaMemset, RsaMontymul, RsaSpikeArrv, RsaSpikeNest, RsaSpikeSb, RsaSpikeSub2, RsaSpikeSub. Baselines: old PLAN §9 post-2c numbers.

## 9. Phases 1–2 result (2026-11-15, d7a253b5)

**Phase 1 (consume scheduler, evs plumbing).** On §8's table, rows A, B, C, E and F now give bad = good, and N1/N2 still ERROR. Row **D is still worse** (19 vs 11 nodes, angelic ∨): the unpinned `arrv(ln_back e c0)` chunk is consumed before the pin `c0 = 0`, and the agenda defers formulas only. Open decision (HANDOFF).

**Decision (a), Emiel.** In concrete `CHeapSpec.produce` only, a `pattern_match` whose `pattern_match_relval` is `None` BLOCKS (`demonic_pattern_match_blk`, `Shallow/Monads.v`). Before, it errored, i.e. the produce was False on a secret scrutinee.

**Phase 2 (produce hoist).** In `Symbolic/Monads.v`: `asn_pull` moves `formula_secLeak` to the front of its sep-spine and lifts it out of `asn.exist` when it does not mention the bound variable (`lift_zero`, via `occurs_check`). It does not cross `or`/`pattern_match` branches; inside a branch it hoists that branch's own spine. `asn_hoist`, and `SHeapSpec.produce asn ζ := produce_raw (asn_hoist asn) ζ`. In `Refinement/Monads.v`: `produce_prepend`, `produce_commute`, `lift_zero_sound`, `produce_pull`, `produce_hoist` (concrete: produce hoisted ⇒ produce original), and `refine_produce` = `refine_prop_weaken` + `produce_hoist` + `refine_produce_raw`.

**Probe `Example/Muladd/ZZHoistD0.v`** (D0's invariant with `secLeakvar c ∗ secLeakvar k` moved AFTER `N = k + c`, no `asn_canon`):

| lemma | result |
|---|---|
| `zz_d0_canon` (real d0Rec) | green, 6.7 s |
| `zz_d0_late` (late secLeak, hoisted) | green, 2.7 s |
| `zz_d0_late_or` (late secLeak inside `or … false`, not hoisted) | FAILS, as the old Phase 2 did |

**(D) pins-first (2026-11-15, after Emiel's "Dynamic pins-first").** `Symbolic/Monads.v`: `spine_formulas` (the formula conjuncts of a sep-spine), `pin_pass` (assert each one that `is_pin` accepts under the current evs, re-testing after each; flag = "rescan due"), `pins_first` (pin_pass, then rescan if flagged). `consume'` calls it on entry to every spine: `consume_ev` (top), an `asn.exist` body, a `pattern_match` branch (with the flag preset to true, which replaces the old rescan there) and both `or` branches. The pins stay in place and are asserted again later, as `t = t`. Proof (`Refinement/Monads.v`): `refine_pin_pass` and `refine_pins_first` are pure weakening (an extra angelic assert; no relation between the pins and the assertion is needed); `refine_consume'` (pm/or/exist) and `refine_consume_ev` rewired. Light chain to Example/Prelude.vo rebuilt (3:50 wall, 4.9 GB). **§8 table now: every bad row = its good row, D included (11 nodes, no ∨; was 19 + ∨); D good unchanged at 11, so the double assert costs no nodes; N1/N2 still ERROR.**

**The real `rv_leaf` mechanism** (`ZZHoistD0Dbg.v` prints the one failing leaf). The claim "rv_leaf destructs only variables with a secLeak fact" was WRONG: it destructs every RelVal. With the equation first, S2 eliminates `k := N − c`, so the fact becomes the hypothesis `secLeak (−c + N)` (c public), and the goal `secLeak N` reaches `rv_leaf`. `rv_leaf` proves a secLeak goal only by `assumption`/syntactic equality and never unfolds `secLeak` (`projLeft = projRight`) for `bv_lin`. Checked interactively: on the exact leaf, `Fail solve [rv_leaf]`, while `unfold secLeak in *; cbn -[bv.add bv.mul bv.of_N] in *; bv_lin` closes it. Corrected in core-solver (S2) and old PLAN §9.


**Phase 3 result (2026-11-15 late): full rebuild GREEN.** `make -f Makefile.coq -j1 TIMED=1 -k` over all of `_CoqProject` (two passes, below), then `RsaMontymulOuter.v` by `coqc` (not in `_CoqProject`; `make` on its `.vo` is a silent no-op, since make knows no dependencies for it). Watchdog: 1.5× user CPU against post-T1 per-file times overlaid with the post-2c SegSpec-user times.
- **Negative controls:** all 15 files with `Fail` built (CountdownRec, MuladdParamLoop{D,G,I}, RsaCcopyGate, RsaCcopy, RsaMem{cpy,move,set}, RsaMontymul, RsaSpike{Arrv,Nest,Sb,Sub,Sub2}); no "has not failed". No control became provable.
- **Sentinels (user s, baseline in brackets):** MuladdParamLoopI 40.0 [38.4], CheckScalarParamLoop2 12.2 [12.1], Cmovznz4 15.5 [15.4], RsaCcopy 51.3 [50.6], RsaMontymul 550.6 / 10.85 GB [540–564; peak RSS 9.85–11.17 GB across past runs], MuladdParamVC 290.9 [279.7], MuladdParamTailVC 129.7 [127.5], RsaMontymulOuter 81.1 [77.5–83] (`solve_mb_vc` 45.3 [46.2]). Every Result file 0.95–1.03×. Peak RSS within ±5% everywhere.
- **Real cost increases:** VerifierRel 122.8 [97.9] (1.25×, the `rconsume_at` evs plumbing), GenSegment 13.8 [11.3]. Both under the cutoff.
- **Contention, not regressions:** pass 1's watchdog killed `Validity.v` at 23 s user [12.3]; it is library loading plus trivial proofs, and re-timed at 12.1 in pass 2. SolverLin 19.1 [7.1], Countdown 19.1 [7.6], MuladdParamClose 13.0 [7.0] showed the same ≈ +11 s in the same stretch of pass 1. Their neighbours MvSwap/Jumps were at 1.0×, so it was transient contention (the old PLAN §9 saw the same). They built green and were not re-timed.
- **One failure, fixed:** `Example/PaddedLoopResult.v:140` `iFrame: cannot frame` in ImplPre. Cause: old Phase 2 (`asn_canon` in `gen_seg_contract_at`, be2feac3) changed `plLink`'s precondition, but that phase rebuilt only the 40 SegSpec users and this file was not among them (last built post-T1). Fix mirrors `CountdownRecResult.v:165`: `cbn -[bv.of_N asn_canon]. rewrite asn_canon_interp. cbn -[bv.of_N].` Proof script only; the statement is unchanged. Now 20.6 s [20.55]. This is the "also checks PLAN-order-free-consume Phase 3" item, and it caught exactly this.


## 10. Phase 4 result (2026-11-15): docs

Done as planned, with one correction to the plan's premise "delete the order rules for good". Reading the code (`Symbolic/Monads.v`, `rescan_pass` oldest first, `flush` = rescan then `assert_all` in insertion order), written order is still the TIE-BREAK among deferred atoms that become ready together, and `pins_first` asserts a spine's pins before its other atoms. So:
- REMOVED (archived verbatim): "pure conjuncts last" as a correctness rule, the conjunct-order-bug diagnosis in cfgver-solve-vc, "consume walks ∗ left to right" in core-solver/core-monads.
- KEPT, reduced: (1) write a `secLeakvar` before an equation over the same variables, a tie-break for S2's `pick_pref` (R2 was never measured in a consume); (2) the pattern-match point (a match on an unpinned evar splits at once; the produce hoist does not cross branches); `checked_mem_read`/`mem_read` keep `secLeakvar "inv"` in front. Whether moving it after the match is now harmless (same-spine hoist) is untested.
- asn_canon: its class order is a hint (chunk order + initial agenda order); "publicness before equations" still pays for the same tie-break reason.
