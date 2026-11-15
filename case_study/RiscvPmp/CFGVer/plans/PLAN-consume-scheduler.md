# PLAN-consume-scheduler: the engine, not the author, decides when a pure atom runs

Status: DECIDED (2026-11-15, §7). GO for Phases 0–2 (light builds only); the full rebuild (Phase 3) still needs Emiel's OK.
**HANDOFF (2026-11-15, after Phase 0).**
- LANDED: this PLAN, drafted and decided (§7); Phase 0 probe + result (§8). No core code changed yet.
- GREEN state inherited from PLAN-order-free-consume 6e072099: light check only (Verifier chain, SpecIris, MuladdParamClose, RsaSpikeArrv, RsaMemcpy). Everything else downstream of Verifier.v is STALE until Phase 3's full rebuild.
- NEXT: Phase 1 (consume scheduler + `refine_consume'`, with Q1(b) evar plumbing incl. Verifier.v `sexec_block` and VerifierRel `rconsume_at`). Its unit check is §8's table: every "bad" row must equal its "good" row (raw size and residuals), N1/N2 still ERROR. Then Phase 2 (produce hoist). Light builds only. Load `rocq-implementation` before the first `.v` edit.
- WAITING ON EMIEL: nothing until the end of Phase 2; then the OK for the Phase 3 full rebuild.
- Still open from the old PLAN: the ≈11.5 GB SIGKILL source (old §9); raw `asn.chunk_angelic` in MuladdParamLoopD(0/Ang)/MuladdParamTail (not in scope).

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
