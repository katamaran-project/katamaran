---
name: cfgver-endtoend-internals
description: >
  Internal proof structure of Katamaran CFGVer's wiring lemmas — library skill,
  normally reached from cfgver-endtoend or cfgver-memory. Consult when MODIFYING or
  extending cfg_instrs_endToEnd_gen / cfg_instrs_endToEnd themselves, or the
  cfg_instrs_verified_with_mem / cfg_instrs_safe_with_mem lemmas they build on:
  the proof body of cfg_instrs_endToEnd_gen, why the _with_mem variants exist
  (empty spatial context in ImplPre), the implicit-argument asymmetry, what the
  wiring proofs carry and materialize, and the section-implicit traps. For USING
  the wiring see cfgver-endtoend.
---

# End-to-end wiring lemmas: proof internals

How the wiring lemmas in `EndToEnd.v` are proved inside: needed when extending
them, not when calling them.

> Only `cfg_instrs_endToEnd_gen` has a real proof body (data at any disjoint
> addresses, `Adequacy.instrsAndDataMemory_at`). `cfg_instrs_endToEnd`
> (data = `[]`) is a short `refine` of it. The whole-program bridge
> `GenProg.gen_prog_noninterferent` applies `_gen` and builds its `ImplPre`
> from `gen_implpre` + `gen_implpre_data` (→ **cfgver-gen-contract-internals**,
> "The bridge's precondition chain"). The older `gen_contract_noninterferent_*`
> bridges, `cfg_instrs_endToEnd_with_memory` and their memory `ImplPre` lemmas
> (`gen_implpre_mem*`, the classed `gen_implpre_mem_class`) were removed in
> PLAN-cleanup Phase 4; their notes are archived in
> `.claude/archive/cleanup-skills-generator-family-2026-11-19.md`.

## Proof body of `cfg_instrs_endToEnd_gen`

After `adequacy_gen_RiscVNStepsExitCond_strong` and splitting the leak
invariant off the memory resource:

```coq
iMod (@instrsAndDataMemory_at _ _ μ1 μ2 init_addr ws_instrs data_specs instrs
        Hlen μinit1 μinit2 HLayout with "Hmem") as "[H Hmemdata]".
rewrite (something_memory data_specs HpubMem).   (* all-NonSyncVal → public form *)
iSplitR "".
- iApply (cfg_instrs_safe_with_mem γ1 γ2 data_specs μ1 μ2 valid_contract).
  all: eauto.
  iIntros "(Hregs & Hmem & Hpriv & #Hinv')".
  iApply ImplPre.          (* NOT iApply (ImplPre Σ'): Σ is inferred *)
  rewrite <- (something_registers HpubReg).
  iFrame "Hmem ∗ #".
  by iFrame "∗ #".         (* second iFrame closes the residual after the first *)
- (* the leak invariant: trace_full_frag_eq on both sides *)
```

- **`contract` is IMPLICIT**: under `Set Implicit Arguments` it is inferable from
  `valid_contract : ValidCFGVerifierContract contract`, so passing `contract`
  positionally is a type error ("`contract` has type `CFGVerifierContract` while
  it is expected to have type `ValidCFGVerifierContract ?contract`"). Pass the
  validity instead.
- `iApply (ImplPre Σ')` fails with "expected gFunctors": `Σ` is explicit in
  `forall`-with-typeclass position; apply with no argument and let the ambient
  Iris context infer it.
- The **double `iFrame`** is load-bearing: the first frames the register/privilege
  resources, the second closes the residual `interp_gprs` goal. Omitting the second
  surfaces as a "Wrong bullet" error later.
- `rewrite <- (something_registers HpubReg)`: the goal at that point already has
  `interp_gprs_with_public_registers`, so the rewrite goes right-to-left (the lemma's
  LHS is the non-public form).

## Why the `_with_mem` variants exist

The (long-deleted) memory-free `cfg_instrs_safe`'s `ImplPre` started with an **empty Iris spatial context** — outer
hypotheses are invisible inside it, so memory ownership held outside cannot be
framed in (`iFrame "Hmemdata …"` fails with "not found"). `cfg_instrs_safe_with_mem`
threads `interp_mem_with_public_memory μ1 μ2 data_specs` through as a conjunct in
`ImplPre`'s domain instead.

## Implicit-argument asymmetry

`Set Implicit Arguments` makes `data_specs, μ1, μ2` implicit in
`cfg_instrs_verified_with_mem` (they appear in `ImplPre`'s type; first explicit
argument is `γ1 : RegStore`) but **explicit** in `cfg_instrs_safe_with_mem`
(explicit: `γ1, γ2, data_specs, μ1, μ2, contract`). Passing `data_specs` where a
`RegStore` is expected is the tell.

> **Unification will not solve `map f ?l ≡ []`.** `eapply` on a `map S ?l =
> map S ?l` lemma against `[] = []` fails with *"Unable to unify `map S ?M =
> map S ?M` with `[] = []`"*. When a lemma's conclusion has a `map f ?l` slot
> you want at `[]`, supply `l` by **name**: that route goes through
> *conversion* (`map f [] ≡ []` definitionally) rather than unification.
> Likewise `[] ++ B` reduces definitionally while `A ++ []` does not (for a
> variable `A`).

`gen_init_mem` splits over `++` by stdpp's `omap_app` (`unfold gen_init_mem.
apply omap_app.`); do not hand-roll the induction: `cbn` rewrites `omap` to
`list_omap` while the IH keeps it folded, so `rewrite IH` finds no subterm.

## What the wiring proofs carry and materialize

The chain threads the gmap instruction ownership
`ptsto_instrs (instrs_of_list (bv.of_N init_addr) instrs)` over the plain
`instrs : list AST` (= `cfg_instrs contract`, via the `contractInstrs` premise),
materialized from raw memory by `instrsAndDataMemory_at`
(code + data words) / `intro_ptsto_instrs` — internally via `big_sepM_insert` with
side condition `instrs_of_list_fresh`. There is no `strip`/`fmap` bridge in
`cfg_instrs_endToEnd*`: that projection
happens ONCE, where `cfg_instrs_verified[_with_mem]` unseal
`ValidCFGVerifierContract` at the top of their proofs (the annotated `instrs'`
exists only from there to the `Qed`; its `blocksSound` comes from
`blocksSound_of_annotsValid`).

## Traps in this file

- **Section implicits differ from top level.** Under `Set Implicit Arguments`
  an argument that occurs in a later premise's TYPE becomes implicit inside a
  section (`μ1`/`μ2` in a lemma whose `HInitMem1` mentions them). Passing it
  positionally reports a type mismatch that reads like a statement bug
  (`"μ1 has type Memory while RelVal ty_xlenbits was expected"`), and Coq's
  `(x := v)` accepts implicit names only (`Wrong argument name …`).
- `gen_init_mem` lemmas by induction need `unfold gen_init_mem in *`:
  unfolding in the goal only leaves the IH folded and `rewrite IH` finds no
  subterm.
- In this file's notation environment `rewrite A, B` (comma form) is a **syntax
  error**, and so is a one-element delta flag `cbn [map]` (while
  `cbn [map List.filter]` parses) — write two `rewrite`s and `cbn [List.map]`.

## Register-machinery reference

The two-world register ownership predicates these proofs manipulate
(`declare_public_registers`, `interp_gprs_with_(public_)registers`,
`something_registers`, `declare_pub_*`) are documented in
`.claude/skills/cfgver/references/registers.md`.
