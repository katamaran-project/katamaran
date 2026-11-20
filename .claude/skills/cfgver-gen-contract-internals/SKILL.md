---
name: cfgver-gen-contract-internals
description: >
  Internal machinery of the Katamaran CFGVer contract generator — library skill,
  normally reached from cfgver-gen-contract. Consult when MODIFYING or extending the
  generator itself, not when merely specifying a program: the gen_reg_asn / gen_pre /
  gen_regs_q / gen_data_at assertion builders, gen_public_regs, the once-and-for-all
  gen_implpre lemma (Iris register ownership entails the interpreted gen_pre), the
  segment generator (one generator, the exit a term), declare_public_registers and
  the declare_pub_* helpers with their implicit-argument and Forall_nil pitfalls.
  For USING gen_prog_contract see cfgver-gen-contract.
---

# Contract-generator internals

How `gen_prog_contract`'s pieces are built and proved. Users specifying a
program need only **cfgver-gen-contract**; this skill is for changing the
machinery (new spec forms, new assertion shapes, extending `gen_implpre`).

There is one generator family (PLAN-cleanup Phase 4 removed `GenContract.v`
and the older `gen_contract*` builders; their internals are archived in
`.claude/archive/cleanup-older-generator-family-2026-11-19.md` and
`.claude/archive/cleanup-skills-generator-family-2026-11-19.md`). Everything
on the contract side lives in `GenSegment.v`: the kernel-vocabulary builders
`gen_reg_asn`/`gen_pre` (§1, kept because `gen_implpre` is stated over them),
the base-relative `gen_regs_q` (over `reg_spec_q`), `gen_data_at` (over
`data_spec`), `gen_seg_contract_at` and `gen_prog_contract`. The bridge side:
`gen_implpre` / `gen_implpre_data` in `EndToEnd.v`, and
`gen_prog_noninterferent` in `GenProg.v`, which chains them.

## The bridge's precondition chain

`GenProg.gen_prog_noninterferent` applies `EndToEnd.cfg_instrs_endToEnd_gen`
and proves its `ImplPre` in three steps:

1. `gen_implpre (map (concretize_reg_q ι) regs)`: Iris register ownership ⊢ the
   kernel `gen_pre` of the concretized register list (below);
2. `GenProg.gen_regs_q_concretize` (premise `Forall (reg_q_sync ι) regs`, the
   `repeat constructor` bullet): that `gen_pre` ⊢ `gen_regs_q regs`;
3. `gen_implpre_data` over `gen_prog_ζ`: public-memory ownership ⊢
   `gen_data_at` of the data specs, with the array values CHOSEN as
   `data_vals ι off μ1 μ2 ds` after the runs (premises `data_ok`,
   `declare_init_memory` of `gen_init_mem (concretize_data ι off ds)`).

## Assertion builders

```coq
Definition gen_reg_asn {Σ} (s : reg_spec) : Assertion Σ :=
  let '(r, sp) := s in
  match sp with
  | Known v => r ↦ᵣ term_val ty_xlenbits v
  | Public  => asn.exist "v" ty_xlenbits (r ↦ᵣ term_var "v" ∗ secLeakvar "v")
  | Secret  => asn.exist "v" ty_xlenbits (r ↦ᵣ term_var "v")
  end.

Definition gen_pre {Σ} (specs : list reg_spec) : Assertion Σ :=
  List.fold_right (fun s acc => gen_reg_asn s ∗ acc) ⊤ specs.
```

`gen_regs_q` (`GenSegment.v`) is the same fold over `reg_spec_q`, with
`Known (PQAt b bIn k)` giving `r ↦ᵣ addr_off b k ∗ secLeak (addr_off b k)`
(`addr_off` collapses a zero offset to the bare `term_var b`, which the VC
needs syntactically). (The memory analogues
`gen_mem_asn`/`gen_mem_pre` over concrete `mem_cell`s went with
`GenContract.v`; data is `gen_data_at` now.) `r : gpr`
reaches `↦ᵣ` (which takes a `RegIdx`) through the coercion `gpr_idx`
(`Tables.v`). **An Ltac `match goal` pattern does NOT insert that coercion**:
write `asn_regidx_pts (gpr_idx r) ?t`, not `asn_regidx_pts r ?t` (the latter
silently never matches — `GenProg.gen_regs_q_concretize`).
`gen_pre [] = ⊤`, so the empty-spec case degenerates gracefully.

```coq
(* SpecLists.v (proof side; the kernel states regs_sat): the Public entries' registers.  The Iris layer
   (IrisInstanceBinary.v, shared) still wants a sigma list; EndToEnd.v's
   pub_regs_sig converts at the bridges. *)
Definition gen_public_regs (specs : list reg_spec) : list (Reg ty_xlenbits) :=
  base.omap (fun '(r, s) => match s with Public => Some (gpr_reg r) | _ => None end) specs.
```

## `gen_implpre` — the once-and-for-all `ImplPre`

```coq
Lemma gen_implpre `{sailGS2 Σ}
    (specs : list reg_spec) (γ1 γ2 : RegStore)
    {Σ0} (ι : Valuation (Σ0 ▻ "a"∷ty_xlenbits))
    (HpubReg : declare_public_registers γ1 γ2 (gen_public_regs specs))
    (HND : NoDup (map reg_spec_idx specs))          (* reg_spec_idx := gpr_idx ∘ fst *)
    (HInitRegs1 : …) (HInitRegs2 : …) :
  interp_gprs_with_public_registers γ1 γ2 (pub_regs_sig (gen_public_regs specs)) ⊢
  asn.interpret (gen_pre specs) ι.
```

Converts Iris register ownership into the interpreted symbolic `gen_pre`. For public
registers it uses `regPstsTo_sync_is_nonsync` to unify `NonSyncVal v v` into
`SyncVal v`. The `ι` context is generalized over `Σ0` so the same lemma serves
the parametric-base bridge. A ~130-line Iris induction: extensions should
reuse it (as `gen_prog_noninterferent` does, via the concretize step
`gen_regs_q_concretize`) rather than re-prove it.

## The segment generator: one generator, the exit a TERM

`GenSegment.gen_seg_contract_at base base_a ex code fl regs extra_pre post`
is the ONE block generator — loops, straight segments and FUNCTIONS alike.
`gen_seg_contract … target …` is its abbreviation at `exit_of_off base target`
(a proof that `cbn`s through it needs `gen_seg_contract_at` in the list too).
A function is `gen_seg_contract_at … (term_var "r") … (secLeakvar "r" ∗ pre) …`
with `X1 ↦ᵣ term_var "r"` in pre: the block is entered from every call site
with whatever X1 holds and resumes at `subst cfg_exit`. Validity:
state the block as a `GenSegment.SegSpec` (`MkSegSpec "q" (ExitOff t |
ExitRet "r") code fuel regs pre post`; `ss_contract`/`ss_blk`; for `ExitRet`
the `secLeakvar "r" ∗` is added by `ss_contract`, so `pre` omits it) and
prove it with `GenCompose.blkValid_of_spec`. Inside, `blkValid_of_seg_at_blk`'s
ONLY exit-specific premise `Hex` is "the precondition makes the exit a
SyncVal" (`etable_rel`), discharged by `hex_of_offset_exit` (via
`seg_exit_sync_off`, from the placement) or `seg_exit_sync_pub` (the leading
`secLeak r`). Worked case: `Example/Rsa/RsaSpikeSub.v` (`br_i31_sub`). The
model's JALR is `pc := rs1 + imm` (no `& ~1`), and `is_exit` is syntactic, so
a function's VC needs no "return address outside the code" premise.

**`asn_canon` fixes the conjunct order of every generated pre and post**
(`GenSegment.v` §2b, PLAN-order-free-consume T2). `gen_seg_contract_at`
flattens the assertion to a telescope, hoists every `∃` through `∗`, and
stable-sorts the conjuncts by `Canon.fcls`. "Bound" means the conjunct
mentions a hoisted `∃` binder (`Canon.fm_bound`; a tuple, record, user
predicate or `formula_prop` counts as bound):

| class | conjuncts |
|---|---|
| 0 | `secLeak` over free variables only |
| 1 | equation with a bare-variable side, free only; or a PIN `x = t` (x a bare ∃ binder, t binder-free, `Canon.is_pin`) |
| 2 | chunks, `asn.or`, `pattern_match` |
| 3 | `secLeak` mentioning a binder |
| 4 | equation with a bare-variable side, mentioning a binder, not a pin |
| 5 | other pure, debug |

Since PLAN-consume-scheduler this order is only a HINT. The consume scheduler
(**core-monads**) defers an atom until its evars are pinned and runs pins
first, at run time, so the class order no longer decides success. It still
sets the chunk order, and the written order that breaks ties between
deferred atoms. That is why "publicness before equations" (classes 0/3
before 1/4) still pays: S2's `pick_pref` decides from the facts already known
(**core-solver**). Retiring `asn_canon` is a separate, measured step (PLAN-consume-scheduler
Q5). An assertion containing a `pattern_match` is returned
UNCHANGED (`has_pm`). Soundness: `asn_canon_interp` (`⊣⊢`) and
`asn_canon_interp_ext` (under `extend_to_minimal_pre`). A proof that reads the
shape of a generated contract does
`cbn -[… asn_canon]. rewrite asn_canon_interp. cbn …` (worked cases:
`GenCompose.blkValid_of_spec`, `Example/CountdownRecResult.v`).

A NON-LEAF function (worked case `Example/Rsa/RsaSpikeSub2.v`, a caller with
a frame and a tail call): its `code` is ITSELF AND ITS CALLEES as linked —
a block's table must hold every pc its run reaches, and a callee is reached
through a block on the callee's first instruction, so it must be in the
table. Pin `sp` and the callee-saved `s_i` to the SAME logic variable in pre
and post (that is what lets the caller keep its pointers across the call),
and own the frame as `gen_data_at (sub_id Σ) (t_add sp (-16)) [DCell Secret; …] [env]` — the
generator's cell form, so a whole-program `gen_prog_contract` stating
`DPtr (sp − 16)` + the same cells hands them over unchanged. A tail call's
block exit is the caller's own `r` reloaded by `lw ra`; that only matches
the caller's exit because `peval` drops the same-width `sext` every `lw`
produces (`PartialEvaluation.peval_sext`). Without it the
symptom is `"sexec_cfg_addr: no instruction key matches this pc term"` with
`secLeak (sext r)` in the dumped path condition.

## Register machinery

The two-world register predicates `gen_implpre` builds on
(`declare_public_registers`, `interp_gprs_with_(public_)registers`,
`something_registers`, `regPstsTo_sync_is_nonsync`, the `declare_pub_*` helpers and
their pitfalls) are documented in `.claude/skills/cfgver/references/registers.md` —
read that file when working on this layer.
