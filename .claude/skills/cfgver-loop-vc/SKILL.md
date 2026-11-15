---
name: cfgver-loop-vc
description: >
  Katamaran CFGVer loops and blocks: the loop contract (invariant as
  precondition, fixed vs entry parameters), its VC cfg_vc_loop and the
  executor's self-call at the loop head (SelfCall, self_of_blk, is_head,
  CSelf, selfSound), the loop rule blockSound_of_loop_vc (Löb), blocks
  (ai_block, sexec_block_chk / blk_code_in, BlkAnnot, blk_exit) and the typed
  V-lists (AnnotInstrV, blkValid, blkValid_of_spec). Name-only; gated by
  content in the skill-path guard.
---

# CFGVer loop VC, self-call, blocks

Part of the **cfgver-executor** hub. History:
`.claude/archive/skill-history-cfgver-executor-2026-11-10.md` ("Loops: the LOOP
VC") and `.claude/archive/loop-rule-2026-10-14.md`.

> **On `issue/arrv-auto` (PLAN-arrv-auto), not yet merged.** The self-call
> REPLACED PLAN-loop-rule's "stop at the head". Light side (R1) and heavy
> side (R2, 2026-11-10) both build. P3 moves the loops to split
> fixed/entry blocks in the suffix form: RsaCcopy, LoopN (with its users
> Muladd's tail, RsaSpikeSub, RsaSpikeNest) and montymul (mmt/mmq/mmb, and
> the outer loop `mmoRec` in `RsaMontymulOuter.v`) are done; `rv_chain` is
> deleted. P4 (2026-11-16) removed the user-less `clem_arrv_lockstep`.

## The loop contract

- A loop is a BLOCK whose contract's precondition is the INVARIANT.
- `BlkAnnot` is `{| blk_fixed; blk_entry; blk_contract |}`, with
  `blk_ctx b := blk_fixed ▻▻ blk_entry`:
  - FIXED parameters never change across trips: base pointers, totals.
  - ENTRY parameters are this trip's entry values: cursor, remaining count,
    suffix values.
- The post may mention both (VeriFast's `old_i`, `cs0`).
- A TOTAL parameter (`T = d + n`, `N = k + c`) carries how much was done; the
  solver pins it at a firing site.
- No annotation marks a loop.
- Partial correctness: the invariant must be preserved, not ensure termination.

## The VC: `Contracts.cfg_vc_loop b a`

```coq
cfg_vc_loop b a := cfg_map (blk_contract b) (fun p ex P _ fl Q =>
  safeE (cfg_postprocess (CFG_VC_loop_triple b p ex P a fl Q)))
(* = scfg_loop_verification_condition b (extend_to_minimal_pre P)
       (table_of_list p 0 a) ex fl (loop_post ex Q) wnil *)
loop_post ex Q := (an = ex) ∗ Q          (* the head disjunct is GONE *)
```

`scfg_loop_verification_condition b` runs `sexec_triple_addr (Some
(self_of_blk b))`. `self_of_blk b := MkSelfCall b (subst (sub_cat_left
(blk_entry b)) sub_wk1)` pins the block's FIXED parameters to this run's own.

**The self-call** (`sexec_cfg_addr`, arm `negb first && is_head tbl apc`):
1. `sexec_block_at (sc_blk sc) (subst (sc_fix sc) trans) apc`. The fixed
   parameters come through `trans`; only the ENTRY ones are angelic. The block
   consumes the invariant and produces the post.
2. `demonic np`.
3. Continue at the block's exit, where the run stops. In a loop VC the stop
   first runs `auto_close` (folds the cells auto-open opened and empties
   count-0 arrays; cfgver-arrays "Auto-close"), and only then consumes
   the post.

So the back edge is a NON-tail call (VeriFast/Tuerk). Work done before it stays
in the FRAME and is consed back after the call, so no done arrays and no ghost
`VM` are needed.

There is no `blk_code_in` check at the self-call: the block's code is this
table.

- `is_head` compares against the table's FIRST key.
  `Contracts.is_head_table_of_list` (reflexivity) shows that this is "pc =
  placement" for the loop VC's table.
- `first` makes the run START at the head without calling itself.

**Concrete mirror** (Emiel 2026-11-09, "Pinned mirror"):
- `VerifierRel.CSelf := option {b & Valuation (blk_fixed b)}`, computed by
  `cself_of self ι0`.
- `cexec_cfg_addr … self first` has a third angelic arm, stop | self | execute,
  which runs `cexec_block_at b fx v`.
- `is_head` is one-way like `is_exit`.

## Soundness (heavy side)

- `Adequacy.selfSound words instrs self` is persistent. It holds for `None`.
  For `Some (b, fx)` it says that whenever the precondition holds at `fx`,
  `ent` and address `v`:
  - `blk_span v b ⊆ ai_instr <$> instrs` (the pin: the precondition fixes the
    placement, so only the head qualifies), and
  - `∀ v, blockSound words v b`.
- `sound_exec_cfg_addr_myWP2 self first` takes `blocksSound ∗ (if first then ▷
  selfSound else selfSound) ∗ …` and concludes `myWP2_from first`.
  - At the entry step the run takes a machine step before anything can stop.
    That step strips the `▷` (`later_if`).
  - The step is an instruction, or a block, which earns its step through
    `blockSound`, whose conclusion is `myWP2_step`.
- `Adequacy.blockSound_of_loop_vc` is THE loop rule: `iLöb`, with the IH
  supplying `▷ selfSound`.
  - Premises: the VC `Hv`, `Hstrip : strip ab = cfg_instrs`, `Hbs` (inner
    blocks), `Hpl` (the invariant pins the placement; `seg_pre_placement`
    for a generated segment), and `Hfix` (the placement's value does not
    depend on the ENTRY valuation, stated semantically over `env.cat fx e1`
    vs `env.cat fx e2`; `Hpl` at the self-call's entry plus `Hfix` give
    v' = v). For `selfBlk` `Hfix` is `env.view` on the two empty entry
    envs (`blkValid_of_loop_contract`).
  - The pin reaches the proof through `cself_of_self_of_blk`, which rewrites
    `cself_of (Some (self_of_blk b)) ι.[a↦_]` to the fixed half
    `inst (sub_cat_left (blk_entry b)) ι` (= `env.drop`).
  - Wrappers: `GenCompose.blockSound_of_loop_contract` (also takes `Hfix`),
    `blkValid_of_loop_blk` (any split block, takes `Hfix`), its `selfBlk`
    corollary `blkValid_of_loop_contract`, and for a generated block
    `blkValid_of_seg_at_blk`. **Call sites use `blkValid_of_spec s LV _
    Hcode Herase Hv`** for a `GenSegment.SegSpec` `s` (`MkSegSpec "q"
    (ExitOff t | ExitRet "r") code fuel regs pre post`, block `ss_blk s`,
    contract `ss_contract s`; PLAN-segspec). It discharges `Hex` by the
    exit kind and `Hfix` itself; `Hcode`/`Herase` are `eq_refl` for a
    block-free body. `seg_vc_loop b` takes the BlkAnnot.
- The top-level triple lemma `sound_cexec_triple_addr_myWP2` is specialised
  to `self := None` (its only caller is the top-level VC); `_w` stays
  generic and takes `▷ selfSound … (cself_of self ι.[a↦_])`.
- Every block is verified by its loop VC. Top-level programs stay on `cfg_vc`.

## Blocks inside a run

- **Firing** (`ai_block ai = Some b`): `sexec_block_chk tbl b apc :=
  if blk_code_in tbl apc (cfg_instrs (blk_contract b)) then sexec_block b apc
  else error`.
  - `blk_code_in` checks each block instruction at `apc`, `apc + 4`, … modulo
    `peval`.
  - The concrete side ASSERTS `cblk_code_in`; Adequacy turns it into
    `blk_span ⊆ …` with `cblk_code_in_sub`.
  - Refinement pairs it with ONE lemma, `rexec_block_chk`. Keep it a wrapper
    around `sexec_block`, not an `if` around the bind chain.
- **Where a block resumes:** at its contract's exit, `subst (cfg_exit c)
  evars` (symbolic) and `blk_exit b ι` (concrete). `blockSound` concludes
  `pc ↦ᵣ blk_exit b ι`.
- **Ghosts on an instruction that carries a block NEVER run.** The block
  replaces the whole record. Seeds go in `ai_ghost_after` of the instruction
  BEFORE the block (cfgver-arrays).

## Annotations that carry their validity

- `Verifier.AnnotInstrV Valid` is `AnnotInstr` with `aiv_block : option
  (BlkAnnotV Valid)`, a block plus a proof `vb_ok`. `eraseV` forgets the proof.
- `Adequacy.blkValid b := ∀ Σ GS words v, ⊢ blockSound words v b`. It has no fit
  premise: `GenCompose.seg_pre_bound` reads the bound off a generated segment's
  precondition.
- `Adequacy.blocksSound_of_V` derives the executor's block premise from a V-list.
- V-lists mention `blkValid`, so they live in heavy `*Result.v` files, never in a
  light `Example/*.v`.

## Worked example

- `Example/CountdownRec.v` defines `cdRec` (`valid_cd_rec : cfg_vc_loop …` plus
  negative controls) and `cdLink`, an outer program that STARTS at the loop
  block.
- `Example/CountdownRecResult.v` has:
  - `cdRecBlk_valid := blkValid_of_spec cdSpec …`;
  - `cd_link_annotV`;
  - `cdLink_valid`;
  - `countdown_rec_noninterferent_param`.

Migration of the loops to the self-call form: PLAN-arrv-auto P3. A split
SUFFIX-form block: `Example/Muladd/MuladdParamLoopN.v` (`lnBlk`, fixed
`[q; eM; eX]`, entry `[n; rM; rX]`), its heavy side
`MuladdParamResult.in_valid` / `RsaSpikeNestValid.in_loop_valid` (the
`blkValid_of_spec lnSpec …`).

## DON'Ts

- Don't add a `loop` flag or a head stop back. The head stop was a TAIL call,
  which forced all done work into the invariant (PLAN-arrv-auto, "Why: our loop
  rule is a TAIL call"; archive `loop-post-head-disjunct-2026-11-09.md`).
- Don't make the concrete self-call fully angelic. It would need a code-in check
  or a head guard (PLAN-arrv-auto R2).
- Don't verify a block by an ordinary (non-loop) VC: that path was deleted
  (TODO I7, 2026-10-15).
