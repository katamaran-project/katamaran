# cfgver-loop-vc: soundness (heavy side)

Moved verbatim from SKILL.md (moderate trim, context-economy review 2, 2026-11-18).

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
  - Proved ARM BY ARM (PLAN-cleanup-2 F1): `exec_stop_sound`,
    `exec_self_sound`, `exec_block_sound`, `exec_instr_sound` (each over
    `exec_sound_at`/`exec_cont`, resuming through `exec_resume`), tied
    together by the fuel induction `exec_sound_all`. A new `cexec_cfg_addr`
    arm is a new arm lemma plus one case there.
- `Adequacy.blockSound_of_loop_vc` is THE loop rule: `iLöb`, with the IH
  supplying `▷ selfSound`.
  - Premises: the VC `Hv`, `Hstrip : strip ab = cfg_instrs`, `Hbs` (inner
    blocks), `Hpl` (the invariant pins the placement; `seg_pre_placement`
    for a generated segment), and `Hfix` (the placement's value does not
    depend on the ENTRY valuation, stated semantically over `env.cat fx e1`
    vs `env.cat fx e2`; `Hpl` at the self-call's entry plus `Hfix` give
    v' = v). For `selfBlk` `Hfix` is `env.view` on the two empty entry
    envs.
  - The pin reaches the proof through `cself_of_self_of_blk`, which rewrites
    `cself_of (Some (self_of_blk b)) ι.[a↦_]` to the fixed half
    `inst (sub_cat_left (blk_entry b)) ι` (= `env.drop`).
  - Wrappers: `GenCompose.blockSound_of_loop_contract` (also takes `Hfix`),
    `blkValid_of_loop_blk` (any split block, takes `Hfix`), and for a generated block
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
