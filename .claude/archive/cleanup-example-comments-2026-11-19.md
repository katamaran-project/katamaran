# Example-file history comments removed by PLAN-cleanup Phase 6 step 4 (2026-11-19)

Verbatim removed text. The ZZ-probe citations (A9) in 13 example files were reworded (or pointed at
orphaned-probes-2026-11-18.md); see the commit diff.

## Rsa/RsaSpikeNest.v header
    Was: done arrays, xv = rev xd ++ xr, and seeds / hand-backs around each block.   (suffix form, PLAN-arrv-auto P3, 2026-11-12)

## Cmovznz4.v
    (previously hardcoded right after the instruction region at 0+116/132/148)

## Jumps.v
    The program used to be the lone `[BEQ X1 X0 8]`, with TWO exits: the fall-through at +4 and the branch
    target at +8 (extra_exit_offs = [8]). ... To REVERT: restore `[BEQ X1 X0 true_offset] [8%N] ... 3` here
    and the HexitOffs proof in JumpsResult.v from the commit before this change.   (2026-09-25, PLAN-exit-targets.md 4a)

## CountdownComposed.v
    the hand-written `head_exitCond` / `tail_exitCond` that used to restate them concretely are gone.
    Their comment argued for an EQUALITY test over `pc >= end` ... which is now how every contract works.
