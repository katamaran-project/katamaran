# cfgver-arrays: auto-open and auto-close (symbolic side)

Moved verbatim from SKILL.md (moderate trim, context-economy review 2, 2026-11-18).

## Auto-open (PLAN-arrv-auto D3, 2026-11-10, symbolic side only)

Before a LOAD/STORE, `Verifier.auto_open` runs `clem_arrv_take_first w s t`
on the first arrv of the access width that STARTS at `peval (rs1 + sext
imm)`, when no `ptstomem`/`ptstomem_readonly` cell is already there and the
array's count does not peval to `0`. Otherwise it does nothing. It only
chooses the ghost, so the take's premise `n ≠ 0` must still be provable
(from the loop guard). A written `take_first` still works: it runs first,
and the cell it opens then stops the auto-open.

- The matches are syntactic modulo peval, and peval is NOT a normal form
  (`s - c` vs `s + 0xffffffff*c`; TODOS.txt), so a cell or array can be
  MISSED. That only costs completeness, not soundness.
- A take written on one of two same-tag arrays can match the wrong one
  angelically. That is the written CLem's ambiguity, not auto-open's
  (RsaCcopy's done and remaining "dv" arrays, PLAN-arrv-auto "D3 RESULT").

## Auto-close (PLAN-arrv-auto D4, 2026-11-10, symbolic side only)

At the stop of a LOOP VC only (`self = Some _`), before the post is
consumed, `Verifier.auto_close os` runs two groups of ghosts.

1. `count0` on each arrv whose count pevals to 0 and whose (w, s, t) is
   UNIQUE in the heap.
2. For each cell auto-open opened (`os`, newest first) that is still a
   cell, with a same-shape arrv based at `peval (p + s)`: `count0` (if that
   array is count-0 and was not in group 1), then `add_first`.

Ghosts written by hand are not folded.

- **Never let auto ghosts branch.** A `count0` on one of two same-tag
  arrays opens an angelic disjunction. A `vs = []` assumed inside it cannot
  be substituted into an equation assumed before it, which strands a true
  leaf that `rv_leaf` cannot close (RsaMemcpy `valid_ml_loop` in its
  pre-P3 done-array form, "D4 RESULT").
