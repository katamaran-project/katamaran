# Removed from .claude/skills/cfgver-endtoend-internals/SKILL.md, 2026-11-10 (skill trim: history to archive)

## End-to-end wiring lemmas: proof internals

> **Since 2026-10-02 only `cfg_instrs_endToEnd_gen` has a real proof body**
> (data at any disjoint addresses, `Adequacy.instrsAndDataMemory_at`).
> `cfg_instrs_endToEnd` (data = `[]`) and `cfg_instrs_endToEnd_with_memory`
> (contiguous data, via `contig_data_layout`) are short `refine`s of it, and
> the non-memory `cfg_instrs_verified`/`cfg_instrs_safe` were DELETED as dead.
> The register-path body below is historical (the idioms still apply inside
> `_gen`, which uses `cfg_instrs_safe_with_mem`).

## The unified bridge (`gen_contract_noninterferent_u`)

Since 2026-08-18 there are only **two** real bridge implementations —
`gen_contract_noninterferent_u` (general) and `_u_simple` — over
`gen_contract_u`'s two data lists. `_param`, `_param_simple`,
`_rel_classed_simple` and `_rel_bytes_simple` survive as *thin delegations*, which
is deliberate: calling `_u` directly costs a goal rewrite, two mandatory named
implicits, an ordering line and two extra bullets **at every call site**, so the
wrappers exist to absorb that instead of exporting it to 13 `Result` files. The
three general bridges (`_rel`, `_rel_classed`, `_rel_bytes`) were deleted.
**`_rel` came back 2026-09-29** as a THIRD real implementation (not a
delegation: it is unclassed, so its memory half is `gen_mem_pre_rel_concretize`
+ `gen_implpre_mem`, the pre-classing route) for the flat muladd with loop
blocks, whose entry ghosts need one existential per cell. Its exit is
`init_addr + 4·|instrs|`; a caller stating a literal exit must `replace` it
into that form first, or naming `bound`/`fuel` makes the `eapply` miss.

## The unified bridge (`gen_contract_noninterferent_u`)

`declare_init_mem_app`. This is the generalisation the old `_bytes` bridge's
header comment explicitly asked for, having fixed its word list to `[]` to avoid
exactly this split.
## Implicit-argument asymmetry (fragments)

Verified in 9 ms on a scratch probe — (opening of the "Unification will not solve `map f ?l ≡ []`" note)
