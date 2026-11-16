# Removed from .claude/skills/cfgver-memory/SKILL.md, 2026-11-10 (skill trim: history to archive)

## Types and definitions

The old `mem_spec := Val ty_word * bool` pair is gone (PLAN-spec-layer D18);
`cell_addr`/`cell_pub` are its two projections.

```coq
```

## `instrsAndDataMemory_at` (data ANYWHERE) and `instrsAndDataMemory`

**The contiguity restriction was never in the trusted statement**
(`noninterferent_strong` takes a `mem_layout` of blocks at arbitrary addresses)
— only in this lemma's old premise. Real pointer arguments need no trusted change.
