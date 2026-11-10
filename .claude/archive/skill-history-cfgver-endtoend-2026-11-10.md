# Removed from .claude/skills/cfgver-endtoend/SKILL.md, 2026-11-10 (skill trim: history to archive)

## The `cfg_instrs_endToEnd` call pattern

`my_cfg_contract` / `valid_my_cfg_contract` are placeholders for a **hand-written**
concrete-base (`Σ = [ctx]`) contract. None of CFGVer's own examples supply one any
more: since the Phase 4.2 parametric migration each `Example/*.v` proves only a
`valid_*_cfg_contract_param` VC and reaches its concrete result as a corollary of the
parametric theorem, so the concrete-base contracts and their VCs were removed as dead
