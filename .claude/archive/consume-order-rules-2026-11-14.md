# Consume-order authoring rules, archived 2026-11-14

Rescoped by PLAN-order-free-consume Phase 3: T1 (angelic chunk consume) made chunk order free; T2 (asn_canon) fixes the order of generated segment contracts. The rule stays for hand-written contracts until the consume scheduler lands.

## .claude/skills/cfgver-contracts/SKILL.md (lines 159-181)

### `∗` ORDER MATTERS in a consumed assertion: pure conjuncts LAST

`consume` walks `∗` left to right, and a `SepContract`'s logic variables arrive
as unconstrained ANGELIC evars (`call_contract`; only those in
`sep_contract_localstore` are pinned up front). A pure conjunct (`secLeakvar
"x"`, `asn.formula …`) placed BEFORE the chunk that pins `"x"` is asserted about
an unknown evar, cannot be discharged, and leaks one residual per call. After
`solve_evars` substitutes the variable, the leftover PRINTS as something
trivially true. Mechanism: **core-solver**.

So **a pure conjunct goes after whatever chunk pins its variable**
(`sep_contract_fetch_instr`: 28 `secLeak` asserts gone, VC 3.17 MB → 524 KB).

**Exception: never move a conjunct past a PATTERN MATCH on its own variable.**
Crossing a chunk only adds an equation. `asn.match_bool (term_var "inv")`
ELIMINATES `inv`, after which `secLeakvar "inv"` only says a literal is public.
`checked_mem_read` / `mem_read` therefore keep `secLeakvar "inv"` in front
(moving it makes `valid_checked_mem_read` unprovable). Their leftover
`secLeak <literal>` closes trivially but is not free: as an `assertk` it stops
`postprocess` hoisting a later var-eq above earlier assumes, so every LOAD
changes what `replay` can re-simplify. Diagnosing such a residual:
**cfgver-solve-vc**.


## .claude/skills/core-solver/SKILL.md (lines 46-60)


`consume` walks `∗` left to right, and `call_contract` hands logic variables
over as unconstrained angelic evars. A pure conjunct ahead of the chunk that
pins its variable is asserted about an evar nothing is known about. That is an
ORDERING problem, not a solver weakness. `solve_evars` then substitutes the
evar, so the residual PRINTS as something trivially true.

- **Never conclude "the solver is broken" from a printed residual.** Rebuild
  the world and call `combined_solver` on it in a preamble (~20 ms).
- CFGVer's pipeline is `cfg_postprocess = postprocess ∘ SPureSpec.replay ∘
  postprocess`, which re-offers asserts in substituted form. The `consume`
  reordering (pure obligations after spatial chunks) is NOT attempted.
- Authoring rule (pure conjuncts last; never across a pattern match on the same
  variable): **cfgver-contracts**.


## .claude/skills/cfgver-solve-vc/SKILL.md (lines 61-64)

**A leftover `secLeak (c +ᵇ p)` (constant-offset pc) means a contract has the
conjunct-ORDER bug**: a pure conjunct placed before the chunk that pins its
variable (**cfgver-contracts**). Fix the order; don't write a per-proof
workaround.
