# Consume ∗-order rules, removed 2026-11-15 (PLAN-consume-scheduler Phase 4)

Superseded by the consume scheduler (`theories/Symbolic/Monads.v`, `consume'`, `pins_first`, `rescan`, `flush`; commits d7a253b5, b0e55f99, full rebuild 3f20e8bd). Verbatim text as it stood before removal (rescoped once in PLAN-order-free-consume Phase 3, 6e072099).

## cfgver-contracts/SKILL.md, section "`∗` order in a consumed HAND-WRITTEN assertion"

```markdown
### `∗` order in a consumed HAND-WRITTEN assertion: pure conjuncts LAST

What is order-free already: **chunks** (since PLAN-order-free-consume T1, an
`asn.chunk` consume is the angelic heap search, so chunk order never decides
success) and **every generated segment contract** (`gen_seg_contract_at`
reorders pre and post with `asn_canon`, class table in
**cfgver-gen-contract-internals**; the written order of a `SegSpec`'s
`pre`/`post` is irrelevant). What is NOT: a hand-written contract consumed
as written — `SepContract`s (`Spec.v`), lemma contracts, `gen_contract*`
outputs. For those the rule below still holds, until a consume scheduler
lands (PLAN-order-free-consume §9 end).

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
```

## core-solver/SKILL.md, section "A residual was discharged against what was known WHEN IT RAN"

```markdown
## A residual was discharged against what was known WHEN IT RAN

`consume` walks `∗` left to right, and `call_contract` hands logic variables
over as unconstrained angelic evars. A pure conjunct ahead of the chunk that
pins its variable is asserted about an evar nothing is known about. That is an
ORDERING problem, not a solver weakness. `solve_evars` then substitutes the
evar, so the residual PRINTS as something trivially true.

- **Never conclude "the solver is broken" from a printed residual.** Rebuild
  the world and call `combined_solver` on it in a preamble (~20 ms).
- CFGVer's pipeline is `cfg_postprocess = postprocess ∘ SPureSpec.replay ∘
  postprocess`, which re-offers asserts in substituted form. `consume` itself
  does NOT reorder (a scheduler is the open follow-up of
  PLAN-order-free-consume). Chunks are order-free anyway (an `asn.chunk`
  consume is the angelic search), and generated segment contracts are put in a
  fixed order by `asn_canon` (**cfgver-gen-contract-internals**).
- Authoring rule for HAND-WRITTEN contracts (pure conjuncts last; never across
  a pattern match on the same variable): **cfgver-contracts**.
```

## core-solver/SKILL.md, S2 bullet "Ordering is enforced in two places"

```markdown
  - Ordering is enforced in two places:
    - For assumed (produced) assertions, `SHeapSpec.produce` hoists every
      `secLeak` formula to the front of its sep-spine, out of `∃`
      (`asn_hoist`). It does not hoist across `or`/`pattern_match`
      branches; inside a branch it hoists that branch's own spine.
    - `asn_canon` puts secLeak before equations in generated segment
      contracts. A hand-written CONSUMED assertion must still state the
      `secLeakvar`s to keep before the equation (`mmq_inv`: `secLeak c, k`
      then `L4 = k + c`, L4 not public).
```

## cfgver-solve-vc/SKILL.md, the conjunct-order paragraph

```markdown
**A leftover `secLeak (c +ᵇ p)` (constant-offset pc) means a HAND-WRITTEN
contract has the conjunct-ORDER bug**: a pure conjunct placed before the chunk
that pins its variable (**cfgver-contracts**). Fix the order; don't write a
per-proof workaround. (A generated segment contract cannot have it: `asn_canon`
fixes its order.)
```

## core-monads/SKILL.md, the consume paragraph of "Choice combinators"

```markdown
`consume` walks `∗` left to right (`Monads.v:1067`); `call_contract`
(`:1085`) binds a contract's logic variables as angelic evars, pinning only the
`sep_contract_localstore` ones first. Consequences: **core-solver**, "A residual
was discharged against what was known WHEN IT RAN". `consume`/`produce`
`peval_chunk` chunks (`:833,860`) but only `subst` formulas (`:1302,1335`).
`replay` (`:765`) re-runs a finished `SymProp` through the solver; its
`pattern_match` cases are NOT implemented.
```

## cfgver-gen-contract-internals/SKILL.md, the paragraph after the asn_canon class table

```markdown
The rule behind it: in a consume, run a conjunct once the evars it needs are
pinned, run every pin as early as possible, and state publicness before
equations, because S2's `pick_pref` decides from the facts already known
(**core-solver**). An assertion containing a `pattern_match` is returned
UNCHANGED (`has_pm`). Soundness: `asn_canon_interp` (`⊣⊢`) and
`asn_canon_interp_ext` (under `extend_to_minimal_pre`). A proof that reads the
shape of a generated contract does
`cbn -[… asn_canon]. rewrite asn_canon_interp. cbn …` (worked cases:
`GenCompose.blkValid_of_spec`, `loop_one_trip`, `Example/CountdownRecResult.v`).
```
