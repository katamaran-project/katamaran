---
name: skill-routing-maintenance
description: >
  Validates and tunes skill TRIGGERING — which skill (if any) fires for a
  given query — across this project's whole `.claude/skills/` family.
  Read-only, no live side effects: independent Haiku-model judges, one per
  query, shown ONLY the current name+description listing (never a skill's
  full body, never a live command file). Use when asked to "check routing",
  "check skill triggers", "did the right skill fire", tune or fix a skill's
  `description:` so it triggers correctly, log a misfire into the eval set,
  or re-validate routing after ANY skill description edit — a wording change
  to one skill can silently steal queries from, or stop competing with,
  another. Trigger PROACTIVELY right after changing any skill's
  `description:` field OR after adding / renaming / removing a skill
  (Writing a new `.claude/skills/**/SKILL.md`, deleting a skill dir, or
  editing the CLAUDE.md skill-map — each reshapes routing for the whole
  family, so a from-scratch draft still done via `skill-creator` gets its
  CROSS-FAMILY re-validation here afterward): having just Written or Edited
  any skill file or the skill map IS the cue to run this even if no one
  asked. Also trigger whenever a skill misfires (wrong skill fired) or
  silently fails to fire (the right skill never fired) is noticed in a live
  session — even without being asked to "check" anything. This is ALSO the
  right tool — not `skill-creator` — for "run an eval loop", "benchmark
  trigger accuracy", or "iterate on the description" whenever the skill in
  question ALREADY EXISTS: `skill-creator`'s own bundled description uses
  that exact same vocabulary, but only for a skill being drafted for the
  first time. The deciding question is always "does this skill already
  exist", never which words the request happens to use. NOT for drafting a
  brand-new skill from scratch or writing its first SKILL.md body (that's the
  `skill-creator` plugin, including ITS OWN first-draft test-prompt/
  triggering check — a new skill's initial eval loop stays inside
  `skill-creator`, not here). NOT for editing a skill's BODY content/
  instructions (ordinary editing, not a routing question). Do NOT reach for
  `skill-creator`'s `run_loop.py`/`run_eval.py` for this project's routing
  work — they write real temporary command files into the live
  `.claude/commands/` to make a candidate description "visible" for testing,
  and a background run that crashes before its own cleanup leaves that debris
  loaded into every future turn's context (happened 2026-07-18, burned a full
  session's token budget). NOT for a full retrospective sweep of a whole
  conversation looking for silent misses/misfires/content gaps across
  multiple skills at once (that's `skill-usage-audit`, which calls into this
  skill for the actual routing-fix step once a candidate is identified) — use
  this skill directly only when the misfire/query is ALREADY identified and
  isolated.
---

# Skill routing maintenance

A homegrown, read-only way to answer "does this skill fire when it should, and
only then?" for every project skill. It lives in
`.claude/skill-evals/cfgver-routing/` (the name is historical; it covers the
whole family). It is not **skill-creator**, which drafts a skill from zero:
never run skill-creator's `run_loop.py`/`run_eval.py` here, because they write
live files into `.claude/commands/`. Incidents behind every rule:
`.claude/archive/skill-history-skill-routing-maintenance-2026-11-10.md`.

## FIRST: is it a routing problem at all?

A judge sees the name+description listing and says which skill SHOULD fire. That
measures the listing, not whether a live session loads the skill.

| symptom | routing? | fix |
|---|---|---|
| Wrong skill won, or nothing matched, and the listing explains why | yes | eval entry; then a **gate** if an action proxies the task, a targeted blurb clause only if none does |
| The right skill was identified (a loaded parent named it) and still not loaded | no: follow-through | a hook (`.claude/hooks/README.md`: advisory nudge < **deny** `skill-path-guard.sh` < **inject** `rocq-error-injector.sh`) |
| The skill is `name-only` | no | the parent's routing table or a gate. Judges never see its blurb |

**Prefer a gate even for a genuine routing gap.** A gate is deterministic, costs
~80 lines of shell tested offline, and is free forever. A blurb is a
probabilistic match that the next paraphrase or neighbouring skill can break,
and validating it costs judges. Words are the right lever only for skills
triggered by INTENT before any file or command (the `cfgver` hub, "what should I
verify next", "explain X").

## The three files

- **`eval_set.json`**: `{purpose, notes, evals: [{id, query, expected, kind}]}`.
  `expected` is the ONE correct skill (or `"none"`); `kind` says why the query
  exists (`should-trigger`, `adversarial`, regression guard). Add a dated line to
  `notes` with every batch of entries.
- **`results-<date>[-b/-c…].json`**: dated judge outcomes. Never overwrite one;
  a same-day rerun gets a letter suffix.
- **`mine_skill_fires.py`**: mines session transcripts for (message → skill
  fired) pairs. No API calls; it asks before printing. It can only find
  OVER-triggers.

## Workflow

1. **Capture.** Append the eval entry (next `id`, right `expected`, a `kind`)
   BEFORE touching any description. It is the regression record either way.
2. **Validate.**
   - Build the listing from every `SKILL.md` frontmatter **with
     `skillOverrides` applied**: a `name-only` skill (`.claude/settings.json`)
     appears as a bare name.
   - One `routing-judge` agent per query (`.claude/agents/routing-judge.md`), its
     entire input the INLINED listing plus the query. Never a file path.
   - Discard any verdict whose `TOTAL=<entry count>` checksum line is missing or
     wrong, and record the discard.
   - **State the cost to Emiel first.** About 30k tokens per judge as measured
     (the `routing-judge` agent lowers the floor): 6 queries ≈ 180k,
     27 ≈ 800k, the full set ≈ 3M (never).
   - Scope to what changed: the edited entries plus 1–2 near-neighbour queries.
     A broad change gets a representative sample (a couple per affected skill),
     not a sweep. If a sweep is unavoidable, batch queries per judge and say so
     in the results file's `method`.
3. **Record** a new `results-*.json`: per-query verdict vs `expected`, pass/fail,
   a one-line `method` and `note`.
4. **Fix** (only when step 0 says routing AND no gate is possible): tighten ONLY
   the one skill's blurb with a clause or NOT-clause, then rerun the affected
   query and its neighbours.
5. **Commit** `eval_set.json`, the results file and the edited description(s)
   together.

## DON'Ts

- Don't pass judges the listing as a file path: 8 of 17 skipped the read and
  guessed real, plausible names; unmasking cost ~330k tokens (2026-07-28).
- Don't sweep because "every description changed": 28 judges, ~850k tokens
  (2026-07-28). Sample.
- Don't tune or eval a `name-only` skill's blurb: nothing sees it. A missed
  tier-2 child (2026-08-17, `core-executor-internals`, now `core-solver`) was
  fixed by a gate, not by words.
- Don't treat "tune the wording" as the fix for a follow-through failure.
