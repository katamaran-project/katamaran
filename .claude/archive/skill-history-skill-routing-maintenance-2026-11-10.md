# Archived: skill-routing-maintenance SKILL.md before the 2026-11-10 history trim

Verbatim copy of `.claude/skills/skill-routing-maintenance/SKILL.md` as of 2026-11-10 (incident narratives of 2026-07-28 and 2026-08-17, the cost derivation). The live skill keeps the rules and one-line DONTs.

````markdown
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

This project has no separate "skill maintainer" tool to reach for — this
*is* it: a lightweight, homegrown, read-only method for answering "does this
skill fire when it should, and only when it should?" across the whole
`.claude/skills/` family (currently 26+ skills: the `cfgver-*` layers, the
generic pitfalls skills, the `rocq-*` wrapper skills). It lives in
`.claude/skill-evals/cfgver-routing/` despite the directory name — the eval
set covers routing for every project skill, not just CFGVer ones.

Distinct from **skill-creator** (the bundled plugin): that tool is for
*drafting a new skill from zero* — interview, first draft, first test
prompts. Once a skill exists and the question is "why didn't it fire" or "did
my edit break something else", this skill is the tool, not skill-creator's
`run_loop.py` (see the NOT-clause above and the incident it references —
that plugin makes a skill "visible" for isolated testing by writing live
files into `.claude/commands/`, which is unsafe to run unattended against a
real project directory).

## The three files

- **`eval_set.json`** — the ground truth: `{purpose, notes, evals: [{id,
  query, expected, kind}]}`. `expected` is the ONE correct winning skill name
  (or `"none"`) for that query. `kind` records why the query exists
  (`should-trigger`, `adversarial` — a deliberate near-miss against a
  competing skill, or a regression guard). `notes` is a running changelog:
  bump it with a short dated note every time you add entries, explaining what
  gap prompted them.
- **`results-<date>[-b/-c...].json`** — dated snapshots of judge-run
  outcomes. Never overwrite a prior dated file; append a new one (with a
  letter suffix for a same-day second run). This is the history of "routing
  was verified to look like X as of date Y" — useful for noticing when a
  skill's behavior drifted across unrelated edits.
- **`mine_skill_fires.py`** — mines this project's session transcripts for
  `(user message → skill fired)` pairs, for post-hoc review. Makes no API
  calls (mining is free), but shows an output-token estimate and asks
  confirmation before printing, since its output does cost tokens once read.
  It can only surface *over*-triggers (wrong skill fired) — a skill that
  should have fired but silently didn't is invisible to it; that half still
  needs a human noticing live, same as always.

## Workflow

**1. Capturing a misfire (live, or found via mining).** Write down the exact
query, the skill that actually fired (if any), and what should have fired
instead — then append a new entry to `eval_set.json`'s `evals` array with the
next `id`, the right `expected`, a `kind` explaining the scenario, and bump
`notes`. Do this *before* touching any skill's description — the eval entry
is what will prove whether your fix actually worked, and it's also what
future edits get regression-checked against.

**2. Validating.** Extract the current name+description listing for every
skill under `.claude/skills/` (one read pass over each `SKILL.md`'s
frontmatter — cheap, no tool needed beyond `Read`/`grep`). For each query
under test, spawn one judge via the `Agent` tool with
`subagent_type: "routing-judge"` (`.claude/agents/routing-judge.md`) whose
ENTIRE input is that listing plus the query. This mirrors real triggering,
which is decided on name+description alone, never the body. Keep judges
independent (one per query, no shared context) so a wrong verdict on one query
can't bias another.

**Apply `skillOverrides` when building the listing.** A skill set to
`name-only` in `.claude/settings.json` must appear as a bare name with no
description, because that is what the real routing decision sees. Handing
judges a full-description listing validates a world that no longer exists.
As of 2026-07-28 ten skills are `name-only` (tier-2 children of
`rocq-implementation`); a listing built without the overrides is ~32k chars
instead of ~24k and silently tests the pre-tiering arrangement.

### Inline the listing — never pass a file path

Put the listing text in the judge's prompt. Do NOT hand the judge a path and
let it `Read` the file: a judge that *can* skip the read sometimes *will*, and
then answers from guesswork. Measured 2026-07-28: 8 of 17 judges came back with
`tool_uses: 0`, and 5 of those produced real, exactly-spelled skill names —
because kebab-case names in this family are highly guessable (`iApply` →
`iris-proofmode`, `semWP2` → `cfgver-wp2`). Those verdicts were
indistinguishable from genuine ones in the results file and cost ~330k tokens
in control judges and re-runs to unmask. Hence the `routing-judge` agent's
mandatory `TOTAL=<entry count>` checksum line: **discard any verdict whose
`TOTAL` is missing or wrong.** Record discarded verdicts explicitly rather than
silently dropping them, so a later reader can't mistake a partial run for a
clean one.

### Cost: judges are expensive, so scope before you spend

A judge emits one word but costs far more than that. Measured 2026-07-28 with a
`general-purpose` subagent: **~30k tokens each** (~21k of that is the agent's
own system prompt and tool schemas — several tools ship multi-thousand-token
prose manuals — plus ~8k for a file-based listing read). The `routing-judge`
agent above exists to cut that floor: minimal tool set, no listing read.

Do the arithmetic *before* launching, and put it in front of the user rather
than proceeding on your own authority:

| queries | at ~30k each |
|---|---|
| 6 (one edit + near-neighbors) | ~180k |
| 27 | ~800k |
| the full 97-entry set | **~3M — do not** |

Scope the run to what changed: a single description edit only needs the handful
of queries that plausibly compete for that skill's territory (the new/edited
entries plus 1-2 known near-neighbors as a regression check). This scoping rule
matters MOST when a change is broad and a sweep looks tempting — a 2026-07-28
session inverted it, reasoning "every description changed, so a fuller sweep is
justified", and spent ~850k on 28 judges. The correct response to a broad change
is a *representative sample* plus the peer-regression queries, not a sweep: the
migrated entries usually all test the same one decision, so a couple per
affected skill is as informative as all of them.

If a sweep genuinely seems necessary, batch several queries into one judge
(accepting some cross-query bias) rather than paying the per-judge floor
dozens of times — and say so in the results file's `method`, since it departs
from the one-judge-per-query independence rule above.

**3. Recording.** Write a new `results-<date>[-suffix].json` with each
query's verdict vs. `expected` and a pass/fail, plus a one-line `method` and
`note` explaining what prompted this run. Never overwrite an existing dated
file.

### FIRST: is this even a routing problem? (added 2026-08-17)

**What a judge measures is not what you usually want to know.** A judge is shown
the name+blurb listing and asked which skill *should* fire. That measures the
quality of the listing. It does **not** measure whether a live session actually
loads the skill — and those come apart badly:

- On 2026-08-17 a session missed `core-executor-internals` (now `core-solver`) while editing
  `Symbolic/Solver.v`. `rocq-implementation` had been loaded, its tier-2 table
  named the child, the table had just been read — and the child still never
  fired. **No eval entry and no wording change would have caught or prevented
  this**, because identification worked perfectly. The failure was
  follow-through.
- Worse, `core-executor-internals` is `name-only` in `settings.json`'s
  `skillOverrides` — its blurb is not shown at all. **You cannot fix a
  name-only skill's triggering by editing its blurb, and an eval query about it
  measures nothing about it** (it measures whether the parent wins). The only
  real levers for a name-only skill are the parent's routing table (a body edit)
  and a gate.

So before spending judges, classify:

| symptom | is it routing? | fix |
|---|---|---|
| Wrong skill won, or nothing matched, and the listing plausibly explains why | **yes** — but see "prefer a gate" below before assuming words are the deliverable | eval entry always; then a **gate** if the task has a gateable proxy, and a targeted blurb clause (step 4) only if it does not |
| Right skill was identified — a loaded parent named it, or the match was obvious — and it still wasn't loaded | **no, follow-through** | a HOOK. See `.claude/hooks/README.md`'s three tiers: advisory (`skill-nudge.sh`, assume it does nothing), **deny** (`skill-path-guard.sh` — path/command → required skill, session-scoped markers), **inject** (`rocq-error-injector.sh` — error string → skill name, needs no cooperation at all and is the strongest available) |
| The skill is `name-only` | **no** | parent's routing table, or a gate. Judges cannot see its blurb |

Two data points now say advisory routing alone under-delivers: the 2026-07-28
zero-Skill-calls session (which produced the two-tier arrangement) and
2026-08-17 (which produced the gates). Treat "tune the wording" as the fix of
last resort for a *follow-through* failure, not the first move.

### PREFER A GATE, even for a genuine routing gap

The table above sends only follow-through failures to a hook. That is too weak.
**Wherever an action reliably proxies the task, a gate beats a wording change
even when the diagnosis is honestly "the listing lost".** Three reasons, and the
third is this skill's own arithmetic:

1. **A gate is deterministic; a blurb is a probabilistic match against competing
   prose.** A wording change that wins today's query has no guarantee of winning
   tomorrow's paraphrase, or of surviving the next skill added nearby.
2. **Wording surgery has already visibly failed to hold.** The 2026-07-28 fix
   *was* a listing-level fix — the whole two-tier re-description of ten skills —
   and 2026-08-17 missed a skill anyway. One more careful clause is the same move
   that did not hold the first time.
3. **The cost asymmetry is enormous, and it runs the other way from intuition.**
   Per "Cost" above, a scoped 6-query validation is **~180k tokens** and a sweep
   is millions. A gate is ~80 lines of shell, tested offline in seconds, then
   free and exact forever. If both fixes are available, the cheap deterministic
   one should not be the fallback.

So the ordering is: **gate first if the task has a gateable proxy; words only if
it does not.** Add the eval entry either way — it is the cheap regression record
— but do not assume a wording change is the deliverable.

**When words really are the only lever** (and this is a real category, not a
concession): skills triggered by *intent* rather than by an action. The `cfgver`
hub, "what should I verify next", "explain how X works", anything answered before
a file is touched or a command is run. Nothing precedes those to hook onto, so
the listing is genuinely all there is — spend the judges there.

**4. If there's a real gap** — and step 0 says it IS a routing gap, and the
"prefer a gate" test above says words are the right lever here. Tighten ONLY
the specific skill's blurb field — add a clause covering the missed case, or a
NOT-clause excluding the false positive — rather than a broad rewrite. Small, targeted edits are easier to
regression-check and less likely to introduce a new competing false-positive
elsewhere. Re-run the directly affected query plus any near-neighbor queries
from step 2 to confirm no regression, then fold the result into a new dated
results file per step 3.

**5. Committing.** `eval_set.json`, the new `results-*.json`, and the edited
`SKILL.md` description(s) are ordinary git-tracked files — commit them
together so the eval entry and the fix it validates travel as one unit,
matching this project's usual "docs travel with the code change" convention.
````
