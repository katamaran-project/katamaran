# Hooks and skill-maintenance protocol (full text)

Moved verbatim out of CLAUDE.md on 2026-11-04 (slimming, PLAN-context-economy) so it no longer loads into every request. CLAUDE.md keeps a short summary and points here. Read this before editing a hook, a skill description, or the skill map.

## Maintenance protocol (CLAUDE.md + skills)

Keep `CLAUDE.md` lean — it loads every session. It holds only always-relevant facts;
everything else lives in the skills.

**Abstraction-level rule:** document each concept ONLY at the level where its
audience touches it (e.g. `secLeakvar` is assertion-level: it belongs to
hand-written contracts, not to the gen_contract spec-list guide). In user-facing
skills, lower-level mechanisms may appear only as a NOT-clause or a one-line
"under the hood" pointer; the mechanism itself goes in the `-internals` skill.

**Where a new piece of knowledge goes:**
- Symptom→fix → the matching pitfalls skill (`rocq-`/`bv-`/`gmap-pitfalls`,
  `iris-proofmode`) or the layer's `cfgver-*` skill. Generic Rocq content: check
  whether the `rocq` plugin already covers it before writing anything.
- New definition/lemma/pattern in one layer → the matching `cfgver-*` sub-skill
  (present tense, verified against the code, not from memory).
- Rarely-needed detail reachable from a parent → a `references/*.md` file under the
  parent skill (zero listing cost).
- Cross-layer workflow or recipe changes → the `cfgver` hub.
- Session-specific state / history → auto-memory files, never skills.
- Removed content → append verbatim to the dated archive under `.claude/archive/`.

**Hygiene rules:** update the skill in the SAME commit as the code change it
documents (docs travel with code) — concretely, before committing, grep the
skills for every lemma/definition/file name your commit renames, removes, or
moves and fix or delete the stale reference rather than leaving it for a
future session to trip over (a memory or skill naming something that no
longer exists is worse than one that says nothing); skills are git-tracked —
review their diffs like code; **any time you are about to `Write` a new
`.claude/skills/**/SKILL.md`, or `Edit` a skill's `description:` or the
skill-map at the top of this file, route through the meta-skills FIRST —
`skill-creator` to author/split a genuinely new skill, `skill-routing-
maintenance` to re-validate cross-family routing after any description/map
change — rather than hand-authoring or hand-editing skills ad-hoc (this
mechanical file-operation cue exists because a 2026-07-20 session created,
split, and re-described skills directly, bypassing both meta-skills);**
**this rule is now HOOK-ENFORCED, not advisory** — `.claude/hooks/skill-edit-
guard.sh` (a blocking `PreToolUse` hook) *denies* a `Write` of a new `SKILL.md`
without a `skill-creator` consult, and denies an `Edit` whose diff touches a
`description:` without a `skill-routing-maintenance` consult; skill *body* edits
stay ungated. **`skill-edit-guard.sh` matches `Write|Edit` only, so a Bash
heredoc used to walk straight past it** — found 2026-09-11 by doing exactly
that while authoring `leakage-model-change`, with auto-mode's own reminder
steering file edits toward Bash. Closed by the companion
`.claude/hooks/skill-bash-write-guard.sh` (PreToolUse Bash), which applies the
same two requirements to a Bash WRITE whose target is a `SKILL.md` (`>`/`>>`,
`tee`, `cp`/`mv`, `sed -i`, `dd of=`, an interpreter opening it for writing) —
and, the hard part, stays silent on every READ of one. Kept a separate file
because `skill-edit-guard.sh` is load-bearing and a syntax error in it blocks
all skill authoring; shares the `CLAUDE_SKILL_GUARD_OFF=1` override, one rule
one switch. 20-case suite: `.claude/hooks/test-skill-bash-write-guard.sh`.
Known limit, stated rather than papered over: a write through a shell variable
(`f=.../SKILL.md; cat > "$f"`) is not detectable by inspection and is not
caught — this raises the cost of bypassing from accidental to deliberate, it is
not airtight. If you hit either denial, do the consult rather than looking for a
way around it — the override (`CLAUDE_SKILL_GUARD_OFF=1`) is only settable in
the environment Claude Code was launched with, i.e. by the user, not from a
session. A sibling hook `.claude/hooks/agent-guard.sh` denies routing-judge
subagents that are not `subagent_type: routing-judge`, and denies more than 6
subagent spawns per 120 s (both added after a 2026-07-28 eval run cost ~850k
tokens). Note `git checkout .claude/settings.json` silently removes every hook
if that file is ever uncommitted.

**Skills do not reliably load unless a hook makes them load (2026-08-17).** Two
data points — the 2026-07-28 zero-Skill-calls session, and a 2026-08-17 session
that edited `Symbolic/Solver.v` without `core-executor-internals` (now `core-solver`) *while the
skill was named in a routing table it had just read* — say advisory nudges are
decoration. `skill-nudge.sh` fired in the second case, was read, and changed
nothing. Three tiers of intervention now exist, and only the last two work:

- **advisory** — `skill-nudge.sh` (Read/Grep). Kept; assume it does nothing.
- **deny** — `.claude/hooks/skill-path-guard.sh` (PreToolUse Write|Edit), a
  TABLE of path → required-skill rules. Any `*.v` write requires
  `rocq-implementation`; on top of that each documented file demands its own
  skill (`Solver.v` → `core-solver`; `Monads.v`/`SymbolicExecutor.v`/
  `Refinement/Monads.v` → `core-monads`; `Worlds.v`/`UnifLogic.v` → `pred-modalities`; `Verifier.v` → `cfgver-executor`; `VerifierRel.v` →
  `cfgver-refinement`; `Adequacy.v`/`SpecIris.v` → `cfgver-soundness`;
  `GenContract.v` → `cfgver-gen-contract-internals`; `EndToEnd.v` →
  `cfgver-endtoend-internals`; `Example/*Result.v` + `Noninterference.v` + `Layout.v` →
  `cfgver-endtoend`; other `Example/*.v` → `cfgver-new-example`;
  `diagnostics/*.md` → `cfgver-scaling-diagnostics`). **That mapping is
  transcribed from `CFGVer/CLAUDE.md`'s file table and is meant to track it** —
  if one changes, change both. `ZZ*.v` probes are exempt from the CFGVer rules
  but not the blanket one; `plans/*.md` is deliberately ungated (no skill
  governs "what we intend to build"). All missing skills are reported in ONE
  denial, and each fires at most once per session. Override:
  `CLAUDE_V_GUARD_OFF=1`. **One rule is CONTENT-gated rather than
  path-gated, and is NOT from that table:** `Base.v`/`Machine.v` require
  `leakage-model-change` only when the edit payload actually carries a leak
  token (`LeakEvent`, `KLeak`, `stm_foreign leak`, `leak_event`,
  `LeakageTrace`, `fun_leak`) — those two files are overwhelmingly NOT about
  leakage, so a path-only rule would deny unrelated edits and train people to
  reach for the override. `old_string` is matched too, so REMOVING an emit is
  caught: that direction silently weakens every noninterference theorem and
  still compiles green. Test suite:
  `.claude/hooks/test-skill-path-guard-leakage.sh` (11 cases).
  **The CFGVer topic skills are content-gated the same way (2026-11-10):** any
  `RiscvPmp/**/*.v` edit (ZZ probes exempt) whose payload carries a loop/block
  token (`cfg_vc_loop`, `SelfCall`, `blockSound_of_loop_vc`, `blkValid`, …) →
  `cfgver-loop-vc`; a ghost token (`sexec_ghost`, `rexec_ghosts`, `clemSem`,
  `havoc_regs`, `strip_length`, …) → `cfgver-ghosts`; `arrv` →
  `cfgver-arrays`. A topic spans several files, so no path rule can express it.
  Test suite: `.claude/hooks/test-skill-path-guard-topics.sh` (18 cases, also
  covering the core-solver / core-monads split).
- **deny** — `.claude/hooks/git-workflow-guard.sh` (PreToolUse Bash), now TWO
  mechanisms. (1) A **hard deny**: `main` is never a push or merge TARGET —
  `git push` naming `main`, `git push --all/--mirror`, a bare `git push` or any
  `git merge` while HEAD is `main`. This repo integrates on **`KatamaranRel`**;
  `main` is upstream and only read. Merging `main` INTO a topic branch, and
  pushing a topic branch, stay allowed. Not satisfiable by loading a skill;
  separate override `CLAUDE_ALLOW_MAIN=1` so that silencing (2) does not unlock
  it. Deliberately biased towards a false DENY (a branch named `<x>/main` reads
  as main) — the opposite bias from every other guard here, because a wrong
  allow is an irreversible write to a shared upstream. 23-case test suite.
  (2) The pre-existing skill gate: `git merge` / `git push` / `checkout -b` /
  `switch -c` require `branch-workflow`. Commit, status, log, diff and
  path-checkout are NOT gated (milestone commits are `rocq-checkpoint`'s
  business). Override: `CLAUDE_GIT_GUARD_OFF=1`.

  Both are backed by `skill-load-marker.sh` (PreToolUse Skill), which records
  every skill invocation as `$TMPDIR/claude-skillload-<slug>-<session-id>`,
  plus `_<agent-id>` inside a subagent: markers are PER AGENT (2026-11-03), since
  a subagent's hook input carries its parent's session id, and a coordinator's
  load must not satisfy a worker's guard (17-case suite
  `.claude/hooks/test-skill-agent-key.sh`) —
  deliberately separate from `meta-skill-marker.sh`, which is load-bearing for
  `skill-edit-guard.sh` and would block all skill authoring if broken.
- **inject** — `.claude/hooks/rocq-error-injector.sh` (PostToolUse): names the
  right pitfalls skill when a known error string appears in tool output
  (`Cannot find witness` → bv- vs gmap-pitfalls, disambiguated by whether the
  file imports gmap; `Wrong bullet`/`found no subterm` → rocq-pitfalls; Iris
  tactic failures → iris-proofmode; `Terminated`/`Error 143` → rocq-compile-oom;
  `VerificationConditionWithErasure` → cfgver-solve-vc). **The strongest
  mechanism available**, because it needs no cooperation — the content arrives
  whether or not anyone thinks to ask. Prefer it for symptom-keyed skills, where
  the symptom is a deterministic string rather than a prose match.
  **Channel caveat (verified 2026-11-11):** plain stdout from a PostToolUse hook
  is logged as `hook_success` and shown only in the transcript view; it does NOT
  reach the model. Only `{"hookSpecificOutput":{"hookEventName":"PostToolUse",
  "additionalContext":…}}` does (as `skill-nudge.sh` does for PreToolUse).
  `rocq-error-injector.sh` printed plain stdout until 2026-11-11, so none of its
  pointers had reached the model before then; it now emits the JSON form.
  **Scope (2026-11-18, review 2):** reads `tool_response` as string, content-
  block array or object (rocq-mcp returns a STRING; the object-only read had
  made it blind to every rocq-mcp error). Bash output is scanned only for
  compile-like commands (coqc/coqtop/make/dune/gate.sh/`.log`, never
  `*.test.sh`): sed/cat/grep of docs had produced only false positives. The
  `moved to background` trigger is gone (routine harness message). Test suite:
  `rocq-error-injector.test.sh` (19 cases).
- **inject, workflow** — `.claude/hooks/fresh-session-nudge.sh` (PostToolUse
  Bash, 2026-11-11): when `git commit` (as a command word) leaves a HEAD whose
  subject starts `WIP (LLM): PLAN-` and that is under 120 s old, it injects the
  name-only **fresh-session** skill: write the handoff (PLAN, memory, uncommitted
  files, ZZ probes, background jobs), then coordinator mode (2026-11-18): the
  next phase goes to a fresh `phase-worker` subagent (`.claude/agents/`, slim
  reinstatement of the agent removed in fb429214), milestones relayed per
  commit; it stops and asks Emiel when the next step waits on him. It asks git
  rather than reading the output, because every commit here is `-q`. It is
  silent in subagents. Once per phase (2026-11-18): quiet on a HANDOFF commit,
  and each hash nudges once per session (state in
  `$XDG_RUNTIME_DIR/claude-fresh-nudge/<session_id>`). Override:
  `CLAUDE_FRESH_NUDGE_OFF=1`. Test suite: `fresh-session-nudge.test.sh` (23 cases).

**Consequence for authoring: a new skill needs a GATE decided at the same time
as its content.** When `skill-creator` drafts one, finish the job by answering
"what action, if taken without this skill, should be denied — or what tool-output
string should inject it?" A skill with neither should be assumed not to fire; the
wording of its blurb is the weakest of the three levers and, for a `name-only`
tier-2 skill, is not shown at all. `skill-creator` lives in the plugin cache
(`~/.claude/plugins/cache/…`), so this note lives here rather than in it —
editing a plugin would be overwritten on update and would leak into unrelated
projects. The corresponding "is this even a routing problem?" triage is in
**skill-routing-maintenance**, and the gate-vs-words classification in
**skill-usage-audit**.

Two traps when testing a Write/Edit hook: **`Edit` validates `old_string` BEFORE
`PreToolUse` runs**, so a deliberately-bogus-string "harmless test" never
reaches the hook and reads as "my hook is broken" (it is not) — use a real edit;
and a guard whose pattern matches text that merely *mentions* its trigger will
misfire — **four** instances in one day: a case-insensitive `Error:` grep
matching the printed lemma name `instpred_dlist_error:`; a `pgrep -f` wait loop
matching its own command line and so reporting a running build as finished; and
the rocq plugin's `guardrails.sh` twice blocking read-only commands because a
quoted string contained "restore" and later "git push". Match against the
specific field (`.tool_input.command`, not the whole payload) and anchor on the
token as a *command word* — `git-workflow-guard.sh` does this, and correctly
allows `echo 'remember to git push later'`.
after changing any skill *description* or
noticing a misfire/silent non-fire, use the **`skill-routing-maintenance`**
skill (read-only Haiku-judge
validation against `.claude/skill-evals/cfgver-routing/eval_set.json` — do
**not** reach for the `skill-creator` plugin's `run_loop.py`/`run_eval.py` for
this, which write real temporary command files into the live
`.claude/commands/` directory and left exactly that kind of debris loaded
into every turn's context after a crashed background run on 2026-07-18,
burning a full session's token budget; reach for `skill-creator` only when
drafting a genuinely *new* skill from scratch); at the end of a working
session, ask Claude to fold what was learned back into the skills.

Previous Claude sessions: commits tagged `WIP (LLM):` are primarily LLM-generated.
