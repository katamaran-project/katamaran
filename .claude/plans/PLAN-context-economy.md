# PLAN-context-economy — keep long autonomous runs from ballooning context

**SUPERSEDED 2026-11-04 (D19, Emiel).** All hand-rolled machinery below was
removed: idle-resume guard, telemetry hook, `/handoff` + announcer, the
`phase-worker`/`reader`/`rocq-prover` agents, `phase-chain`, `transcript-usage.py`
and `PHASE-WORK.md`. The root cause turned out to be built-in and unset:
`autoCompactWindow`, so 1M-context Opus compacted only at ~967k. Replaced by
built-ins in `~/.claude/settings.json`:
- `autoCompactWindow: 200000`;
- `CLAUDE_CODE_SUBAGENT_MODEL=sonnet`;
- a `~/.claude/agents/explore.md` override on Sonnet.

The project `compactionPrompt` gained a PLAN STATE item. Measure with `/usage`.
KEPT: the per-agent skill-load marker fix (D14), since it is not a token feature.
The measurements in "Why" below remain valid; the rest is history.

Status 2026-11-03: Phase 0 DONE (`5b5abc52`, idle-resume guard). Phase 1 DONE
(`dc6b57c3`, telemetry hook). D11 handoff automation DONE (`/handoff` skill +
`handoff-announce.sh`). Phase 2 DONE (three agents + per-agent skill markers;
live checks passed 2026-11-03, `52baf302`). Phase 2b BUILT OFFLINE (runner +
coordinator prompt + NEEDS-EMIEL field, 18+14 tests). Smoke tests 2026-11-04
DONE (`-p` waits for a background agent; agents need `permissionMode: auto`,
now set — see Phase 2b "Smoke tests"). First real phase PLAN-rsa 3a DONE with
the interactive session as coordinator (`04b96ae8`). 2026-11-04 (D18): the
hand-rolled `phase-runner.sh` is REPLACED by the saved Workflow
`.claude/workflows/phase-chain.js`. Usage explainer: `.claude/PHASE-WORK.md`.
**Next: one `phase-chain` run with `{maxPhases: 1}` on a real phase, measured;
then Phase 3.**

## Why (measured, October 2026 transcripts: 31 sessions, 6,536 requests)

- ~321M input-equivalent tokens (weights: cache read 0.1, write 1.25/2, output 5).
  **Cache reads = 72%**: the whole context is re-read on every request.
- Median request context **322k**, p90 646k, max 928k. 56% of cache-read volume
  comes from requests above 400k. Only 8 compactions in 31 sessions.
- Sessions are ONE task each (`/clear` between tasks works), but a task is a whole
  plan: 4–5 days, 500–800 requests. Growth happens in autonomous stretches
  (PLAN-spec-layer: 842k on 14 prompts), so reminders to the user do not reach it.
- Re-caching after >1 h idle: 37 events above 100k, **~10%** of cost; largest 901k.
- Subagents were CHEAP: 0.14–0.6M each vs ~10M per main session, 2% overall.
  Past blow-ups were tiny-task fan-outs (28 judges × 30k; run_loop), or one agent
  given a huge sweep (commit grouping, 336k context, 2.5M).
- Fixed start-up context ~63k. Project-controlled part (CLAUDE.md, MEMORY.md,
  skill listing) ~15–17k ≈ 3–4% of cost. Skill bodies are large
  (cfgver-executor 55k chars, cfgver-scaling-diagnostics 56k, core-executor-internals 39k).
- Tool output volume: file reading (sed/cat/Read) ~4.5M chars > rocq_check 1.9M chars.

## Decisions (Emiel, 2026-11-03)

- D1 Idle resume: block ONCE, explaining what continue / compact / clear cost and
  recommending one. **DONE** — `.claude/hooks/idle-resume-guard.sh` (+ 14 tests).
- D2 Growth: NOT reminders. A small-context **coordinator** (the session Emiel talks
  to) receives TERSE updates from a **worker** doing the iterating, and decides to
  stop it and restart fresh from a handoff, or let it compact.
- D3 One worker/session per PLAN PHASE, started from the plan's handoff section,
  which the worker keeps current at every milestone (so a restart is cheap anytime).
- D4 Delegate reading FROM THE FIRST TURN (not "above 200k" — the carrying cost is
  independent of current context size). Test: do I need the TEXT (about to edit it /
  code against exact definitions → read it myself, narrowly) or a CONCLUSION
  (→ reader agent returning conclusion + file:line + the few verbatim lines)?
- D5 Proof delegation is a GOOD fit (fixed statement = independent thread with a
  crisp oracle; goal dumps stay out of the coordinator). Contract: statement fixed,
  no `Admitted`/`Axiom`, attempt budget, returns a green-checked script OR a stuck
  report (goal at the stuck point, what was tried, what info is missing). Statement
  changes, new premises and design choices stay with the coordinator.
- D6 Codify as a NEW tier-1 skill (working name `session-economy`) + project agents,
  all via `skill-creator` (hook-enforced). Pointer from `phase-check`.
- D7 Skill slimming: separate, WITH Emiel, fresh session, `cfgver-executor` first:
  one line per section, Emiel marks keep / `references/` / archive.

- D8 Coordinator events: telemetry crossings 150k / 300k / 450k (the hook's
  default steps; 600k/750k may stay as backstops) + the worker's own one-line
  messages on STUCK and DONE. No per-milestone events.
- D9 The coordinator MAY stop a worker and restart it fresh from the handoff ANY
  time, without asking. Consequence for `phase-worker`: its handoff must be
  current at EVERY milestone (green build, commit), so a restart loses at most the
  work since the last milestone.
- D10 Workers run Opus, in the SAME working tree; one editing worker at a time;
  the coordinator does not edit.
- D11 Session changes are automated: `/handoff` (updates the plan's handoff,
  writes the one-line pointer `.claude/HANDOFF`, commits) → `/clear` → a
  SessionStart hook announces the pending handoff → user says "go".
  (Hooks cannot trigger `/clear` themselves.)

- D12 Claude restarts ITSELF during long solo work, by two mechanisms (Emiel,
  2026-11-03, "I want Claude to be able to do this himself"):
  (a) within a session: the coordinator restarts workers (Phase 2, D9);
  (b) across sessions: a phase-runner script chains headless `claude -p`
  sessions, one per phase, driven by `.claude/HANDOFF` (Phase 2b).
- D13 Runner stop rule: an OPEN QUESTION or DESIGN CHOICE in the handoff — and
  only that (red build, phase cap, token budget were offered and NOT chosen).
  Machine-readable form: `/handoff` writes a 4th pointer field
  `NEEDS-EMIEL: <question>`; the runner stops on it, the announcer shows it.
  No-progress guard (Emiel, 2026-11-03): ALLOW N RETRIES — the runner stops
  when the pointer line is unchanged after N consecutive runs. N not fixed by
  Emiel; default 2 unless he says otherwise.
- D14 Skill-load markers are PER AGENT (Emiel, 2026-11-03, on the Phase 2
  probe): a subagent's hook input carries the parent's `session_id`, so a skill
  the coordinator loaded would otherwise satisfy a worker that never loaded it.
  Each agent must load its own skills.
- D15 Run shape (Emiel, 2026-11-03): each headless run is a COORDINATOR session
  driving ONE `phase-worker`, restarted on telemetry. It is not a session that
  does the phase itself. Restart threshold: the worker's first `crossed 450k`
  line, and only if HEAD moved since that worker started. Otherwise the run ends
  as STUCK. The threshold is **Claude's pick**, not Emiel's.
- D16 `/handoff` STAYS user-invoked (Emiel, 2026-11-03). Emiel first chose to make it
  model-invocable. Once D15 meant the worker writes the handoff itself
  (handoff steps 2–5), that would no longer help the runner, and Emiel reversed it.
- D17 The `claude -p` benchmark runs on a REAL plan phase (Emiel, 2026-11-03), not
  a dummy. Which phase is still open (see Handoff).
- D18 Use built-in or community tooling where it exists (Emiel, 2026-11-04,
  after Claude's survey). (a) The unattended chain is the saved Workflow
  `.claude/workflows/phase-chain.js`, not `phase-runner.sh`, which was deleted
  along with its coordinator prompt and tests. The coordinator is deterministic
  JS with zero LLM context, and each `agent({agentType: 'phase-worker',
  schema})` gets a fresh context. The script cannot read files, so the worker
  returns `pointer_before`/`pointer_after`. The D13 stop rules are unchanged,
  plus an optional `maxPhases` for benchmarks; offline test
  `.claude/tools/phase-chain.test.js` passes 9/9. Lost: D15's mid-phase restart,
  because a script cannot watch a running agent; the interactive coordinator
  (way 2 in `PHASE-WORK.md`) keeps it. (b) Not adopted: the ralph loop plugin,
  which re-feeds the SAME session, so context grows. (c) `ccusage` was NOT
  checked: auto mode blocked `npx` as external code. It replaces
  `transcript-usage.py` only if it covers `subagents/*.jsonl` and splits cache
  reads from writes; Emiel to run `! npx -y ccusage@latest session --help`.
  (d) Kept: the telemetry hook (the interactive coordinator's Monitor uses it),
  `/handoff`, the announcer, `NEEDS-EMIEL`, the agents and the guards. The survey
  found nothing equivalent; handoff is only a feature request,
  anthropics/claude-code#11455.

  **D11 result.** `.claude/skills/handoff/SKILL.md` (user-invoked only,
  `disable-model-invocation: true`, like `reading-quiz`; made via skill-creator,
  no trigger evals since it is never model-invoked) and
  `.claude/hooks/handoff-announce.sh` (SessionStart, source startup|clear only;
  11 offline tests). Pointer `.claude/HANDOFF` is gitignored. The usage script
  now lives at `.claude/tools/transcript-usage.py`.

## Established facts (checked 2026-11-03)

- Tools in-session: `TaskStop` stops a background agent; a background subagent can
  `SendMessage` to `"main"` mid-run; `SendMessage` reaches other local sessions;
  `Monitor` streams filtered lines of a status file as notifications.
- Hooks DO fire inside subagents: subagent transcripts contain PreToolUse and
  PostToolUse `hook_success` records, and one `hook_additional_context`.
- Docs agent claims, NOT yet verified: agent frontmatter `maxTurns` and
  `autoCompactWindow`; hook input in a subagent carries `agent_id`/`agent_type`;
  a `PreCompact` and a `SubagentStop` hook exist. Its "TaskStop / cross-session
  messaging not documented" contradicts the in-session tool descriptions — trust
  the tools.
- Real transcript records put `"message"` (with nested `"type"`s and `"usage"`)
  BEFORE the record's own `"type":"assistant"`: never grep for an ordered pair.
- Subagent transcripts: `<project>/<session>/subagents/agent-<id>.jsonl` (+ `.meta.json`).

## Phases

1. **Telemetry hook** (PostToolUse, all tools). Append one line per threshold
   crossing / error / stall to `$TMPDIR/claude-telemetry-<session>.log`:
   `ts agent ctx tool`. First check what `transcript_path`/`agent_id` a hook sees
   INSIDE a subagent (one trivial background agent, 2–3 tool calls). Never blocks;
   offline tests like `idle-resume-guard.test.sh`.
   **Phase 1 result (2026-11-03).** `.claude/hooks/context-telemetry.sh`, wired as
   PostToolUse matcher `*`, 13 offline tests (`context-telemetry.test.sh`), 0.02 s
   on a 16 MB transcript, prints nothing (zero context cost for the agent).
   - PROBED (temporary line in the already-registered rocq-error-injector, then
     reverted): inside a subagent the hook input has `agent_id`, `agent_type`,
     `prompt_id`, `scratchpad_dir`, `effort`; **`transcript_path` is the PARENT's**.
     The hook therefore reads `<dir>/<session_id>/subagents/agent-<agent_id>.jsonl`
     (verified on real data: the probe agent reported its own 19k, not the
     parent's 236k). `scratchpad_dir` is the session's, same for every agent.
   - Log: `<scratchpad>/telemetry/events.log`, one line per first crossing of
     150k/300k/450k/600k/750k (`CLAUDE_TELEMETRY_STEPS`), e.g.
     `… | phase-worker:abc1234 "Phase 2 of PLAN-x" | ctx 310k (crossed 300k) | calls 2 | Bash`.
     The main session is labelled `main` (the coordinator sees its own growth too).
   - Coordinator recipe: `Monitor` with
     `touch <scratchpad>/telemetry/events.log; tail -n0 -F <scratchpad>/telemetry/events.log`,
     `timeout_ms` max, re-arm on expiry.
   - NOT done, deliberately: stall events (a 30-min compile is normal silence)
     and error events (failed tools fire a different hook event — check it
     exists before relying on it).
   - Trap hit and fixed: `IFS=$'\t' read` COLLAPSES empty fields (tab is IFS
     whitespace), so a main-session call (no agent_id) shifted every field; use
     `\x1f`. Bash `TMPDIR` is unset in this environment — use `scratchpad_dir`.
   - Hook config is captured at session start: both hooks apply from the next
     session on. The probe worked mid-session only because a registered SCRIPT
     is re-read on every run.
2. **Agents** (`.claude/agents/`): `phase-worker` (executes one plan phase, keeps the
   handoff current, messages main in a fixed one-line format on milestone / stuck /
   done, budget), `rocq-prover` (D5 contract; knows preamble mode and the rocq-mcp
   false-green traps by pointer to `rocq-implementation`), `reader` (D4 return
   format; minimal tools to keep the start-up floor near Explore's 19k, not
   general-purpose's 53k). Verify `maxTurns`/`autoCompactWindow` with a trivial agent.
   Check whether `skill-path-guard.sh` recognises a skill loaded INSIDE a subagent
   (its marker is keyed by session id).
   **Phase 2 result so far (2026-11-03).**
   - Agents written: `.claude/agents/phase-worker.md` (Opus, all tools; ends
     with ONE line `DONE|STUCK | <PLAN> Phase <N> | <commit> | <clause>` — ending
     the run IS the D8 message, a STUCK worker is resumed by SendMessage with
     context intact; updates the plan per `handoff/SKILL.md` steps 2–4 at every
     milestone, step 5 only at DONE; never merges/pushes or decides design),
     `rocq-prover.md` (Opus, Read/Grep/Glob/Edit/Bash/Skill + rocq-mcp; D5
     contract, default budget 25 `rocq_check`s, PROVED/STUCK report, loads
     `rocq-implementation` first), `reader.md` (Sonnet — Claude's pick, not
     Emiel's; Read/Grep/Glob/Bash; `ANSWER / EVIDENCE path:line / NOT CHECKED`).
   - PROBED: **agent files are read at session start only** — a file written
     mid-session is "Agent type not found". Frontmatter therefore untested.
   - PROBED: **a subagent CAN start subagents** (general-purpose → nested
     general-purpose completed), so `phase-worker` starts `reader`/`rocq-prover`
     itself; the coordinator does not relay.
   - PROBED: a Skill loaded inside a subagent wrote its marker under the
     PARENT's session id → D14. Fix: the same 3-line snippet in
     `skill-load-marker.sh`, `skill-path-guard.sh`, `phase-check-guard.sh`,
     `git-workflow-guard.sh` appends `_<agent_id>` to the key when present; main
     session unchanged. `test-skill-agent-key.sh` 17/17 (real marker hook vs the
     three guards, both directions, id sanitising); existing suites 32+23+11
     still green. Live from the moment of the edit (scripts re-read per run).
   - **Live checks DONE (2026-11-03, new process).** (1) The Agent tool lists
     `phase-worker`, `rocq-prover`, `reader`, `zz-probe`. (2) `maxTurns: 2`
     WORKS: asked for 4 Bash calls, the probe stopped after 2 with "stopped at
     its 2-turn limit"; a stopped agent can be continued by SendMessage.
     `autoCompactWindow: 50000` raised no error but is UNVERIFIED (the probe
     never passed 28k); no real agent uses it, so nothing to drop. (3) `reader`
     (Sonnet) on "where is `skill-load-marker.sh` registered": correct
     ANSWER/EVIDENCE/NOT CHECKED report (settings.json PreToolUse, matcher
     `Skill`, nowhere else); start-up context **22.9k** (Explore 19k,
     general-purpose 53k), 4 requests, 25k tokens total. (4) Live per-agent
     marker: a subagent's `Skill` call wrote
     `/tmp/claude-skillload-gmap-pitfalls-<sid>_<agent_id>` and NO bare-`<sid>`
     marker — D14 holds live. (5) `zz-probe.md` deleted. Side finding:
     `transcript-usage.py` with no arguments finds 0 sessions and dies on a
     ZeroDivisionError (`line 110`) — guard it in Phase 2b, where it is the
     benchmark tool. Telemetry log: no line, as expected (nothing crossed 150k).
2b. **Phase runner** (D12b, D13). A script (e.g. `.claude/tools/phase-runner.sh`):
   read `.claude/HANDOFF` → stop if it carries `NEEDS-EMIEL:` (or is absent) →
   run ONE headless session with the start line, transcript/stream logged to a
   file → on exit, re-read the pointer and loop. Extend `/handoff` and
   `handoff-announce.sh` with the 4th field. To verify, not assume: how auto
   permission mode behaves under `claude -p`; that rocq-mcp and the project
   hooks load headless; how the user is told a run stopped (desktop
   notification?). **Benchmark ONE phase before chaining** (July 2026: an
   unmeasured `claude -p` fan-out drained the quota) — measure it with
   `transcript-usage.py`. Ask Emiel about the no-progress guard (D13) first.
   **Phase 2b result so far (2026-11-03): built and tested OFFLINE, no real
   `claude -p` run yet.**
   - `.claude/tools/phase-runner.sh [--once] [--dry-run]`. It stops on: an absent,
     empty, malformed or stale pointer; a start line that is not `Execute …`; a
     `NEEDS-EMIEL:` 4th field; and the no-progress guard (pointer unchanged after
     `RUNNER_RETRIES`=2 consecutive runs; a crashing `claude` counts as no
     progress). No phase cap and no budget (D13). An `flock` allows one runner
     per tree. Each run: `claude -p "<start>" --permission-mode auto
     --output-format stream-json --verbose --append-system-prompt "<coordinator>"`
     → `.claude/runner-logs/<ts>.jsonl` (gitignored), `runs.tsv` (ts, session id,
     rc, pointer before/after), `stops.log`, plus `notify-send` on each stop
     (`RUNNER_NOTIFY=0` disables). `--append-system-prompt-file` is not in
     `claude --help` 2.1.317, so the runner passes the file's content.
   - `.claude/tools/phase-runner-coordinator.md`: the coordinator's system prompt
     (D15). It neither reads nor edits; it arms a telemetry Monitor, spawns
     `phase-worker`, waits, restarts per D15, and ends with
     `RUN-END | DONE|STUCK|ABORTED | …`.
   - 4th pointer field `| NEEDS-EMIEL: <question>`: in `handoff/SKILL.md` step 5
     (body only, D16) and in `phase-worker.md` (it writes the field before a
     question-STUCK, so the coordinator never touches the tree, D10).
     `handoff-announce.sh` shows "Pending handoff BLOCKED on your answer: <q>"
     and tells the model to record the answer as a decision and clear the field.
   - Tests: `phase-runner.test.sh` 18/18 (stub `claude` replaying per-run
     actions), `handoff-announce.test.sh` 14/14 (3 new).
   - `transcript-usage.py` now takes optional SESSION_IDs, to measure one run,
     and refuses a bad directory. The "ZeroDivisionError" from Phase 2 was
     Claude passing `--help` as the directory.
   - Trap: `skill-bash-write-guard.sh` DENIED a Python heredoc that wrote
     `phase-worker.md` only because its text MENTIONED
     `.claude/skills/handoff/SKILL.md`. That is a false positive (the
     "interpreter opening it for writing" rule matches any SKILL.md path in the
     command). Workaround: the Edit tool. Not fixed.
   - **Smoke tests (2026-11-04, six Haiku-coordinator runs, ~$0.5 total;
     answers the bullet below).** (a) `-p` WAITS for a background agent: the
     coordinator's turn ends, the process stays, the completion notification
     starts a new turn. Side effect: TWO `result` records (the first holds the
     premature "waiting" text) and two `init` lines with the same session id —
     harmless, the runner judges progress by the pointer and takes the first
     session id. (b) SessionStart hooks run, rocq-mcp connects, the custom
     agents are listed. (c) `--permission-mode auto` does NOT reach the session:
     `init.permissionMode` is `"default"`, and with nobody to answer, every write
     needing approval is auto-denied (`permission_denials` in the result record;
     Claude Code's own text "needs approval", NOT one of our hooks). Unsettled
     whether that is `-p` or Haiku. (d) FIX: `permissionMode: auto` in the agent
     frontmatter (phase-worker, rocq-prover, reader): an Opus subagent defined
     that way wrote a repo-root file by Bash and by Write with zero denials while
     its coordinator stayed `default`. Fine because the coordinator never edits
     (D15). Test traps: a path outside the project dir and anything under
     `.claude/` are denied for OTHER reasons — probe with a plain repo-root file.
     TODO: the runner should log a non-empty `permission_denials` to
     `stops.log`; today a denied worker looks like plain no-progress.
   - **First real phase (2026-11-04): PLAN-rsa Phase 3a, DONE.** Emiel chose
     to run it with the INTERACTIVE session as coordinator (spawning
     `phase-worker` itself), not via `phase-runner.sh`. Worker: 14.5 min wall,
     60 tool calls, `subagent_tokens` 224,803, four milestone commits
     (5b7698a6..7787a281), no 450k restart, no permission denial, one
     skill-guard denial (a SKILL.md write bundled into Bash). Coordinator
     cost: one spawn + one ~10-call verification (commits, pointer, trusted
     surface, hole scan, controls, `make -n`). Trap: the telemetry path is
     keyed by session id, which CHANGES when the interactive session restarts;
     arm the Monitor with the id from a fresh agent output path.
     NOT yet measured: `transcript-usage.py` weighted cost of the worker (its
     transcript is under this session's subagents), and the headless runner.
   - UNVERIFIED and the main risk: whether `claude -p` waits for a BACKGROUND
     subagent. If the coordinator's turn ends while the worker is running, the
     process may exit and kill the run. Also unverified: auto mode under `-p`,
     whether rocq-mcp and the hooks load headless, and the session id in the
     stream-json init line.
3. **Skill** `session-economy` via `skill-creator`; gate = named by the telemetry
   hook and idle guard when they fire, plus a pointer from `phase-check`. CLAUDE.md
   skill-map line → `skill-routing-maintenance` (scoped: ~6 queries).
4. **Trial** on one real plan phase. Measure coordinator context at the end and
   total weighted cost against a comparable October session
   (`.claude/tools/transcript-usage.py`; note transcripts older than ~30 days are
   gone, so compare against an October session soon).
5. **Skill slimming** (D7), its own session with Emiel.

## Open questions for Emiel

None open (answered 2026-11-03 as D8–D10).

## Risks

- Every handoff loses detail; worker mistakes come back confident → the
  coordinator re-checks with cheap oracles (compile + hole scan of the touched
  lemma), never by re-reading the worker's whole output.
- Comprehension debt can worsen: Emiel sees summaries, not the work. Design and
  statement changes stay in the coordinator, where Emiel is.
- Coordinator overhead: if events are not rare, the coordinator becomes the new
  long session.

## Handoff (for the next session)

Start line: **Execute PLAN-context-economy Phase 2b**  (the phase-chain benchmark)

Read: the status line, D13, D18, and `.claude/PHASE-WORK.md`. Nothing else.

Preconditions: no other session editing this working tree (one editor per tree).
`.claude/HANDOFF` names a real phase with a current Handoff section. As of
2026-11-04 it points at PLAN-rsa Phase 3b.

Steps:
1. Emiel opts in: "run the phase-chain workflow with maxPhases 1".
2. Afterwards check the workflow's return value, the worker's commits, the
   pointer, and `permission_denials`. Risk: subagent writes under `.claude/` were
   denied in the smoke tests, and the worker must rewrite `.claude/HANDOFF`.
3. Measure the session with `transcript-usage.py` and compare it with PLAN-rsa 3a
   (interactive coordinator, 225k worker tokens).
4. Then Phase 3: turn `.claude/PHASE-WORK.md` into the `session-economy` skill via
   `skill-creator`, with a gate.
