# Working in phases: handoff, agents, coordinator, chain

The short version of PLAN-context-economy, for a session that has to USE it.
Why it exists: token cost comes from re-reading long contexts (72% of October's
cost), so long work runs as one fresh context per plan phase, carried by the
plan's Handoff section. Details and measurements: `.claude/plans/PLAN-context-economy.md`.

## The pieces

| Piece | Where | What it does |
|---|---|---|
| Handoff section | in each plan | The ONLY carrier between phases. Test: could a fresh session start the next phase from the status line + Handoff alone? |
| Pointer | `.claude/HANDOFF` (gitignored) | One line: `<plan path> \| Execute <PLAN> Phase <N> \| <date> <commit> [\| NEEDS-EMIEL: <question>]` |
| `/handoff` | `.claude/skills/handoff/` | USER-invoked. Updates plan + memory pointer, commits, writes the pointer. Then `/clear` and say "go" |
| Announcer | `.claude/hooks/handoff-announce.sh` | On startup / `/clear`, shows the pending pointer; with `NEEDS-EMIEL` it shows the question first |
| `phase-worker` | `.claude/agents/` | Opus, `permissionMode: auto`. Executes ONE phase from its Handoff and commits at every milestone. Ends `DONE \| …` or `STUCK \| …`. Never merges, never decides design |
| `reader` | `.claude/agents/` | Sonnet, read-only. Returns `ANSWER / EVIDENCE path:line / NOT CHECKED`. Use when you need a conclusion, not text to edit (~23k start-up) |
| `rocq-prover` | `.claude/agents/` | Proves ONE fixed-statement lemma: no Admitted/Axiom, attempt budget, PROVED or STUCK report |
| Telemetry | `.claude/hooks/context-telemetry.sh` | One line per agent per first crossing of 150k/300k/450k/… in `<scratchpad>/telemetry/events.log` |
| `phase-chain` | `.claude/workflows/phase-chain.js` | Unattended chain: one fresh `phase-worker` per phase until a stop rule |
| Cost | `python3 -I .claude/tools/transcript-usage.py ~/.claude/projects/-home-emiel-Documents-katamaran [SESSION_ID…]` | Weighted token cost per session, subagents included |

## Three ways to run a phase

1. **Plain session**: `/handoff` → `/clear` → "go". The session does the phase
   itself. Fine for short phases or ones full of design questions.
2. **Interactive coordinator**: used for PLAN-rsa 3a, which took 14.5 min and
   225k worker tokens. The session you talk to spawns ONE `phase-worker` with
   the start line, waits, and then verifies cheaply: commits, the pointer, the
   trusted-surface diff, a hole scan, `make -n`. It does not read the worker's
   whole output and does not edit (one editor per tree).
   - It watches `tail -n0 -F <scratchpad>/telemetry/events.log` with `Monitor`.
   - It MAY stop the worker and start a fresh one from the Handoff at any time,
     e.g. after a 450k crossing, if HEAD moved since that worker started.
   - **Trap:** the scratchpad path contains the session id, which CHANGES when
     the interactive session restarts. Take the id from a fresh agent's output
     path before arming the Monitor.
3. **Unattended chain**: run the saved workflow `phase-chain`. Ask for it by
   name ("run the phase-chain workflow"); a workflow needs your explicit opt-in.
   - args `{maxPhases: 1}` for a single benchmark phase, `{retries: 2}` for the
     no-progress guard.
   - It stops on: no pointer; `NEEDS-EMIEL` (before or after a worker); the plan
     finished (pointer deleted); the pointer unchanged after `retries` workers in
     a row, including workers that died; `maxPhases`.
   - Each worker returns its pointer before/after as structured output, because
     a workflow script cannot read files.
   - No mid-phase restart: the script cannot watch a running agent.
   - Stop-rule test: `node .claude/tools/phase-chain.test.js`.

## Rules that bite

- **One editing agent per working tree.** Two sessions in the same tree means
  races on the pointer and the plan. Use a worktree for parallel work.
- **Skills are per agent.** Skill-load markers carry the agent id, so a skill the
  coordinator loaded does NOT satisfy a worker's guard. Each agent loads its own.
- **A question stops the line.** A worker that hits a design choice or a
  statement change writes `| NEEDS-EMIEL: <q>` into the pointer and the question
  into the Handoff, then ends STUCK. Any other STUCK is just retried, and the
  no-progress guard ends it.
- **Permissions:** the agents run `permissionMode: auto` from their frontmatter.
  A headless or unattended coordinator stays `default`, which is fine because it
  never edits. Smoke tests found subagent writes under `.claude/` denied. A
  worker on a plan in `.claude/plans/`, or writing `.claude/HANDOFF`, may
  therefore be blocked. Check `permission_denials` before reading a stop as
  no progress. UNTESTED in `phase-chain`.
- **A denied Bash call loses everything in it.** One call is an edit OR a guarded
  command. The Bash skill-write guard also fires on any command whose TEXT names
  a `SKILL.md` path, so use the Edit tool there.
- **Merging stays with Emiel.** That includes the comprehension check before a
  merge into `KatamaranRel`. No worker or workflow merges or pushes.
