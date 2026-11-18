---
name: fresh-session
description: >
  Handoff checklist after a PLAN phase commit, then coordinator mode: the next
  phase goes to a fresh phase-worker subagent. Name-only; injected by .claude/hooks/fresh-session-nudge.sh when a
  `git commit` whose message starts `WIP (LLM): PLAN-` succeeds.
---

# Fresh session after a phase

A PLAN phase just landed. The next phase starts best in a FRESH context. Your
job now is to leave a handoff that a context with no memory of this one can
resume from, and then hand the next phase to a fresh `phase-worker`.

**Why.** Context-economy review 1 (2026-11-11,
memory `project_context_economy.md`):
- One session went through 65 compactions because nobody cleared between
  phases.
- Each compaction re-attaches every loaded skill (~14k tokens per request).
  Those copies are load-time snapshots, so a skill edited mid-session comes
  back stale.
- A fresh session loads only what the next phase needs.

Emiel asked for this to be forced rather than left to habit.

## Checklist (do all of it, then report)

1. **PLAN handoff.** The HANDOFF/UPDATE block at the top of the plan file must
   name:
   - the commit that just landed;
   - what is GREEN, with the files built;
   - the exact next step;
   - any decision that is waiting on Emiel.

   A fresh session reads that block first, so "see above" or "as discussed"
   is useless there.
2. **Memory.** Update the `project_<topic>.md` memory and its `MEMORY.md`
   index line: the dated status, the hash, and the next step.
3. **Uncommitted work.** Run `git status --short -uno`. If tracked files are
   modified, either commit them (`git add -u` plus named files) or name them in
   the handoff. Never leave them unexplained.
4. **ZZ probes.** Run `git status --short | command grep ZZ`. Mention any probe
   you created this phase in the handoff (what it showed; keep or delete).
   Never commit them, and do not delete them without Emiel's word.
5. **Background jobs.** Kill any compile, monitor or `run_in_background` job
   you started (by PID), or record its PID and purpose in the handoff.

## Then hand the next phase to a fresh worker (coordinator mode)

Claude Code cannot `/clear` itself, so a fresh context comes from a NEW
`phase-worker` subagent (Emiel's choice, review 2, 2026-11-18). This session
becomes the coordinator.

1. Report in at most five lines: the commit, the handoff location, the next
   step.
2. **Stop and ask Emiel instead** when the next step waits on him: an open
   decision, a GATE review, a merge, or the plan is finished. Then ask him to
   `/clear` as before.
3. Otherwise spawn the worker in the background:
   `Agent(subagent_type: "phase-worker", model: "opus", run_in_background: true,
   prompt: "Execute <plan path> from its HANDOFF: <next step>.")`.
4. **Milestone summaries.** Arm a Monitor that prints each new
   `git log --oneline` line, and relay every `WIP (LLM):` commit to Emiel in
   one line as it lands.
5. **On DONE:** one line to Emiel, then go back to step 2 for the following
   phase.
6. **On STUCK:**
   - ask Emiel the worker's question (AskUserQuestion, self-contained);
   - send the answer to the worker with SendMessage so that it resumes;
   - if the worker cannot be resumed, spawn a fresh one with the answer in its
     prompt.
7. **Stop the chain when:**
   - the plan is finished;
   - a decision or GATE waits on Emiel;
   - two workers in a row end without a new commit;
   - Emiel says stop.

While a chain runs, the coordinator does not read, edit or compile anything
itself, so its context stays small. If it passes ~100k tokens anyway, ask
Emiel to `/clear` and resume coordination from the HANDOFF.

If you ARE a `phase-worker`, ignore this section: end with your DONE line.

If the commit was not a phase boundary (for example, a design note recorded
mid-phase), say so in one line and carry on.
