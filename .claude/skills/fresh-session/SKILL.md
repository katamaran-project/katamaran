---
name: fresh-session
description: >
  Handoff checklist after a PLAN phase commit, ending with a request to Emiel to
  /clear. Name-only; injected by .claude/hooks/fresh-session-nudge.sh when a
  `git commit` whose message starts `WIP (LLM): PLAN-` succeeds.
---

# Fresh session after a phase

A PLAN phase just landed. The next phase starts best in a NEW session. Your job
now is to leave a handoff that a session with no memory of this one can resume
from, and then stop.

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

## Then stop

Report in at most five lines:
- the commit;
- the handoff location;
- the next step;
- the line to resume with, e.g. "Resume PLAN-arrv-auto from its HANDOFF".

Ask Emiel to `/clear` (or open a new session) before the next phase. Do not
start the next phase in this session unless Emiel says so in reply. A go-ahead
given earlier in the session for "the whole plan" does not count, because the
point is a fresh context at each phase boundary.

If the commit was not a phase boundary (for example, a design note recorded
mid-phase), say so in one line, skip the `/clear` request and carry on.
