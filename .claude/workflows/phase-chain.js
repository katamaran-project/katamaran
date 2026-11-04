export const meta = {
  name: 'phase-chain',
  description: 'Chain plan phases from .claude/HANDOFF: one fresh phase-worker per phase; stop on NEEDS-EMIEL, a finished plan, or no progress',
  whenToUse: 'Unattended multi-phase plan execution (PLAN-context-economy D18). Emiel starts it; it never merges. args: {retries?: 2, maxPhases?: null}',
  phases: [{ title: 'Phases', detail: 'one fresh phase-worker per plan phase, driven by .claude/HANDOFF' }],
}

// PLAN-context-economy D12b/D13/D18. Replaces the hand-rolled phase-runner.sh.
// The script has no filesystem access, so each worker reports the pointer line
// it found and the one it left (structured output); the stop rules run here:
//   - pointer absent or already NEEDS-EMIEL when a worker starts -> stop at once
//   - worker leaves NEEDS-EMIEL (open question / design choice)   -> stop (D13)
//   - worker deletes the pointer (plan finished)                   -> stop
//   - pointer unchanged after `retries` consecutive workers        -> stop (D13 no-progress guard)
//   - optional maxPhases (e.g. 1 for a benchmark); D13 has no default cap
const A = args || {}
const RETRIES = A.retries || 2
const MAX_PHASES = A.maxPhases || null

const SCHEMA = {
  type: 'object',
  properties: {
    status: { type: 'string', enum: ['DONE', 'STUCK', 'SKIPPED'] },
    pointer_before: { type: 'string', description: 'the .claude/HANDOFF line when you started, verbatim; "" if the file was absent or empty' },
    pointer_after: { type: 'string', description: 'the .claude/HANDOFF line when you finished, verbatim; "" if you deleted it because the plan is finished' },
    phase: { type: 'string', description: '<PLAN-name> Phase <N>' },
    commit: { type: 'string', description: 'short HEAD when you finished' },
    clause: { type: 'string', description: 'one clause: what landed, or the question/blocker' },
  },
  required: ['status', 'pointer_before', 'pointer_after', 'phase', 'commit', 'clause'],
}

const PROMPT = [
  'This is an UNATTENDED phase-chain run (PLAN-context-economy D18): nobody can answer questions.',
  'First `cat .claude/HANDOFF`. It holds one line: `<plan path> | <start line> | <date> <commit> [| NEEDS-EMIEL: <question>]`.',
  'If the file is absent or empty, or the line already carries NEEDS-EMIEL, do NOTHING else: return status SKIPPED with pointer_after equal to pointer_before.',
  'Otherwise execute that start line for that plan exactly as your agent instructions describe (Start / While working / End).',
  'Your instructions say to end with a DONE/STUCK line: put the same content in the structured output instead.',
  'Before returning, `cat .claude/HANDOFF` again and report it verbatim as pointer_after.',
].join('\n')

const NEEDS = /\|\s*NEEDS-EMIEL:\s*(.*)$/
const runs = []
let same = 0
for (let n = 1; ; n++) {
  const r = await agent(PROMPT, { agentType: 'phase-worker', schema: SCHEMA, label: `phase-worker #${n}`, phase: 'Phases' })
  if (!r) {
    runs.push(null)
    same++
    log(`#${n}: worker died (terminal API error or skipped); counts as no progress (${same}/${RETRIES})`)
    if (same >= RETRIES) return { stopped: 'no progress (workers died)', runs }
    continue
  }
  runs.push(r)
  log(`#${n}: ${r.status} | ${r.phase} | ${r.commit} | ${r.clause}`)
  if (r.status === 'SKIPPED' || !r.pointer_before) {
    const q = (r.pointer_before.match(NEEDS) || [])[1]
    return { stopped: q ? `NEEDS-EMIEL already set: ${q}` : 'no pointer to execute', runs }
  }
  if (r.pointer_after === '') return { stopped: 'plan finished (pointer deleted)', runs }
  const q = (r.pointer_after.match(NEEDS) || [])[1]
  if (q) return { stopped: `NEEDS-EMIEL: ${q}`, runs }
  same = r.pointer_after === r.pointer_before ? same + 1 : 0
  if (same >= RETRIES) return { stopped: `no progress: pointer unchanged after ${same} consecutive workers`, runs }
  if (MAX_PHASES && n >= MAX_PHASES) return { stopped: `maxPhases=${MAX_PHASES} reached`, runs }
}
