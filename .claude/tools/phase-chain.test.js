// Offline test of .claude/workflows/phase-chain.js stop rules: a fake agent() replays scripted worker results.
// Run: node .claude/tools/phase-chain.test.js
const fs = require('fs')
const body = fs.readFileSync('/home/emiel/Documents/katamaran/.claude/workflows/phase-chain.js', 'utf8').replace(/^export const meta/m, 'const meta')
const run = new Function('args', 'agent', 'log', `return (async () => { ${body} })()`)
const P = n => `.claude/plans/PLAN-x.md | Execute PLAN-x Phase ${n} | d c`
const r = (status, before, after) => ({ status, pointer_before: before, pointer_after: after, phase: 'x', commit: 'c', clause: 'k' })
const cases = [
  ['advance, advance, finish', [r('DONE', P(1), P(2)), r('DONE', P(2), P(3)), r('DONE', P(3), '')], 'plan finished', 3],
  ['question after 1', [r('DONE', P(1), P(2)), r('STUCK', P(2), P(2) + ' | NEEDS-EMIEL: A or B?')], 'NEEDS-EMIEL: A or B?', 2],
  ['no progress x2', [r('STUCK', P(1), P(1))], 'no progress', 2],
  ['same, advance, same, same', [r('STUCK', P(1), P(1)), r('DONE', P(1), P(2)), r('STUCK', P(2), P(2)), r('STUCK', P(2), P(2))], 'no progress', 4],
  ['no pointer', [r('SKIPPED', '', '')], 'no pointer', 1],
  ['already NEEDS-EMIEL', [r('SKIPPED', P(1) + ' | NEEDS-EMIEL: q?', P(1) + ' | NEEDS-EMIEL: q?')], 'already set: q?', 1],
  ['workers die', [null], 'workers died', 2],
  ['maxPhases 1', [r('DONE', P(1), P(2))], 'maxPhases=1', 1, { maxPhases: 1 }],
  ['retries 3', [r('STUCK', P(1), P(1))], 'no progress', 3, { retries: 3 }],
]
;(async () => {
  let fail = 0
  for (const [label, script, want, calls, args] of cases) {
    let k = 0
    const agent = async (prompt, o) => { if (o.agentType !== 'phase-worker') throw 'agentType'; const x = script[Math.min(k, script.length - 1)]; k++; return x }
    const out = await run(args, agent, () => {})
    const ok = out.stopped.includes(want) && k === calls
    if (!ok) fail++
    console.log(`${ok ? 'ok  ' : 'FAIL'} ${label}: ${out.stopped} (agents=${k})`)
  }
  console.log(fail ? `${fail} failed` : 'all passed'); process.exit(fail ? 1 : 0)
})()
