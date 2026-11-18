#!/usr/bin/env bash
# PostToolUse(Bash): after a SUCCESSFUL phase commit (`git commit` whose subject
# starts `WIP (LLM): PLAN-`), injects a pointer to the `fresh-session` skill:
# write the handoff, then ask Emiel to /clear before the next phase.
#
# WHY (context-economy review 1, 2026-11-11): one session ran 65 compactions
# because nobody cleared between phases; each compaction re-attaches ~14k tokens
# of skills, as stale load-time snapshots. Emiel: "start a new session, but try
# to force it, maybe have a skill suggest it" -> chose "Hook + small skill".
#
# OUTPUT CHANNEL: JSON hookSpecificOutput.additionalContext. Plain stdout from a
# PostToolUse hook is recorded as `hook_success` and shown in the transcript
# view only -- it does NOT reach the model (verified 2026-11-11 with a probe
# against rocq-error-injector.sh, which still prints plain stdout).
#
# TRIGGER: the command contains `git commit` as a COMMAND WORD (so `git log`,
# `git commit-tree`, a cherry-pick or an echo mentioning a commit do not fire).
# SUCCESS TEST: ask git. Every commit here is `git commit -q` (250/250 in the
# transcripts, 2026-11-11), which prints NO `[branch hash]` summary line, so the
# tool output cannot tell. Instead: HEAD's subject starts `WIP (LLM): PLAN-` and
# HEAD is under 120 s old. A rejected commit leaves the older HEAD -> quiet.
# Repo dir: `git -C <dir>`, else the last `cd <dir>` before the commit, else the
# hook input's cwd.
#
# Silent in a subagent (agent_id set): the coordinator owns the session.
# Never blocks, never crashes: always exit 0. Override: CLAUDE_FRESH_NUDGE_OFF=1.
set -u
[ -n "${CLAUDE_FRESH_NUDGE_OFF:-}" ] && exit 0

input=$(cat)

aid=$(printf '%s' "$input" | jq -r '.agent_id // ""' 2>/dev/null) || exit 0
[ -z "$aid" ] || exit 0

cmd=$(printf '%s' "$input" | jq -r '.tool_input.command // ""' 2>/dev/null) || exit 0
cmd=${cmd//$'\n'/;}
re_cmd='(^|[;&|(])[[:space:]]*git([[:space:]]+-C[[:space:]]+[^[:space:]]+)?[[:space:]]+commit([[:space:]]|$)'
[[ $cmd =~ $re_cmd ]] || exit 0
gitcall=${BASH_REMATCH[0]}
before=${cmd%%"$gitcall"*}

dir=$(printf '%s' "$input" | jq -r '.cwd // ""' 2>/dev/null) || dir=
re_cd='(^|[;&|(])[[:space:]]*cd[[:space:]]+([^;&|[:space:]]+)'
rest=$before
while [[ $rest =~ $re_cd ]]; do
  d=${BASH_REMATCH[2]}
  case $d in /*) dir=$d ;; *) dir=${dir:+$dir/}$d ;; esac
  rest=${rest#*"${BASH_REMATCH[0]}"}
done
re_C='-C[[:space:]]+([^[:space:]]+)'
[[ $gitcall =~ $re_C ]] && dir=${BASH_REMATCH[1]}
[ -n "$dir" ] && [ -d "$dir" ] || exit 0

head=$(git -C "$dir" log -1 --format='%h%x09%ct%x09%s' 2>/dev/null) || exit 0
IFS=$'\t' read -r hash ctime subj <<<"$head"
case $ctime in ''|*[!0-9]*) exit 0 ;; esac
now=${FRESH_NUDGE_NOW:-$(date +%s)}
[ $((now - ctime)) -le 120 ] || exit 0
re_subj='^WIP \(LLM\): (PLAN-[A-Za-z0-9_-]+)'
[[ $subj =~ $re_subj ]] || exit 0
plan=${BASH_REMATCH[1]}

# ONCE PER PHASE (review 2, 2026-11-18: it fired 2-3x per phase). (a) The
# HANDOFF commit is the fresh-session checklist's OWN output -> never re-nudge on
# it. (b) Any later Bash mentioning `git commit` within 120 s re-saw the same
# HEAD -> remember nudged hashes per session.
shopt -s nocasematch
[[ $subj == *handoff* ]] && exit 0
shopt -u nocasematch
sid=$(printf '%s' "$input" | jq -r '.session_id // ""' 2>/dev/null) || sid=
state=${FRESH_NUDGE_STATE:-${XDG_RUNTIME_DIR:-/tmp}/claude-fresh-nudge}
mkdir -p "$state" 2>/dev/null
seen=$state/${sid:-nosid}
grep -qxF "$hash" "$seen" 2>/dev/null && exit 0
printf '%s\n' "$hash" >>"$seen" 2>/dev/null

msg="FRESH-SESSION POINTER (fresh-session-nudge): phase commit ${hash} on ${plan} just landed. Load the fresh-session skill NOW and run its checklist (PLAN handoff, memory line, uncommitted files, ZZ probes, background jobs), then follow its coordinator section: hand the next phase to a fresh phase-worker subagent, or stop and ask Emiel if the next step waits on him. If this commit was not a phase boundary, say so in one line and carry on."

jq -n --arg m "$msg" \
  '{hookSpecificOutput:{hookEventName:"PostToolUse",additionalContext:$m}}' 2>/dev/null
exit 0
