#!/usr/bin/env bash
# Offline test harness for .claude/hooks/fresh-session-nudge.sh. Builds two
# throwaway repos: P (HEAD = a fresh PLAN commit) and O (HEAD = an ordinary one).
H=/home/emiel/Documents/katamaran/.claude/hooks/fresh-session-nudge.sh
unset CLAUDE_FRESH_NUDGE_OFF FRESH_NUDGE_NOW
T=$(mktemp -d); P=$T/plan; O=$T/other
mk () { git init -q "$1" && git -C "$1" -c user.name=t -c user.email=t@t \
          commit -q --allow-empty -m "$2"; }
mk "$P" 'WIP (LLM): PLAN-arrv-auto D6a -- heavy side GREEN'
mk "$O" 'WIP (LLM): fix typo in skill'
HO=$T/handoff; mk "$HO" 'WIP (LLM): PLAN-rsa — HANDOFF names f739e502 (5c done); next 5d'
export FRESH_NUDGE_STATE=$T/state
pass=0; fail=0; n=0

t () { # $1 expect FIRE|QUIET, $2 command, $3 cwd, $4 agent_id (optional),
       # $5 session_id (optional; default: a fresh one per call, so dedupe is off)
  local json out got r
  n=$((n+1))
  json=$(jq -n --arg c "$2" --arg d "$3" --arg a "${4:-}" --arg s "${5:-t$n}" \
    '{tool_input:{command:$c},tool_response:{stdout:""},cwd:$d,session_id:$s}
     + (if $a == "" then {} else {agent_id:$a} end)')
  out=$(printf '%s' "$json" | bash "$H" 2>/dev/null)
  if printf '%s' "$out" | jq -e '.hookSpecificOutput.additionalContext | test("fresh-session")' >/dev/null 2>&1
  then got=FIRE; else got=QUIET; fi
  if [ "$got" = "$1" ]; then r="ok  "; pass=$((pass+1)); else r="FAIL"; fail=$((fail+1)); fi
  printf '%s %-5s %s\n' "$r" "$got" "$(printf '%s' "$2" | head -c 90 | tr '\n' ' ')"
}

echo "=== must FIRE (fresh PLAN commit at HEAD) ==="
t FIRE  'git commit -q -m "WIP (LLM): PLAN-arrv-auto D6a"' "$P"
t FIRE  "cd $P && git add -u && git commit -q -F - <<'EOF'
WIP (LLM): PLAN-arrv-auto D6a
EOF" "$O"
t FIRE  "git -C $P commit -q -m x" "$O"
t FIRE  "cd $O; cd $P && git commit -q --amend --no-edit && git log --oneline -1" /
t FIRE  "cd $T && cd plan && git commit -q -m x" /

echo "=== must stay QUIET ==="
t QUIET 'git commit -q -m x' "$O"                              # ordinary subject
t QUIET "cd $O && git commit -q -m x" "$P"                     # cd wins over cwd
t QUIET 'git log --oneline -3' "$P"                            # not a commit
t QUIET "git commit-tree 'HEAD^{tree}' -m x" "$P"              # not a commit word
t QUIET 'git cherry-pick 0b5e218f' "$P"
t QUIET "echo 'later: git commit -m x'" "$P"
t QUIET 'git commit -q -m x' "$T/missing"                      # no such dir
t QUIET 'git commit -q -m x' "$P" 'agent-123'                  # subagent
FRESH_NUDGE_NOW=$(( $(date +%s) + 500 )) \
  t QUIET 'git commit -q -m x' "$P"                            # HEAD stale = commit failed

echo "=== once per phase ==="
t QUIET 'git commit -q -m x' "$HO"                             # HANDOFF commit
t FIRE  'git commit -q -m x' "$P" '' same                      # first in session
t QUIET 'git add -u && git commit -q -m y' "$P" '' same        # same HEAD again
t FIRE  'git commit -q -m x' "$P" '' other                     # other session

echo "=== override ==="
CLAUDE_FRESH_NUDGE_OFF=1 t QUIET 'git commit -q -m x' "$P"

echo "=== malformed input never crashes ==="
for junk in '' 'not json' '{}' '{"tool_input":null}'; do
  printf '%s' "$junk" | bash "$H" >/dev/null 2>&1; rc=$?
  if [ $rc -eq 0 ]; then pass=$((pass+1)); echo "ok   exit0 <$junk>"; else fail=$((fail+1)); echo "FAIL exit$rc <$junk>"; fi
done

rm -rf "$T"
echo "pass=$pass fail=$fail"
[ $fail -eq 0 ]
