#!/usr/bin/env bash
# Offline test harness for .claude/hooks/rocq-error-injector.sh (added 2026-11-18,
# context-economy review 2: string-shaped rocq-mcp responses were never read, and
# Bash reads of docs produced only false positives).
H=/home/emiel/Documents/katamaran/.claude/hooks/rocq-error-injector.sh
pass=0; fail=0

t () { # $1 FIRE|QUIET, $2 label, $3 hook-input JSON
  local out got r
  out=$(printf '%s' "$3" | bash "$H" 2>/dev/null)
  if printf '%s' "$out" | jq -e '.hookSpecificOutput.additionalContext | test("SKILL POINTER")' >/dev/null 2>&1
  then got=FIRE; else got=QUIET; fi
  if [ "$got" = "$1" ]; then r="ok  "; pass=$((pass+1)); else r="FAIL"; fail=$((fail+1)); fi
  printf '%s %-5s %s\n' "$r" "$got" "$2"
}
bash_in () { jq -n --arg c "$1" --arg o "$2" '{tool_name:"Bash",tool_input:{command:$c},tool_response:{stdout:$o,stderr:""}}'; }
mcp_str () { jq -n --arg o "$1" '{tool_name:"mcp__rocq-mcp__rocq_check",tool_input:{},tool_response:$o}'; }
mcp_arr () { jq -n --arg o "$1" '{tool_name:"mcp__rocq-mcp__rocq_compile_file",tool_input:{},tool_response:[{type:"text",text:$o}]}'; }
mcp_obj () { jq -n --arg o "$1" '{tool_name:"mcp__rocq-mcp__rocq_check",tool_input:{},tool_response:{content:[{type:"text",text:$o}]}}'; }

echo "=== must FIRE (real errors) ==="
t FIRE  'rocq-mcp string: lia witness'      "$(mcp_str '{"success":false,"error":"Tactic failure: Cannot find witness."}')"
t FIRE  'rocq-mcp array: Wrong bullet'      "$(mcp_arr 'Error: Wrong bullet -: Current bullet - is not finished.')"
t FIRE  'rocq-mcp object: iApply error'     "$(mcp_obj 'Error: iApply: cannot apply (ptsto x v)')"
t FIRE  'rocq-mcp string: VC residual'      "$(mcp_str 'VerificationConditionWithErasure (...)')"
t FIRE  'Bash coqc: No applicable tactic'   "$(bash_in 'coqc -Q theories Katamaran X.v' 'Error: No applicable tactic.')"
t FIRE  'Bash make: Killed'                 "$(bash_in 'make -f Makefile.coq X.vo' 'make: *** [X.vo] Killed')"
t FIRE  'Bash tail of compile log'          "$(bash_in 'tail -c 3000 /tmp/x/m5.log' 'Error: Wrong bullet -.')"
t FIRE  'Bash gate.sh: inconsistent'        "$(bash_in 'scripts/gate.sh' 'X makes inconsistent assumptions over library Y')"

echo "=== must stay QUIET (docs that merely mention the strings) ==="
t QUIET 'sed of PLAN with iApply+Error'     "$(bash_in 'sed -n 1,50p plans/PLAN-rsa.md' 'iApply failed with Error in phase 3')"
t QUIET 'cat memory: moved to background'   "$(bash_in 'cat memory/project_arrv_auto.md' 'compile moved to background; still running')"
t QUIET 'grep skills: Cannot find witness'  "$(bash_in 'command grep -rn witness .claude/skills' 'lia "Cannot find witness"')"
t QUIET 'python analysis output'            "$(bash_in 'python3 - <<EOF' 'Wrong bullet / No applicable tactic')"
t QUIET 'rocq-mcp success, no pattern'      "$(mcp_str '{"success":true,"goals":[]}')"
t QUIET 'harness: moved to background'      "$(mcp_str 'Command moved to background')"

echo "=== malformed input never crashes ==="
for junk in '' 'not json' '{}' '{"tool_response":null}' '{"tool_response":42}'; do
  printf '%s' "$junk" | bash "$H" >/dev/null 2>&1; rc=$?
  if [ $rc -eq 0 ]; then pass=$((pass+1)); echo "ok   exit0 <$junk>"; else fail=$((fail+1)); echo "FAIL exit$rc <$junk>"; fi
done

echo "pass=$pass fail=$fail"
[ $fail -eq 0 ]
