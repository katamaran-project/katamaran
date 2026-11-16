#!/usr/bin/env bash
# Test suite for skill-path-guard.sh's core retarget and the CONTENT-gated
# CFGVer topic skills (cfgver-loop-vc, cfgver-ghosts, cfgver-arrays), added
# 2026-11-10 when core-executor-internals and cfgver-executor were split.
# Same JSON-parsing discipline as test-skill-path-guard-leakage.sh: the hook
# denies with permissionDecision, not an exit code.
cd "$(dirname "$0")/../.." || exit 1
pass=0; fail=0
t() {  # name payload skill want
  got=$(printf '%s' "$2" | .claude/hooks/skill-path-guard.sh 2>/dev/null \
        | jq -r --arg s "$3" 'if (.hookSpecificOutput.permissionDecisionReason // "") | test("\\* " + $s + "\n") then "deny" else "allow" end' 2>/dev/null)
  [ -z "$got" ] && got=allow
  if [ "$got" = "$4" ]; then pass=$((pass+1)); echo "  PASS  $1"; \
  else fail=$((fail+1)); echo "  FAIL  $1  got=$got want=$4"; fi
}
S='"session_id":"topicguardtest"'
C=/x/case_study/RiscvPmp/CFGVer
echo "== core retarget =="
t "Solver.v -> core-solver"            "{$S,\"tool_input\":{\"file_path\":\"/x/theories/Symbolic/Solver.v\",\"new_string\":\"x\"}}" core-solver deny
t "Solver.v not core-monads"           "{$S,\"tool_input\":{\"file_path\":\"/x/theories/Symbolic/Solver.v\",\"new_string\":\"x\"}}" core-monads allow
t "Monads.v -> core-monads"            "{$S,\"tool_input\":{\"file_path\":\"/x/theories/Symbolic/Monads.v\",\"new_string\":\"x\"}}" core-monads deny
t "SymbolicExecutor.v -> core-monads"  "{$S,\"tool_input\":{\"file_path\":\"/x/theories/MicroSail/SymbolicExecutor.v\",\"new_string\":\"x\"}}" core-monads deny
t "Refinement/Monads.v -> core-monads" "{$S,\"tool_input\":{\"file_path\":\"/x/theories/Refinement/Monads.v\",\"new_string\":\"x\"}}" core-monads deny
echo "== topic gates fire =="
t "Adequacy: loop rule"        "{$S,\"tool_input\":{\"file_path\":\"$C/Adequacy.v\",\"new_string\":\"Lemma blockSound_of_loop_vc\"}}" cfgver-loop-vc deny
t "Verifier: SelfCall"         "{$S,\"tool_input\":{\"file_path\":\"$C/Verifier.v\",\"new_string\":\"Record SelfCall\"}}" cfgver-loop-vc deny
t "example: cfg_vc_loop"       "{$S,\"tool_input\":{\"file_path\":\"$C/Example/CountdownRec.v\",\"content\":\"Lemma v : cfg_vc_loop b a.\"}}" cfgver-loop-vc deny
t "REMOVING a loop_post"       "{$S,\"tool_input\":{\"file_path\":\"$C/Contracts.v\",\"old_string\":\"loop_post ex Q\",\"new_string\":\"\"}}" cfgver-loop-vc deny
t "VerifierRel: rexec_ghosts"  "{$S,\"tool_input\":{\"file_path\":\"$C/VerifierRel.v\",\"new_string\":\"rexec_ghosts gs\"}}" cfgver-ghosts deny
t "Machine: havoc_regs"        "{$S,\"tool_input\":{\"file_path\":\"/x/case_study/RiscvPmp/Machine.v\",\"new_string\":\"havoc_regs\"}}" cfgver-ghosts deny
t "Sig: arrv"                  "{$S,\"tool_input\":{\"file_path\":\"/x/case_study/RiscvPmp/Sig.v\",\"new_string\":\"| arrv\"}}" cfgver-arrays deny
t "Rsa example: clem_arrv"     "{$S,\"tool_input\":{\"file_path\":\"$C/Example/Rsa/RsaMemcpy.v\",\"new_string\":\"AnnotCLemma (clem_arrv_join 4 4 a b c)\"}}" cfgver-arrays deny
echo "== stays silent otherwise =="
t "Adequacy: unrelated"        "{$S,\"tool_input\":{\"file_path\":\"$C/Adequacy.v\",\"new_string\":\"iIntros (v) H.\"}}" cfgver-loop-vc allow
t "ZZ probe with every token"  "{$S,\"tool_input\":{\"file_path\":\"$C/Example/Rsa/ZZProbe.v\",\"new_string\":\"arrv cfg_vc_loop sexec_ghost\"}}" cfgver-arrays allow
t "ZZ probe: loop token"       "{$S,\"tool_input\":{\"file_path\":\"$C/Example/ZZProbe.v\",\"new_string\":\"cfg_vc_loop\"}}" cfgver-loop-vc allow
t "theories/ file with arrv"   "{$S,\"tool_input\":{\"file_path\":\"/x/theories/Symbolic/Solver.v\",\"new_string\":\"arrv\"}}" cfgver-arrays allow
t "markdown with every token"  "{$S,\"tool_input\":{\"file_path\":\"$C/plans/PLAN-x.md\",\"new_string\":\"arrv cfg_vc_loop sexec_ghost\"}}" cfgver-loop-vc allow
echo; echo "  $pass passed, $fail failed"; [ "$fail" -eq 0 ]
