---
name: rocq-compile-oom
description: >
  A heavy Rocq/Coq compile (vm_compute-heavy VC proofs — e.g. a fuel-30+
  solve_vc in CFGVer) gets silently KILLED — `Terminated` / `Error 143`, no Coq
  error at all. This is the OUT-OF-MEMORY / orphaned-process diagnosis
  specifically (system memory/swap pressure, leftover orphaned MCP-server node
  processes — removing an MCP server from Claude Code's config does not kill
  its already-running process), not a general "my compile is slow" symptom.
  Use when a compile has actually died with no diagnostic, or once
  **rocq-timeout-triage** (the general entry point for "way slower than
  expected"/timeout symptoms) has already pointed here because the hang looks
  memory-related. Do NOT use this for a compile that is simply still in
  progress — a tool reporting "still running after Ns, moved to background" is
  normal, routine async behavior, not a failure. NOT for actual Coq compile
  errors or stale .vo/.vos artifacts (rocq-doctor), and NOT for tactic-level
  failures that DO produce a Coq error message (rocq-pitfalls). NOT for a hang
  that reproduces at the IDENTICAL position regardless of timeout (e.g. same
  last_completed sentence at 120s and 580s) once process/memory health is
  ALREADY confirmed clean — that signature points to a genuine proof-term bug,
  not resource exhaustion. NOT for a hang that scales with a specific parameter
  you just changed (N, fuel, table size) — that's a capacity/complexity
  question, triage it via **rocq-timeout-triage** first (it may turn out to be
  the known CFGVer backward-branch-loop exponential blowup — see
  cfgver-scaling-diagnostics/core-monads — which this skill's memory checks
  won't explain or fix).
---

# Rocq compile OOM / silent-kill diagnosis

**Symptom:** a heavy `coqc`/`vm_compute` dies with `Terminated` / `Error 143` and
NO Coq diagnostic, often on a file with no diff that compiled minutes ago. It is
memory, not a regression in your code, until shown otherwise. Incident details:
`.claude/archive/skill-history-rocq-compile-oom-2026-11-10.md`.

## Cause 1: orphaned processes

Removing an MCP server from the config does not kill its running processes.
Orphans linger for days, and dozens of them add up to GBs of RSS and swap.

```bash
free -h                                        # swap near the ceiling is the lead
ps -eo pid,ppid,rss,etime,cmd | command grep <server-or-node>
ps -p $(pgrep -u "$USER" -x systemd) -o pid,cmd   # the systemd --user pid
```

A process is a safe-to-kill orphan iff its `ppid` is `systemd --user`. A process
whose parent is a live `claude` session is still in use, so leave it alone. Kill
orphans by PID (not `pkill -f`), re-check `free -h`, and retry the compile
unchanged. If it now succeeds, the failure was pure memory pressure.

## Cause 2: a parallel build (`make -jN`)

No orphans, and `-j1` of the same target is clean. Every `coqc` loading the
CFGVer/µSail closure pays a load floor, so `-jN` needs N × that at once. On the
patched switch `katamaran-8.20-hc` (kernel hash-cons patch, 2026-11-23) the floor
is ~1.0–1.6 GB and only `RsaMontymul` (7.4 GB) and `MuladdParamTailVC` (3.4 GB)
exceed 3 GB; on the unpatched `katamaran-8.20` it was ~3.6–4.4 GB (see the
`project-compile-cost` memory). If peaks look 4× too high, check `which coqc`. It
strikes right after a checkout or merge bumps `.vo` mtimes.

**Fix: bound `-j` by RAM, not cores.** `scripts/gate.sh` budgets
`(MemTotal − 6 GB reserve) / 3 GB` per job, clamped to `[1, nproc]`, and honours
`GATE_JOBS=N`. The floor is not reducible in the MODEL (`vm_compute` needs the
terms transparent, and a `vos` load costs the same as a `vo` load). What did cut
it was the kernel: unshared functor-parameter / Include signatures, fixed by the
hash-cons patch. Don't chase it in the model.

## Not this skill: a hang at the IDENTICAL position

If `last_completed` is the same at 120 s and 580 s and process health is clean,
it is genuine non-termination in the proof term. CFGVer instance: discharging
(the since-removed) `gen_contract_noninterferent_param`'s premises in natural order instead of
`valid_contract` FIRST hangs `Qed` under the full import set
(**cfgver-gen-contract**).

## Isolating a suspected hang

- Write a throwaway `ZZ*.v` INSIDE the repo (`Require` needs `_CoqProject`), with
  only the suspect lemma and its `Require`s.
  - If it hangs the same way standalone, the lemma plus its imports is the bug.
  - If it fails fast, even with a different error, it is not an infinite loop;
    look elsewhere.
- Narrow down with `Show. Admitted.` before the suspect tactic. The batch
  compile's output shows the remaining goal.
- On a heavy file, batch `rocq_compile_file` cycles beat `rocq_start`, whose
  load alone can take longer.
- Delete the probe afterwards.
