#!/bin/sh
# scripts/coqc-stack.sh — coqc with a 64 MB system stack.
#
# Used as COQC by Makefile.coq.local, so every `make -f Makefile.coq` build
# (and scripts/gate.sh's build step) gets it.
#
# Why (PLAN-rsa 5d, 2026-11-17): Coq 8.20 on OCaml 4.14 runs its kernel on
# the system stack, 8 MB by default (`ulimit -s` 8192).  The CFGVer executor
# quantifies a program's instruction words as ONE variable
# `"w" ∷ ty.bvec (words_width n)` (Verifier.v, words_ctx / sexec_triple_addr),
# 32 bits per instruction.  After vm_compute that width is a UNARY nat, and
# the kernel's re-check at Qed recurses through it: a 798-instruction
# segment (RsaSquare.v, 25536 deep) overflows 8 MB, 205 instructions (6560)
# do not.  64 MB covers the whole ~950-instruction modpow listing with
# margin.  The real fix (chunk the word variable, or keep its width from
# reducing) is a theories/ change, recorded in PLAN-rsa.
#
# The stack limit is address space, not reserved memory: only the pages
# the recursion touches are used.  A larger limit already in force is kept.
# Another compiler binary: set COQC_REAL (default: coqc on PATH).
cur=$(ulimit -s)
if [ "$cur" != unlimited ] && [ "$cur" -lt 65536 ]; then
  ulimit -s 65536
fi
exec "${COQC_REAL:-coqc}" "$@"
