# Twinned older examples deleted by PLAN-cleanup Phase 4 step 0 (2026-11-19, decision 10)

Each file is verbatim as of commit `e8f2cd43` (the last commit that contains it; also recoverable from git history).
Their newer twins: `Example/CheckScalar/CheckScalarParam*` (+ `CheckScalarPtr`) for BearSSLCheckScalar (16 straight-line instructions),
`Example/Muladd/MuladdParam*` for BearSSLMuladd (12 instructions, the `q` fragment). End theorems removed from the trusted surface:
`check_scalar_noninterferent_param`, `check_scalar_noninterferent`, `muladd_q_noninterferent_param`, `muladd_q_noninterferent`.
`BearSSLMuladd.v`'s header also holds the "Breaking Bad" (Schneider et al., ASIA CCS'25) story of the compiler-induced
branch in `br_i31_muladd_small` and the inline-asm barrier fix; the EQ/NOT/MUX bodies were copied into `BearSSLModpow.v`.

## case_study/RiscvPmp/CFGVer/Example/BearSSLCheckScalar.v (lines 1-156, all)

```coq
(******************************************************************************)
(* Copyright (c) 2020 Steven Keuchel, Dominique Devriese, Sander Huyghebaert  *)
(* All rights reserved.                                                       *)
(*                                                                            *)
(* Redistribution and use in source and binary forms, with or without         *)
(* modification, are permitted provided that the following conditions are     *)
(* met:                                                                       *)
(*                                                                            *)
(* 1. Redistributions of source code must retain the above copyright notice,  *)
(*    this list of conditions and this disclaimer.                            *)
(*                                                                            *)
(* 2. Redistributions in binary form must reproduce the above copyright       *)
(*    notice, this list of conditions and the following disclaimer in the     *)
(*    documentation and/or other materials provided with the distribution.    *)
(*                                                                            *)
(* THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS        *)
(* "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED  *)
(* TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR *)
(* PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR          *)
(* CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL,      *)
(* EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO,        *)
(* PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR         *)
(* PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF     *)
(* LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING       *)
(* NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS         *)
(* SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.               *)
(******************************************************************************)

(* ========================================================================= *)
(* Example/BearSSLCheckScalar.v — BearSSL P-256 `check_scalar`, compare step.*)
(*                                                                           *)
(* Target 3 of 3 from the "Breaking Bad" BearSSL disclosure (Schneider et    *)
(* al., ASIA CCS'25, arXiv:2410.13489, appendix A.5.4 / Table 12).           *)
(*                                                                           *)
(* The instruction list and reg spec definitions below are                   *)
(* STATEMENT-RELEVANT: the noninterference theorem in                        *)
(* BearSSLCheckScalarResult.v references them by name.  The contract and     *)
(* valid_* VC proof are not.                                                 *)
(* ========================================================================= *)

From Katamaran Require Import RiscvPmp.CFGVer.Example.Prelude.

(* ------------------------------------------------------------------------ *)
(* ORIGINAL C — BearSSL src/ec/ec_p256_m62.c:1610 (commit 79c060e).          *)
(* Checks that the secret scalar k is nonzero and below the curve order, by  *)
(* comparing it to P256_N byte by byte in constant time:                     *)
(*                                                                           *)
(*     static uint32_t                                                       *)
(*     check_scalar(const unsigned char *k, size_t klen)                     *)
(*     {                                                                     *)
(*         uint32_t z;                                                       *)
(*         int32_t c;                                                        *)
(*         size_t u;                                                         *)
(*                                                                           *)
(*         if (klen > 32) {                                                  *)
(*             return 0;                                                     *)
(*         }                                                                 *)
(*         z = 0;                                                            *)
(*         for (u = 0; u < klen; u ++) {                                     *)
(*             z |= k[u];                                                    *)
(*         }                                                                 *)
(*         if (klen == 32) {                                                 *)
(*             c = 0;                                                        *)
(*             for (u = 0; u < klen; u ++) {                                 *)
(*                 c |= -(int32_t)EQ0(c) & CMP(k[u], P256_N[u]);   <-- here  *)
(*             }                                                             *)
(*         } else {                                                          *)
(*             c = -1;                                                       *)
(*         }                                                                 *)
(*         return NEQ(z, 0) & LT0(c);                                        *)
(*     }                                                                     *)
(*                                                                           *)
(* with, from src/inner.h:                                                   *)
(*                                                                           *)
(*     static inline uint32_t GT(uint32_t x, uint32_t y) {                   *)
(*         uint32_t z = y - x;                                               *)
(*         return (z ^ ((x ^ y) & (x ^ z))) >> 31;                           *)
(*     }                                                                     *)
(*     static inline int32_t CMP(uint32_t x, uint32_t y) {                   *)
(*         return (int32_t)GT(x, y) | -(int32_t)GT(y, x);                    *)
(*     }                                                                     *)
(*     static inline uint32_t EQ0(int32_t x) {                               *)
(*         uint32_t q = (uint32_t)x;                                         *)
(*         return ~(q | -q) >> 31;                                           *)
(*     }                                                                     *)
(*                                                                           *)
(* The paper (Table 12, appendix A.5.4) reports LLVM 12–15 on riscv64 and    *)
(* x86-i386 replacing this bitmask arithmetic with a secret-dependent BRANCH *)
(* (the finding is for the i62/i64 P-256 implementations, i.e. 64-bit).      *)
(*                                                                           *)
(* On the RV32I configuration this case study targets, clang 18.1.3          *)
(* --target=riscv32 -march=rv32i -mabi=ilp32 emits branch-free code at every *)
(* -O level we tried: at -O2 the whole 32-iteration loop compiles with a     *)
(* single `bne` on the PUBLIC loop counter and no secret-dependent branch at *)
(* all.  So on 32-bit RISC-V this is already a correct implementation.       *)
(*                                                                           *)
(* Verified here is the loop BODY — the comparison step that carries the     *)
(* whole bitmask idiom, and the granularity of the paper's own minimal       *)
(* reproducer:                                                               *)
(*                                                                           *)
(*     int32_t check_scalar_step(int32_t c, uint32_t ku, uint32_t nu) {      *)
(*         return c | (-(int32_t)EQ0(c) & CMP(ku, nu));                      *)
(*     }                                                                     *)
(*                                                                           *)
(* clang 18.1.3 --target=riscv32 -march=rv32i -mabi=ilp32 -O2 gives the      *)
(* 16-instruction branch-free listing below — note it inlines BOTH GT calls  *)
(* of CMP, which is why the same `xor a4, a2, a1` feeds two mask chains.     *)
(* Argument registers per the RISC-V calling convention: A0 = c, A1 = ku,    *)
(* A2 = nu; A3-A5 are compiler-chosen scratch; the result returns in A0.     *)
(* Translated with tools/asm_to_ast.py; trailing `ret` dropped as usual.     *)
(* ------------------------------------------------------------------------ *)
Definition check_scalar_instrs : list AST :=
  [ RTYPE A1 A2 A3 RISCV_SUB                (* sub   a3, a2, a1 *)
  ; RTYPE A1 A2 A4 RISCV_XOR                (* xor   a4, a2, a1 *)
  ; RTYPE A1 A3 A5 RISCV_XOR                (* xor   a5, a3, a1 *)
  ; RTYPE A4 A5 A5 RISCV_AND                (* and   a5, a5, a4 *)
  ; RTYPE A3 A5 A3 RISCV_XOR                (* xor   a3, a5, a3 *)
  ; SHIFTIOP (bv.of_Z 31) A3 A3 RISCV_SRLI  (* srli  a3, a3, 31 *)
  ; RTYPE A2 A1 A1 RISCV_SUB                (* sub   a1, a1, a2 *)
  ; RTYPE A2 A1 A2 RISCV_XOR                (* xor   a2, a1, a2 *)
  ; RTYPE A4 A2 A2 RISCV_AND                (* and   a2, a2, a4 *)
  ; RTYPE A1 A2 A1 RISCV_XOR                (* xor   a1, a2, a1 *)
  ; SHIFTIOP (bv.of_Z 31) A1 A1 RISCV_SRAI  (* srai  a1, a1, 31 *)
  ; RTYPE A1 A3 A1 RISCV_OR                 (* or    a1, a3, a1 *)
  ; RTYPE A0 X0 A2 RISCV_SLTU               (* snez  a2, a0 *)
  ; ITYPE (bv.of_Z (-1)) A2 A2 RISCV_ADDI   (* addi  a2, a2, -1 *)
  ; RTYPE A1 A2 A1 RISCV_AND                (* and   a1, a2, a1 *)
  ; RTYPE A0 A1 A0 RISCV_OR                 (* or    a0, a1, a0 *)
  ].

(* All inputs SECRET.  In the real function A2 (= P256_N[u]) is a PUBLIC curve
   constant and only A0/A1 carry secrets; declaring it private too is strictly
   stronger and costs nothing here, since the code is branch-free.  Scratch
   registers A3-A5 are private as usual.  Register-only, so mem_specs is []. *)
Definition check_scalar_reg_specs : list reg_spec :=
  [(A0, Secret); (A1, Secret); (A2, Secret);
   (A3, Secret); (A4, Secret); (A5, Secret)].

(* Base-parametric contract (Σ = ["p"]): arbitrary 4-aligned load address.
   Fuel 24 comfortably exceeds the 16 instruction steps plus the exit step. *)
Definition check_scalar_cfg_contract_param : @CFGVerifierContract ["p" :: ty_xlenbits] :=
  gen_contract_param check_scalar_reg_specs check_scalar_instrs 24.

(* TRUSTED-SURFACE ANCHOR (AnnotInstr migration, PLAN-annotinstr.md).
   The end theorem states noninterferent_strong over `check_scalar_instrs` while the
   EndToEnd bridges now conclude over `strip instrs`.  This is what makes
   those the SAME statement, and it MUST close by `reflexivity` -- if it
   ever needs more, the migration has changed what is being proved and
   must stop.  An auditor checks one thing: that `strip` is a plain
   projection. *)
Lemma strip_id_check_scalar_instrs : strip check_scalar_instrs = check_scalar_instrs.
Proof. reflexivity. Qed.

Lemma valid_check_scalar_cfg_contract_param :
  cfg_vc check_scalar_cfg_contract_param (cfg_instrs check_scalar_cfg_contract_param).
Proof. solve_param_vc. Qed.
```

## case_study/RiscvPmp/CFGVer/Example/BearSSLCheckScalarResult.v (lines 1-72, all)

```coq
(******************************************************************************)
(* Copyright (c) 2020 Steven Keuchel, Dominique Devriese, Sander Huyghebaert  *)
(* All rights reserved.                                                       *)
(*                                                                            *)
(* Redistribution and use in source and binary forms, with or without         *)
(* modification, are permitted provided that the following conditions are     *)
(* met:                                                                       *)
(*                                                                            *)
(* 1. Redistributions of source code must retain the above copyright notice,  *)
(*    this list of conditions and this disclaimer.                            *)
(*                                                                            *)
(* 2. Redistributions in binary form must reproduce the above copyright       *)
(*    notice, this list of conditions and the following disclaimer in the     *)
(*    documentation and/or other materials provided with the distribution.    *)
(*                                                                            *)
(* THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS        *)
(* "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED  *)
(* TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR *)
(* PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR          *)
(* CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL,      *)
(* EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO,        *)
(* PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR         *)
(* PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF     *)
(* LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING       *)
(* NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS         *)
(* SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.               *)
(******************************************************************************)

(* ========================================================================= *)
(* Example/BearSSLCheckScalarResult.v — end-to-end noninterference for the   *)
(* BearSSL P-256 `check_scalar` comparison step.                             *)
(*                                                                           *)
(* TRUSTED STATEMENT SURFACE — see BearSSLMuladdResult.v for the rationale   *)
(* behind the Example/<Prog>Result.v split.                                  *)
(* ========================================================================= *)

From Katamaran Require Import
     RiscvPmp.CFGVer.Example.Prelude
     RiscvPmp.CFGVer.EndToEnd
     RiscvPmp.CFGVer.Example.BearSSLCheckScalar.

(* Bound: 16 instructions * 4 bytes = 64. *)
Lemma check_scalar_noninterferent_param (init_addr : N) :
  fits (init_addr + 4 * N.of_nat (length check_scalar_instrs)) [] ->
  noninterferent_strong init_addr check_scalar_instrs (init_addr + 4 * N.of_nat (length check_scalar_instrs))
    check_scalar_reg_specs (compile (init_addr + 4 * N.of_nat (length check_scalar_instrs)) []).
Proof.
  intros Hbound.
  apply (ni_of_cells (regs' := check_scalar_reg_specs) (cs := []));
    [apply compile_clear; lia | apply compile_in_range; [lia | assumption] | reflexivity | reflexivity |].
  (* The `strip` restatement this proof used to open with is GONE: the
     EndToEnd bridges now conclude over `instrs` itself, not `strip
     instrs`, because cfg_instrs is a `list AST` (PLAN-contract-ast
     Phase 3).  And since 2026-09-23 the annotated list does not enter HERE
     at all: the hint list, the strip equation and the block obligations are
     sealed inside ValidCFGVerifierContract, which `solve_valid` supplies from
     this example's own VC.  No statement in this file names an annotation. *)
  eapply gen_contract_noninterferent_param_simple.
  - apply Prelude.nodup_fixed; reflexivity.
  - exact (fits_nil Hbound).
  - solve_valid valid_check_scalar_cfg_contract_param.
Qed.

(* SANITY CHECK (PLAN-spec-layer D20): the parametric theorem at the
   default load address init_addr = 0. *)
Lemma check_scalar_noninterferent :
  noninterferent_strong init_addr check_scalar_instrs (init_addr + 4 * N.of_nat (length check_scalar_instrs))
    check_scalar_reg_specs (compile (init_addr + 4 * N.of_nat (length check_scalar_instrs)) []).
Proof.
  apply check_scalar_noninterferent_param.
  unfold fits, layout_size, init_addr, lenAddr. cbn. lia.
Qed.
```

## case_study/RiscvPmp/CFGVer/Example/BearSSLMuladd.v (lines 1-157, all)

```coq
(******************************************************************************)
(* Copyright (c) 2020 Steven Keuchel, Dominique Devriese, Sander Huyghebaert  *)
(* All rights reserved.                                                       *)
(*                                                                            *)
(* Redistribution and use in source and binary forms, with or without         *)
(* modification, are permitted provided that the following conditions are     *)
(* met:                                                                       *)
(*                                                                            *)
(* 1. Redistributions of source code must retain the above copyright notice,  *)
(*    this list of conditions and the following disclaimer.                   *)
(*                                                                            *)
(* 2. Redistributions in binary form must reproduce the above copyright       *)
(*    notice, this list of conditions and the following disclaimer in the     *)
(*    documentation and/or other materials provided with the distribution.    *)
(*                                                                            *)
(* THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS        *)
(* "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED  *)
(* TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR *)
(* PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR          *)
(* CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL,      *)
(* EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO,        *)
(* PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR         *)
(* PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF     *)
(* LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING       *)
(* NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS         *)
(* SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.               *)
(******************************************************************************)

(* ========================================================================= *)
(* Example/BearSSLMuladd.v — BearSSL `br_i31_muladd_small`, quotient step.   *)
(*                                                                           *)
(* Target 2 of 3 from the "Breaking Bad" BearSSL disclosure (Schneider et    *)
(* al., ASIA CCS'25, arXiv:2410.13489, appendix A.5.3 / Table 11).           *)
(*                                                                           *)
(* The instruction list and reg spec definitions below are                   *)
(* STATEMENT-RELEVANT: the noninterference theorem in BearSSLMuladdResult.v  *)
(* references them by name.  The contract and valid_* VC proof are not.      *)
(* ========================================================================= *)

From Katamaran Require Import RiscvPmp.CFGVer.Example.Prelude.

(* ------------------------------------------------------------------------ *)
(* ORIGINAL C — BearSSL src/int/i31_muladd.c (commit 79c060e, the revision   *)
(* analysed by the paper).  `br_i31_muladd_small` computes x <- (x*2^31+z)   *)
(* mod m.  It estimates the quotient q with a 64/32 division on the top      *)
(* words and then corrects it.  The correction is the constant-time select   *)
(* below, and it is the part the compiler breaks:                            *)
(*                                                                           *)
(*     g = br_div(a0 >> 1, a1 | (a0 << 31), b0);                             *)
(*     q = MUX(EQ(a0, b0), 0x7FFFFFFF, MUX(EQ(g, 0), 0, g - 1));             *)
(*                                                                           *)
(* with, from src/inner.h:                                                   *)
(*                                                                           *)
(*     static inline uint32_t NOT(uint32_t ctl) { return ctl ^ 1; }          *)
(*     static inline uint32_t MUX(uint32_t ctl, uint32_t x, uint32_t y) {    *)
(*         return y ^ (-ctl & (x ^ y));                                      *)
(*     }                                                                     *)
(*     static inline uint32_t EQ(uint32_t x, uint32_t y) {                   *)
(*         uint32_t q = x ^ y;                                               *)
(*         return NOT((q | -q) >> 31);                                       *)
(*     }                                                                     *)
(*                                                                           *)
(* The paper (A.5.3, Table 11: LLVM 13/14/15, riscv64 and x86-i386,          *)
(* -O1..-Ofast) flags br_i31_muladd_small as a whole.  Its reproducer        *)
(* (godbolt.org/z/qM9KT31vz: x86-i386 clang 13, -O2, q a PARAMETER) is       *)
(* NOT this select but the q*m loop's                                        *)
(*                                                                           *)
(*     tb = MUX(EQ(nxw, mw), tb, GT(nxw, mw));   -> je on secret nxw         *)
(*                                                                           *)
(* (the paper's text names "MUX, EQ, and GT"; only this line uses all        *)
(* three).  The select below is a SEPARATE compiler-induced branch in the    *)
(* same function, found in this project, not in the paper.  We exhibit it    *)
(* on the exact configuration this case study targets --                     *)
(* clang 18.1.3, --target=riscv32 -march=rv32i -mabi=ilp32 -O2:              *)
(*                                                                           *)
(*     muladd_q:                                                             *)
(*         bne   a0, a1, .LBB0_2      <-- BRANCH ON SECRET (a0 == b0)        *)
(*         lui   a0, 524288                                                  *)
(*         addi  a0, a0, -1                                                  *)
(*         ret                                                               *)
(*     .LBB0_2:                                                              *)
(*         snez  a0, a2                                                      *)
(*         ...                                                               *)
(*                                                                           *)
(* so bitmask selects in this function still break on a current LLVM and     *)
(* on 32-bit RISC-V.  That binary is NOT what we verify here: `bne` on a     *)
(* secret is exactly the leak, and the CFG verifier rejects it (see          *)
(* BearSSLMuladdResult.v for the negative result).                           *)
(*                                                                           *)
(* THE CORRECT IMPLEMENTATION verified below applies a fix of OUR choosing   *)
(* (the paper prescribes no source change; its defences are verifying the    *)
(* binary -- what this file does -- or a constant-time compiler): an         *)
(* empty inline-asm optimisation barrier on the mask, which stops LLVM's     *)
(* InstCombine pass from re-forming a `select` out of the bitmask arithmetic *)
(* — while keeping full -O2 optimisation everywhere else:                    *)
(*                                                                           *)
(*     static inline uint32_t opaque(uint32_t v) {                           *)
(*         __asm__ ("" : "+r"(v)); return v;                                 *)
(*     }                                                                     *)
(*     uint32_t muladd_q_fix(uint32_t a0, uint32_t b0, uint32_t g) {         *)
(*         return MUX(opaque(EQ(a0, b0)), 0x7FFFFFFF,                        *)
(*                    MUX(opaque(EQ(g, 0)), 0, g - 1));                      *)
(*     }                                                                     *)
(*                                                                           *)
(* clang 18.1.3 --target=riscv32 -march=rv32i -mabi=ilp32 -O2 emits the      *)
(* 12-instruction branch-free listing transcribed below (the two `#APP` /    *)
(* `#NO_APP` markers of the empty asm block emit no instruction).  Argument  *)
(* registers per the RISC-V calling convention: A0 = a0, A1 = b0, A2 = g;    *)
(* the result is returned in A0.                                             *)
(*                                                                           *)
(* Translated with tools/asm_to_ast.py; each entry carries its source line.  *)
(* The trailing `ret` is deliberately dropped (its target is the symbolic    *)
(* link register), exactly as in Cmovznz4 — the program exits at the        *)
(* fall-through, one past the last real instruction.                        *)
(* ------------------------------------------------------------------------ *)
Definition muladd_q_instrs : list AST :=
  [ RTYPE A1 A0 A0 RISCV_XOR                (* xor   a0, a0, a1 *)
  ; ITYPE (bv.of_Z 1) A0 A0 RISCV_SLTIU     (* seqz  a0, a0 *)
  ; ITYPE (bv.of_Z 1) A2 A1 RISCV_SLTIU     (* seqz  a1, a2 *)
  ; ITYPE (bv.of_Z (-1)) A2 A2 RISCV_ADDI   (* addi  a2, a2, -1 *)
  ; ITYPE (bv.of_Z (-1)) A1 A1 RISCV_ADDI   (* addi  a1, a1, -1 *)
  ; RTYPE A2 A1 A1 RISCV_AND                (* and   a1, a1, a2 *)
  ; RTYPE A0 X0 A0 RISCV_SUB                (* neg   a0, a0 *)
  ; UTYPE (bv.of_Z 524288) A2 RISCV_LUI     (* lui   a2, 524288 *)
  ; ITYPE (bv.of_Z (-1)) A2 A2 RISCV_ADDI   (* addi  a2, a2, -1 *)
  ; RTYPE A2 A1 A2 RISCV_XOR                (* xor   a2, a1, a2 *)
  ; RTYPE A0 A2 A0 RISCV_AND                (* and   a0, a2, a0 *)
  ; RTYPE A1 A0 A0 RISCV_XOR                (* xor   a0, a0, a1 *)
  ].

(* All three inputs are SECRET (is_public = false, no pinned value): a0, b0
   and g range over arbitrary, independent values in the two worlds.  This is
   the strongest statement available here — the theorem says the observable
   trace is identical no matter how the three 31-bit words differ.  The
   program is register-only (no loads/stores at all), so mem_specs is []. *)
Definition muladd_q_reg_specs : list reg_spec :=
  [(A0, Secret); (A1, Secret); (A2, Secret)].

(* Base-parametric contract (Σ = ["p"]): verified for an ARBITRARY 4-aligned
   load address, following the Phase 4.2 pattern used by every other example.
   Fuel 20 comfortably exceeds the 12 instruction steps plus the exit step. *)
Definition muladd_q_cfg_contract_param : @CFGVerifierContract ["p" :: ty_xlenbits] :=
  gen_contract_param muladd_q_reg_specs muladd_q_instrs 20.

(* TRUSTED-SURFACE ANCHOR (AnnotInstr migration, PLAN-annotinstr.md).
   The end theorem states noninterferent_strong over `muladd_q_instrs` while the
   EndToEnd bridges now conclude over `strip instrs`.  This is what makes
   those the SAME statement, and it MUST close by `reflexivity` -- if it
   ever needs more, the migration has changed what is being proved and
   must stop.  An auditor checks one thing: that `strip` is a plain
   projection. *)
Lemma strip_id_muladd_q_instrs : strip muladd_q_instrs = muladd_q_instrs.
Proof. reflexivity. Qed.

Lemma valid_muladd_q_cfg_contract_param :
  cfg_vc muladd_q_cfg_contract_param (cfg_instrs muladd_q_cfg_contract_param).
Proof. solve_param_vc. Qed.
```

## case_study/RiscvPmp/CFGVer/Example/BearSSLMuladdResult.v (lines 1-85, all)

```coq
(******************************************************************************)
(* Copyright (c) 2020 Steven Keuchel, Dominique Devriese, Sander Huyghebaert  *)
(* All rights reserved.                                                       *)
(*                                                                            *)
(* Redistribution and use in source and binary forms, with or without         *)
(* modification, are permitted provided that the following conditions are     *)
(* met:                                                                       *)
(*                                                                            *)
(* 1. Redistributions of source code must retain the above copyright notice,  *)
(*    this list of conditions and the following disclaimer.                   *)
(*                                                                            *)
(* 2. Redistributions in binary form must reproduce the above copyright       *)
(*    notice, this list of conditions and the following disclaimer in the     *)
(*    documentation and/or other materials provided with the distribution.    *)
(*                                                                            *)
(* THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS        *)
(* "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED  *)
(* TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR *)
(* PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR          *)
(* CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL,      *)
(* EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO,        *)
(* PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR         *)
(* PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF     *)
(* LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING       *)
(* NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS         *)
(* SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.               *)
(******************************************************************************)

(* ========================================================================= *)
(* Example/BearSSLMuladdResult.v — end-to-end noninterference for the        *)
(* BearSSL `br_i31_muladd_small` quotient-estimate step.                     *)
(*                                                                           *)
(* TRUSTED STATEMENT SURFACE: what these theorems assert can be audited       *)
(* without reading the verifier or any proof.  The merge gate checks each of  *)
(* them with Print Assumptions; Results.v re-exports them so the gate's       *)
(* single build target still pulls in every result.                          *)
(*                                                                           *)
(* Kept SEPARATE from Example/BearSSLMuladd.v on purpose: requiring EndToEnd  *)
(* (and so Adequacy) here keeps the example itself EndToEnd-free, so the 85 s *)
(* Adequacy->EndToEnd chain builds in parallel with the examples rather than  *)
(* ahead of all of them.                                                     *)
(* ========================================================================= *)

From Katamaran Require Import
     RiscvPmp.CFGVer.Example.Prelude
     RiscvPmp.CFGVer.EndToEnd
     RiscvPmp.CFGVer.Example.BearSSLMuladd.

(* The 12-instruction branch-free RV32I body of BearSSL's quotient-estimate
   step is noninterferent for an ARBITRARY 4-aligned load address, with ALL
   THREE inputs (a0, b0, g) secret: the leakage trace is identical however the
   two worlds' inputs differ.

   Bound: 12 instructions * 4 bytes = 48. *)
Lemma muladd_q_noninterferent_param (init_addr : N) :
  fits (init_addr + 4 * N.of_nat (length muladd_q_instrs)) [] ->
  noninterferent_strong init_addr muladd_q_instrs (init_addr + 4 * N.of_nat (length muladd_q_instrs))
    muladd_q_reg_specs (compile (init_addr + 4 * N.of_nat (length muladd_q_instrs)) []).
Proof.
  intros Hbound.
  apply (ni_of_cells (regs' := muladd_q_reg_specs) (cs := []));
    [apply compile_clear; lia | apply compile_in_range; [lia | assumption] | reflexivity | reflexivity |].
  (* The `strip` restatement this proof used to open with is GONE: the
     EndToEnd bridges now conclude over `instrs` itself, not `strip
     instrs`, because cfg_instrs is a `list AST` (PLAN-contract-ast
     Phase 3).  And since 2026-09-23 the annotated list does not enter HERE
     at all: the hint list, the strip equation and the block obligations are
     sealed inside ValidCFGVerifierContract, which `solve_valid` supplies from
     this example's own VC.  No statement in this file names an annotation. *)
  eapply gen_contract_noninterferent_param_simple.
  - apply Prelude.nodup_fixed; reflexivity.
  - exact (fits_nil Hbound).
  - solve_valid valid_muladd_q_cfg_contract_param.
Qed.

(* Concrete-base corollary at the default init_addr. *)
(* SANITY CHECK (PLAN-spec-layer D20): the parametric theorem at the
   default load address init_addr = 0. *)
Lemma muladd_q_noninterferent :
  noninterferent_strong init_addr muladd_q_instrs (init_addr + 4 * N.of_nat (length muladd_q_instrs))
    muladd_q_reg_specs (compile (init_addr + 4 * N.of_nat (length muladd_q_instrs)) []).
Proof.
  apply muladd_q_noninterferent_param.
  unfold fits, layout_size, init_addr, lenAddr. cbn. lia.
Qed.
```
