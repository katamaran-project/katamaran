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
(* Example/Aes/InvMixColumns.v — AES InvMixColumns on one 32-bit column, in  *)
(* two versions, as the case study for the early-terminating-multiplier      *)
(* attack of Grossschaedl, Oswald, Page and Tunstall (ICISC 2009, LNCS 5984, *)
(* pp. 176-192, Sect. 3.1 and Algorithm 7).                                  *)
(*                                                                           *)
(*   imc_linux  Linux lib/crypto/aes.c `inv_mix_columns` (master; used by    *)
(*              aes_expandkey_generic on round keys), whose mul_by_x /       *)
(*              mul_by_x2 reduce with a multiply by 0x1b / 0x36 of a value   *)
(*              built from the top bits of each SECRET byte.  The paper's    *)
(*              vulnerable pattern (its Algorithm 4).                        *)
(*   imc_alg7   the same function with every such multiply replaced by the   *)
(*              paper's constant-time Algorithm 7 (low 32 bits only: the     *)
(*              products fit in 32 bits).                                    *)
(*                                                                           *)
(* Sources and listings: inv_mix_columns_{linux,alg7}.{c,s} next to this     *)
(* file, compiled with `clang --target=riscv32 -march=rv32im -mabi=ilp32     *)
(* -O2 -S`, translated by tools/asm_to_ast.py --drop-ret, then mechanically  *)
(* renamed (a0..a7 -> A0..A7, zero -> X0, the script's six-argument `MUL` -> *)
(* `Base.MUL`, the constructor it denotes).  The two C versions agree on     *)
(* every input tested (C-level check, not a proof).                          *)
(*                                                                           *)
(* NOTE on imc_alg7's C source: without the empty-asm value barriers         *)
(* (OPAQUE) clang -O2 folds Algorithm 7 straight back into `x * y` -- the    *)
(* compiled code is then byte-for-byte the vulnerable imc_linux.  With them, *)
(* every multiply is either  mul gamma, c  with gamma's top byte = 0x01, or  *)
(* mul tau, c  with tau a single bit, which is what Algorithm 7 intends.     *)
(*                                                                           *)
(* In THIS leakage model (no event for MUL) both are straight-line ALU code  *)
(* and are expected to verify; the point of the pair is the multiplier-      *)
(* latency model, under which only imc_alg7 should.                          *)
(*                                                                           *)
(* The instruction lists and reg specs are STATEMENT-RELEVANT: the theorems  *)
(* in InvMixColumnsResult.v reference them by name.                          *)
(* ========================================================================= *)

From Katamaran Require Import
     RiscvPmp.CFGVer.Example.Prelude
     RiscvPmp.CFGVer.GenSegment.

(* ---- Linux master inv_mix_columns, 38 instructions, 3 multiplies ------- *)
Definition imc_linux_instrs : list AST :=
  [ SHIFTIOP (bv.of_Z 2) A0 A1 RISCV_SLLI   (* slli	A1, A0, 2 *)
  ; UTYPE (bv.of_Z 1036240) A2 RISCV_LUI   (* lui	A2, 1036240 *)
  ; ITYPE (bv.of_Z (-772)) A2 A2 RISCV_ADDI   (* addi	A2, A2, -772 *)
  ; RTYPE A2 A1 A1 RISCV_AND   (* and	A1, A1, A2 *)
  ; SHIFTIOP (bv.of_Z 7) A0 A2 RISCV_SRLI   (* srli	A2, A0, 7 *)
  ; UTYPE (bv.of_Z 4112) A3 RISCV_LUI   (* lui	A3, 4112 *)
  ; ITYPE (bv.of_Z 257) A3 A3 RISCV_ADDI   (* addi	A3, A3, 257 *)
  ; RTYPE A3 A2 A2 RISCV_AND   (* and	A2, A2, A3 *)
  ; ITYPE (bv.of_Z 54) X0 A4 RISCV_ADDI   (* li	A4, 54 *)
  ; Base.MUL A4 A2 A2 false true true   (* mul	A2, A2, A4 *)
  ; RTYPE A1 A2 A1 RISCV_XOR   (* xor	A1, A2, A1 *)
  ; SHIFTIOP (bv.of_Z 6) A0 A2 RISCV_SRLI   (* srli	A2, A0, 6 *)
  ; RTYPE A3 A2 A2 RISCV_AND   (* and	A2, A2, A3 *)
  ; ITYPE (bv.of_Z 27) X0 A4 RISCV_ADDI   (* li	A4, 27 *)
  ; Base.MUL A4 A2 A2 false true true   (* mul	A2, A2, A4 *)
  ; RTYPE A2 A1 A1 RISCV_XOR   (* xor	A1, A1, A2 *)
  ; SHIFTIOP (bv.of_Z 16) A1 A2 RISCV_SRLI   (* srli	A2, A1, 16 *)
  ; SHIFTIOP (bv.of_Z 16) A1 A5 RISCV_SLLI   (* slli	A5, A1, 16 *)
  ; RTYPE A2 A5 A2 RISCV_OR   (* or	A2, A5, A2 *)
  ; RTYPE A1 A0 A0 RISCV_XOR   (* xor	A0, A0, A1 *)
  ; RTYPE A0 A2 A0 RISCV_XOR   (* xor	A0, A2, A0 *)
  ; SHIFTIOP (bv.of_Z 1) A0 A1 RISCV_SLLI   (* slli	A1, A0, 1 *)
  ; UTYPE (bv.of_Z 1044464) A2 RISCV_LUI   (* lui	A2, 1044464 *)
  ; ITYPE (bv.of_Z (-258)) A2 A2 RISCV_ADDI   (* addi	A2, A2, -258 *)
  ; RTYPE A2 A1 A1 RISCV_AND   (* and	A1, A1, A2 *)
  ; SHIFTIOP (bv.of_Z 7) A0 A2 RISCV_SRLI   (* srli	A2, A0, 7 *)
  ; RTYPE A3 A2 A2 RISCV_AND   (* and	A2, A2, A3 *)
  ; Base.MUL A4 A2 A2 false true true   (* mul	A2, A2, A4 *)
  ; SHIFTIOP (bv.of_Z 16) A0 A3 RISCV_SRLI   (* srli	A3, A0, 16 *)
  ; SHIFTIOP (bv.of_Z 16) A0 A4 RISCV_SLLI   (* slli	A4, A0, 16 *)
  ; RTYPE A3 A4 A3 RISCV_OR   (* or	A3, A4, A3 *)
  ; RTYPE A3 A1 A1 RISCV_XOR   (* xor	A1, A1, A3 *)
  ; RTYPE A2 A1 A1 RISCV_XOR   (* xor	A1, A1, A2 *)
  ; RTYPE A0 A1 A0 RISCV_XOR   (* xor	A0, A1, A0 *)
  ; SHIFTIOP (bv.of_Z 8) A0 A2 RISCV_SRLI   (* srli	A2, A0, 8 *)
  ; SHIFTIOP (bv.of_Z 24) A0 A0 RISCV_SLLI   (* slli	A0, A0, 24 *)
  ; RTYPE A2 A0 A0 RISCV_OR   (* or	A0, A0, A2 *)
  ; RTYPE A1 A0 A0 RISCV_XOR   (* xor	A0, A0, A1 *)
  ].

(* A0: the secret input column (and output).  Everything else is scratch,
   private, and arbitrary on entry. *)
Definition imc_linux_reg_specs : list reg_spec :=
  [(A0, Secret); (A1, Secret); (A2, Secret);
   (A3, Secret); (A4, Secret); (A5, Secret)].

Definition imc_linux_regs_q : list (reg_spec_q ["p"∷ty_xlenbits]) :=
  [(A0, Secret); (A1, Secret); (A2, Secret);
   (A3, Secret); (A4, Secret); (A5, Secret)].

(* Since PLAN-cleanup Phase 4: a whole-program gen_prog_contract (base
   variable "p", no data, so doff is unused). *)
Definition imc_linux_cfg_contract_param : @CFGVerifierContract ["p"∷ty_xlenbits] :=
  gen_prog_contract "p" _ imc_linux_regs_q (asn.formula formula_true)
    (4 * N.of_nat (length imc_linux_instrs)) []
    imc_linux_instrs 44 (asn.formula formula_true).

Lemma valid_imc_linux_cfg_contract_param :
  cfg_vc imc_linux_cfg_contract_param (cfg_instrs imc_linux_cfg_contract_param).
Proof. solve_param_vc. Qed.

(* ---- inv_mix_columns with Algorithm 7 multiplies, 60 instructions ------- *)
Definition imc_alg7_instrs : list AST :=
  [ SHIFTIOP (bv.of_Z 2) A0 A1 RISCV_SLLI   (* slli	A1, A0, 2 *)
  ; UTYPE (bv.of_Z 1036240) A2 RISCV_LUI   (* lui	A2, 1036240 *)
  ; ITYPE (bv.of_Z (-772)) A2 A2 RISCV_ADDI   (* addi	A2, A2, -772 *)
  ; RTYPE A2 A1 A3 RISCV_AND   (* and	A3, A1, A2 *)
  ; SHIFTIOP (bv.of_Z 7) A0 A2 RISCV_SRLI   (* srli	A2, A0, 7 *)
  ; UTYPE (bv.of_Z 16) A1 RISCV_LUI   (* lui	A1, 16 *)
  ; ITYPE (bv.of_Z 257) A1 A1 RISCV_ADDI   (* addi	A1, A1, 257 *)
  ; RTYPE A1 A2 A4 RISCV_AND   (* and	A4, A2, A1 *)
  ; UTYPE (bv.of_Z 4096) A2 RISCV_LUI   (* lui	A2, 4096 *)
  ; RTYPE A2 A4 A4 RISCV_OR   (* or	A4, A4, A2 *)
  ; SHIFTIOP (bv.of_Z 31) A0 A5 RISCV_SRLI   (* srli	A5, A0, 31 *)
  ; ITYPE (bv.of_Z 54) X0 A6 RISCV_ADDI   (* li	A6, 54 *)
  ; Base.MUL A6 A4 A4 false true true   (* mul	A4, A4, A6 *)
  ; Base.MUL A6 A5 A5 false true true   (* mul	A5, A5, A6 *)
  ; SHIFTIOP (bv.of_Z 24) A5 A5 RISCV_SLLI   (* slli	A5, A5, 24 *)
  ; UTYPE (bv.of_Z 827392) A6 RISCV_LUI   (* lui	A6, 827392 *)
  ; RTYPE A6 A5 A5 RISCV_ADD   (* add	A5, A5, A6 *)
  ; RTYPE A5 A4 A4 RISCV_ADD   (* add	A4, A4, A5 *)
  ; RTYPE A3 A4 A3 RISCV_XOR   (* xor	A3, A4, A3 *)
  ; SHIFTIOP (bv.of_Z 6) A0 A4 RISCV_SRLI   (* srli	A4, A0, 6 *)
  ; RTYPE A1 A4 A4 RISCV_AND   (* and	A4, A4, A1 *)
  ; RTYPE A2 A4 A4 RISCV_OR   (* or	A4, A4, A2 *)
  ; SHIFTIOP (bv.of_Z 1) A0 A5 RISCV_SLLI   (* slli	A5, A0, 1 *)
  ; SHIFTIOP (bv.of_Z 31) A5 A5 RISCV_SRLI   (* srli	A5, A5, 31 *)
  ; ITYPE (bv.of_Z 27) X0 A6 RISCV_ADDI   (* li	A6, 27 *)
  ; Base.MUL A6 A4 A4 false true true   (* mul	A4, A4, A6 *)
  ; Base.MUL A6 A5 A5 false true true   (* mul	A5, A5, A6 *)
  ; SHIFTIOP (bv.of_Z 24) A5 A5 RISCV_SLLI   (* slli	A5, A5, 24 *)
  ; UTYPE (bv.of_Z 937984) A7 RISCV_LUI   (* lui	A7, 937984 *)
  ; RTYPE A7 A5 A5 RISCV_ADD   (* add	A5, A5, A7 *)
  ; RTYPE A5 A4 A4 RISCV_ADD   (* add	A4, A4, A5 *)
  ; RTYPE A4 A3 A3 RISCV_XOR   (* xor	A3, A3, A4 *)
  ; SHIFTIOP (bv.of_Z 16) A3 A4 RISCV_SRLI   (* srli	A4, A3, 16 *)
  ; SHIFTIOP (bv.of_Z 16) A3 A5 RISCV_SLLI   (* slli	A5, A3, 16 *)
  ; RTYPE A4 A5 A4 RISCV_OR   (* or	A4, A5, A4 *)
  ; RTYPE A3 A0 A0 RISCV_XOR   (* xor	A0, A0, A3 *)
  ; RTYPE A0 A4 A0 RISCV_XOR   (* xor	A0, A4, A0 *)
  ; SHIFTIOP (bv.of_Z 1) A0 A3 RISCV_SLLI   (* slli	A3, A0, 1 *)
  ; UTYPE (bv.of_Z 1044464) A4 RISCV_LUI   (* lui	A4, 1044464 *)
  ; ITYPE (bv.of_Z (-258)) A4 A4 RISCV_ADDI   (* addi	A4, A4, -258 *)
  ; RTYPE A4 A3 A3 RISCV_AND   (* and	A3, A3, A4 *)
  ; SHIFTIOP (bv.of_Z 7) A0 A4 RISCV_SRLI   (* srli	A4, A0, 7 *)
  ; RTYPE A1 A4 A1 RISCV_AND   (* and	A1, A4, A1 *)
  ; RTYPE A2 A1 A1 RISCV_OR   (* or	A1, A1, A2 *)
  ; SHIFTIOP (bv.of_Z 31) A0 A2 RISCV_SRLI   (* srli	A2, A0, 31 *)
  ; Base.MUL A6 A1 A1 false true true   (* mul	A1, A1, A6 *)
  ; Base.MUL A6 A2 A2 false true true   (* mul	A2, A2, A6 *)
  ; SHIFTIOP (bv.of_Z 24) A2 A2 RISCV_SLLI   (* slli	A2, A2, 24 *)
  ; RTYPE A7 A2 A2 RISCV_ADD   (* add	A2, A2, A7 *)
  ; RTYPE A2 A1 A1 RISCV_ADD   (* add	A1, A1, A2 *)
  ; SHIFTIOP (bv.of_Z 16) A0 A2 RISCV_SRLI   (* srli	A2, A0, 16 *)
  ; SHIFTIOP (bv.of_Z 16) A0 A4 RISCV_SLLI   (* slli	A4, A0, 16 *)
  ; RTYPE A2 A4 A2 RISCV_OR   (* or	A2, A4, A2 *)
  ; RTYPE A3 A2 A2 RISCV_XOR   (* xor	A2, A2, A3 *)
  ; RTYPE A1 A2 A1 RISCV_XOR   (* xor	A1, A2, A1 *)
  ; RTYPE A0 A1 A0 RISCV_XOR   (* xor	A0, A1, A0 *)
  ; SHIFTIOP (bv.of_Z 8) A0 A2 RISCV_SRLI   (* srli	A2, A0, 8 *)
  ; SHIFTIOP (bv.of_Z 24) A0 A0 RISCV_SLLI   (* slli	A0, A0, 24 *)
  ; RTYPE A2 A0 A0 RISCV_OR   (* or	A0, A0, A2 *)
  ; RTYPE A1 A0 A0 RISCV_XOR   (* xor	A0, A0, A1 *)
  ].

Definition imc_alg7_reg_specs : list reg_spec :=
  [(A0, Secret); (A1, Secret); (A2, Secret);
   (A3, Secret); (A4, Secret); (A5, Secret);
   (A6, Secret); (A7, Secret)].

Definition imc_alg7_regs_q : list (reg_spec_q ["p"∷ty_xlenbits]) :=
  [(A0, Secret); (A1, Secret); (A2, Secret);
   (A3, Secret); (A4, Secret); (A5, Secret);
   (A6, Secret); (A7, Secret)].

(* Since PLAN-cleanup Phase 4: a whole-program gen_prog_contract (base
   variable "p", no data, so doff is unused). *)
Definition imc_alg7_cfg_contract_param : @CFGVerifierContract ["p"∷ty_xlenbits] :=
  gen_prog_contract "p" _ imc_alg7_regs_q (asn.formula formula_true)
    (4 * N.of_nat (length imc_alg7_instrs)) []
    imc_alg7_instrs 68 (asn.formula formula_true).

Lemma valid_imc_alg7_cfg_contract_param :
  cfg_vc imc_alg7_cfg_contract_param (cfg_instrs imc_alg7_cfg_contract_param).
Proof. solve_param_vc. Qed.
