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
(* Example/Precompute.v — 32-bit-word analogue of Botan's GHASH::key_schedule*)
(* masking step (src/lib/utils/ghash/ghash.cpp, current CT::Mask-based       *)
(* master), compiled to RV32I by clang -O2 (-march=rv32i -mabi=ilp32).       *)
(*                                                                           *)
(* The instruction list and reg spec definitions below are                   *)
(* STATEMENT-RELEVANT: the noninterference theorems in Results.v reference   *)
(* them by name.  The contract and valid_* VC proofs are not.                *)
(* ========================================================================= *)

From Katamaran Require Import
     RiscvPmp.CFGVer.Example.Prelude
     RiscvPmp.CFGVer.GenSegment.

    (* ------------------------------------------------------------------ *)
    (* 32-bit-word analogue of Botan's GHASH::key_schedule inner masking    *)
    (* step (src/lib/utils/ghash/ghash.cpp lines ~149-152, current master,  *)
    (* commit 77cc8fe6):                                                    *)
    (*   const uint64_t carry = CT::Mask<uint64_t>::expand(H1 & 1)           *)
    (*                            .if_set_return(R);                        *)
    (*   H0 = (H0 >> 1) ^ carry;                                             *)
    (* standalone-compiled by inlining CT::Mask/ct_is_zero/value_barrier     *)
    (* (Botan src/lib/utils/{ct_utils.h,bit_ops.h,value_barrier.h}) into a   *)
    (* `precompute32(H)` function -- see the fix commit 53b0cfde58 ("Add     *)
    (* more value barriers to avoid compiler induced side channels", which  *)
    (* cites this exact case study's arXiv preprint). The real Botan code   *)
    (* operates on uint64_t (H0/H1 register PAIRS), whose "x - 1" needs a    *)
    (* borrow-detecting `sltu` when lowered to RV32I (no carry flag) -- and  *)
    (* that `sltu`'s condition (secret-derived) is a case CFGVer's current   *)
    (* relop/secLeak model cannot yet clear (see project TODO). Scaling H    *)
    (* down to a native uint32_t sidesteps that: `x - 1` is then a single    *)
    (* RV32I subtraction with no borrow-chain comparison at all. Compiled    *)
    (* with clang 15.0.0 (the SAME compiler version that still miscompiles   *)
    (* the old raw-multiply `R * (H1 & 1)` form into a `beqz` branch) at     *)
    (* -O2 -march=rv32i -mabi=ilp32: branch-free AND sltu-free, register-to- *)
    (* register only (A0 = H, also the result; A1/A2 compiler scratch). No   *)
    (* LOAD/STORE at all, so there is no data memory to model. *)
    (* ------------------------------------------------------------------ *)
    Definition precompute_instrs : list AST :=
      [ ITYPE (bv.of_Z 1) A0 A1 RISCV_ANDI      (* andi    a1, a0, 1 *)
      ; ITYPE (bv.of_Z (-1)) A1 A2 RISCV_XORI   (* not     a2, a1 *)
      ; ITYPE (bv.of_Z (-1)) A1 A1 RISCV_ADDI   (* addi    a1, a1, -1 *)
      ; RTYPE A2 A1 A1 RISCV_AND                (* and     a1, a1, a2 *)
      ; SHIFTIOP (bv.of_Z 31) A1 A1 RISCV_SRLI  (* srli    a1, a1, 31 *)
      ; ITYPE (bv.of_Z (-1)) A1 A1 RISCV_ADDI   (* addi    a1, a1, -1 *)
      ; UTYPE (bv.of_Z 921600) A2 RISCV_LUI     (* lui     a2, 921600 *)
      ; RTYPE A2 A1 A1 RISCV_AND                (* and     a1, a1, a2 *)
      ; SHIFTIOP (bv.of_Z 1) A0 A0 RISCV_SRLI   (* srli    a0, a0, 1 *)
      ; RTYPE A0 A1 A0 RISCV_XOR                (* xor     a0, a1, a0 *)
      ].

    (* H (A0) is the secret GHASH key material; A1/A2 (compiler scratch)
       only ever carry values derived from the secret, never addresses
       (there is no memory access anywhere in this program), so all three
       stay private/independent per world. *)
    Definition precompute_reg_specs : list reg_spec :=
      [(A0, Secret); (A1, Secret); (A2, Secret)].

    (* Parametric-base headline (∀ init_addr), same shape as set_X2_to_42_param:
       no memory in this program, so gen_contract_param (not _rel) suffices --
       there is nothing base-relative to concretize.
       Supersedes the removed concrete-base pair precompute_cfg_contract /
       valid_precompute_cfg_contract (see MvSwap.v for the rationale). *)
    Definition precompute_regs_q : list (reg_spec_q ["p"∷ty_xlenbits]) :=
      [(A0, Secret); (A1, Secret); (A2, Secret)].

    (* Since PLAN-cleanup Phase 4: a whole-program gen_prog_contract (base
       variable "p", no data, so doff is unused). *)
    Definition precompute_cfg_contract_param : @CFGVerifierContract ["p"∷ty_xlenbits] :=
      gen_prog_contract "p" _ precompute_regs_q (asn.formula formula_true) 40 []
        precompute_instrs 16 (asn.formula formula_true).

    (* TRUSTED-SURFACE ANCHOR (AnnotInstr migration, PLAN-annotinstr.md).
       The end theorem states noninterferent_strong over `precompute_instrs` while the
       EndToEnd bridges now conclude over `strip instrs`.  This is what makes
       those the SAME statement, and it MUST close by `reflexivity` -- if it
       ever needs more, the migration has changed what is being proved and
       must stop.  An auditor checks one thing: that `strip` is a plain
       projection. *)
    Lemma strip_id_precompute_instrs : strip precompute_instrs = precompute_instrs.
    Proof. reflexivity. Qed.

    Lemma valid_precompute_cfg_contract_param :
      cfg_vc precompute_cfg_contract_param (cfg_instrs precompute_cfg_contract_param).
    Proof. solve_param_vc. Qed.
