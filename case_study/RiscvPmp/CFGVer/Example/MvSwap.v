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
(* Example/MvSwap.v — register-move examples and the 3-register swap.       *)
(*                                                                           *)
(* The instruction list and reg/mem spec definitions below are               *)
(* STATEMENT-RELEVANT: the noninterference theorems in Results.v reference   *)
(* them by name.  The contracts and valid_* VC proofs are not.               *)
(* ========================================================================= *)

From Katamaran Require Import
     RiscvPmp.CFGVer.Example.Prelude
     RiscvPmp.CFGVer.GenSegment.

(* Contract-literal sugar (kept Local: it turns {{ / }} into lexer
   keywords, so it must not leak beyond this file). *)
(* The exit is the fall-through, init_addr + 4·|i| (PLAN-exit-targets.md). *)
Local Notation "'{{' P '}}' i '@cfg[' fl ']'" :=
  (@MkCFGVerifierContract [ctx]
     (term_val ty_xlenbits (bv.of_N init_addr))
     (exit_of_off (term_val ty_xlenbits (bv.of_N init_addr)) (4 * N.of_nat (length i)))
     P%asn i fl asn_no_post)
  (at level 90).
Local Notation "'{{' P '}}' i '@cfg[' fl ']' 'with' logvars" :=
  (@MkCFGVerifierContract logvars
     (term_val ty_xlenbits (bv.of_N init_addr))
     (exit_of_off (term_val ty_xlenbits (bv.of_N init_addr)) (4 * N.of_nat (length i)))
     P%asn i fl asn_no_post)
  (at level 90).

    Definition mv_zero_ex : CFGVerifierContract :=
      {{ asn_init_pc (bv.of_N init_addr) ∗ ∃ "v", X1 ↦ᵣ term_var "v" }}
        [MV X1 X0]
      @cfg[ 3 ].

    Example valid_mv_zero_ex : cfg_vc mv_zero_ex (cfg_instrs mv_zero_ex).
    Proof. vm_compute. solve_vc. Qed.

    Definition mv_same_reg_ex : CFGVerifierContract :=
      {{ asn_init_pc (bv.of_N init_addr) ∗ X1 ↦ᵣ term_var "x" }}
        [MV X1 X1]
      @cfg[ 3 ]
      with ["x" :: ty_xlenbits].

    Example valid_mv_same_reg_ex : cfg_vc mv_same_reg_ex (cfg_instrs mv_same_reg_ex).
    Proof. vm_compute. solve_vc. Qed.

    Definition mv_ex : CFGVerifierContract :=
      {{ asn_init_pc (bv.of_N init_addr) ∗ X1 ↦ᵣ term_var "x" ∗ X2 ↦ᵣ term_var "y" }}
        [MV X1 X2]
      @cfg[ 3 ]
      with ["x" :: ty_xlenbits; "y" :: ty_xlenbits].

    Example valid_mv_ex : cfg_vc mv_ex (cfg_instrs mv_ex).
    Proof. vm_compute. solve_vc. Qed.

    (* Nonzero-start demonstrator for Step 2 (init_addr parameterization):
       a single MV loaded at address 256 (0x100, 4-byte aligned) instead of
       the usual 0. Exercises a fixed nonzero load address (the contract
       builds asn_init_pc (bv.of_N 256)), and the executor's base<=pc load guard
       at a genuinely nonzero base (first fetch index (256-256)/4 = 0).
       The exit is the fall-through, 256 + 4. *)
    Definition mv_nonzero_start_ex : CFGVerifierContract :=
      (* Hand-written since PLAN-cleanup Phase 4 (it was `gen_contract 256
         [(X1, Secret)] [] [MV X1 X0] 3`; the fixed-address generator has no
         newer form and the parametric swap VC below supersedes it). *)
      @MkCFGVerifierContract [ctx]
        (term_val ty_xlenbits (bv.of_N 256%N))
        (exit_of_off (term_val ty_xlenbits (bv.of_N 256%N))
           (4 * N.of_nat (length [MV X1 X0])))
        (asn_init_pc (bv.of_N 256%N) ∗ ∃ "v", X1 ↦ᵣ term_var "v")
        [MV X1 X0] 3 asn_no_post.

    Example valid_mv_nonzero_start_ex : cfg_vc mv_nonzero_start_ex (cfg_instrs mv_nonzero_start_ex).
    Proof. vm_compute. solve_vc. Qed.

    (* ===== Phase 4.2: base-parametric swap VC =====
       This supersedes the old concrete-base contract/VC pair
       (swap_cfg_contract / valid_swap_cfg_contract, removed): the concrete
       result swap_noninterferent is a corollary of the parametric theorem
       at init_addr = 0, so proving the concrete VC separately was dead
       compile time. Same for every other example. *)
    Definition swap_regs_q : list (reg_spec_q ["p"∷ty_xlenbits]) :=
      [(X1, Secret); (X2, Secret); (X3, Secret)].

    (* Since PLAN-cleanup Phase 4: a whole-program gen_prog_contract (base
       variable "p", no data, so doff is unused). *)
    Definition swap_cfg_contract_param : @CFGVerifierContract ["p"∷ty_xlenbits] :=
      gen_prog_contract "p" _ swap_regs_q (asn.formula formula_true) 12 []
        [MV X3 X2; MV X2 X1; MV X1 X3] 5 (asn.formula formula_true).

    Lemma valid_swap_cfg_contract_param :
      cfg_vc swap_cfg_contract_param (cfg_instrs swap_cfg_contract_param).
    Proof. solve_param_vc. Qed.
    (* ===== end Phase 4.2 ===== *)
