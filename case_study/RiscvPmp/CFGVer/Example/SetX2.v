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
(* Example/SetX2.v — set_X2_to_42 and its symbolic-base PoC variant.        *)
(*                                                                           *)
(* The instruction list and reg/mem spec definitions below are               *)
(* STATEMENT-RELEVANT: the noninterference theorems in Results.v reference   *)
(* them by name.  The contracts and valid_* VC proofs are not.               *)
(* ========================================================================= *)

From Katamaran Require Import
     RiscvPmp.CFGVer.Example.Prelude
     RiscvPmp.CFGVer.GenSegment.

    (* ===== Phase 4.2 proof-of-concept — genuine symbolic placement term_var "p" =====
       Unlike the removed gen_contract (GenContract.v, PLAN-cleanup Phase 4;
       it hardwired cfg_placement := term_val (bv.of_N
       init_addr) and Σ := [ctx]), this contract lives at Σ = ["p"∷ty_xlenbits]
       and uses the *term variable* term_var "p" as the base — the only base
       formulation the VC can discharge, because it keeps every bv.of_N applied
       to concrete offsets (a Coq-N base lifted via term_val (bv.of_N n) makes
       vm_compute diverge on bv.of_N of a symbolic N at width 32 — this is why
       a gen_contract-based VC at a *symbolic* base is not an option; the old
       concrete-base-256 VC valid_cmovznz4_cfg_contract_at_start worked only
       because 256 was a literal, and has since been removed as dead).

       Two things a parameterized contract needs that the concrete ones don't:
       (1) a precondition BOUND on the base — `unsigned p + 4·len ≤ 1024` — so
           the instruction-fetch upper bound is dischargeable (this is the
           `(bound)` premise the ∀ init_addr noninterference theorem carries);
       (2) the fetch-bound residuals that `solve_vc` leaves behind for a
           symbolic base (the bare-base offset-0 pc `p`, and the bvadd-wrapped
           `p + c` pc for k>0).  These are now closed uniformly by the separate
           `solve_symbase_fetch` tactic (Contracts.v, the relval_fetch_* lemmas)
           run after `solve_vc` — solve_vc itself stays a general VC solver, so
           every parametric VC in every example is just
           `intros; vm_compute; solve_vc; solve_symbase_fetch`. *)
    Definition set_X2_to_42_regs_q : list (reg_spec_q ["p"∷ty_xlenbits]) :=
      [(X2, Secret)].

    (* Since PLAN-cleanup Phase 4: a whole-program gen_prog_contract (base
       variable "p", no data, so doff is unused). *)
    Definition set_X2_to_42_param : @CFGVerifierContract ["p"∷ty_xlenbits] :=
      gen_prog_contract "p" _ set_X2_to_42_regs_q (asn.formula formula_true) 4 []
        [ADDI X2 X0 (bv.of_N 42)] 3 (asn.formula formula_true).

    Lemma valid_set_X2_to_42_param :
      cfg_vc set_X2_to_42_param (cfg_instrs set_X2_to_42_param).
    Proof. solve_param_vc. Qed.
    (* ===== end Phase 4.2 proof-of-concept ===== *)
