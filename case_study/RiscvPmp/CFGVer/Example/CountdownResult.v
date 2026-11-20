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
(* Example/CountdownResult.v — end-to-end noninterference theorem(s) for        *)
(* countdown (backward branch) and countdown_mem.              *)
(*                                                                           *)
(* TRUSTED STATEMENT SURFACE: what these theorems assert can be audited       *)
(* without reading the verifier or any proof.  The merge gate checks each of  *)
(* them with Print Assumptions; Results.v re-exports them so the gate's       *)
(* single build target still pulls in every result.                          *)
(*                                                                           *)
(* Each theorem instantiates a generic bridge from EndToEnd.v with the VC     *)
(* proved in Example/Countdown.v.  This file is deliberately SEPARATE from      *)
(* Example/Countdown.v: requiring EndToEnd (and so Adequacy) here keeps the     *)
(* example itself EndToEnd-free, so the 85 s Adequacy->EndToEnd chain goes on *)
(* building in parallel with the examples instead of ahead of all of them.    *)
(* ========================================================================= *)

From Katamaran Require Import
     RiscvPmp.CFGVer.Example.Prelude
     RiscvPmp.CFGVer.EndToEnd
     RiscvPmp.CFGVer.GenSegment
     RiscvPmp.CFGVer.GenProg
     RiscvPmp.CFGVer.Example.Countdown.

(* The program, named once so the statements below read as text. *)
Definition countdown_instrs : list AST := [ADDI X1 X1 neg_one_12; BNE X1 X0 back_offset].

(* Phase 4.2: countdown verified end-to-end for a UNIVERSAL base address,
   from the single symbolic-base VC valid_countdown_cfg_contract_param --
   confirms the BACKWARD branch (BNE back_offset) case works with the exact
   same offset-agnostic tail as the forward-only programs (cmovznz4/set_X2). *)
Lemma countdown_noninterferent_param (init_addr : N) :
  fits (init_addr + 4 * N.of_nat (length countdown_instrs)) [] ->
  noninterferent_strong init_addr countdown_instrs (init_addr + 4 * N.of_nat (length countdown_instrs))
    [(X1, Known (bv.of_N 2))] (compile (init_addr + 4 * N.of_nat (length countdown_instrs)) []).
Proof.
  intros Hbound.
  set (ι := [env].["p"∷ty_xlenbits ↦ SyncVal (bv.of_N init_addr)] : Valuation ["p"∷ty_xlenbits]).
  apply (ni_of_cells (regs' := map (concretize_reg_q ι) countdown_regs_q) (cs := []));
    [apply compile_clear; lia | apply compile_in_range; [lia | assumption] | reflexivity | reflexivity |].
  (* Since PLAN-cleanup Phase 4: the whole-program bridge
     GenProg.gen_prog_noninterferent (the contract is a gen_prog_contract).
     Its program is the INLINE literal of countdown_cfg_contract_param,
     reflexivity-equal to countdown_instrs above.  The annotated list does
     not enter here: solve_valid supplies ValidCFGVerifierContract from this
     example's own VC. *)
  apply (gen_prog_noninterferent "p" _ countdown_regs_q (asn.formula formula_true) 8 []
           countdown_instrs 5 (asn.formula formula_true) ι init_addr).
  - reflexivity.
  - repeat constructor.
  - apply Prelude.nodup_fixed. reflexivity.
  - intros Σ' H'. iPureIntro. split; exact I.
  - exact I.
  - split; constructor.
  - exact (fits_nil Hbound).
  - solve_valid valid_countdown_cfg_contract_param.
Qed.

(* The concrete result is a corollary of the universal-base theorem above:
   its exit address is the same `init_addr + 8`, so no vm_compute/rewrite is
   needed here at all. *)
(* SANITY CHECK (PLAN-spec-layer D20): the parametric theorem at the
   default load address init_addr = 0. *)
Lemma countdown_noninterferent :
  noninterferent_strong init_addr countdown_instrs (init_addr + 4 * N.of_nat (length countdown_instrs))
    [(X1, Known (bv.of_N 2))] (compile (init_addr + 4 * N.of_nat (length countdown_instrs)) []).
Proof.
  apply countdown_noninterferent_param.
  unfold fits; vm_compute; reflexivity.
Qed.

(* code: init_addr .. init_addr+15 (4 instructions); the counter follows. *)
Definition countdown_mem_data : list region :=
  [ Word (Known (bv.of_N 2)) ].   (* the counter, at init_addr+16 *)
Definition countdown_mem_regs (ia : N) : list reg_spec :=
  [ (X1, Secret);
    (X2, Known (bv.of_N ia)) ].   (* the base, held in X2 *)
Lemma countdown_mem_noninterferent_param (init_addr : N) :
  fits (init_addr + 4 * N.of_nat (length countdown_mem_instrs)) countdown_mem_data ->
  noninterferent_strong init_addr countdown_mem_instrs
    (init_addr + 4 * N.of_nat (length countdown_mem_instrs))
    (countdown_mem_regs init_addr)
    (compile (init_addr + 4 * N.of_nat (length countdown_mem_instrs)) countdown_mem_data).
Proof.
  intros Hfit. unfold fits, layout_size in Hfit. simpl in Hfit.
  set (ι := [env].["p"∷ty_xlenbits ↦ SyncVal (bv.of_N init_addr)] : Valuation ["p"∷ty_xlenbits]).
  apply (ni_of_cells (regs' := map (concretize_reg_q ι) countdown_mem_regs_q)
                     (cs := concretize_data ι (init_addr + 16) countdown_mem_data_q)).
  - apply compile_clear; lia.
  - apply compile_in_range; [lia | unfold fits, layout_size; simpl; lia].
  - reflexivity.
  - apply perm_of_eq. cbn. simpl. solve_cells_eq.
  - (* the counter word is one contiguous DCell at init_addr + 16 *)
    apply (gen_prog_noninterferent "p" _ countdown_mem_regs_q (asn.formula formula_true) 16
             countdown_mem_data_q countdown_mem_instrs 10 (asn.formula formula_true) ι init_addr).
    + reflexivity.
    + repeat constructor.
    + apply Prelude.nodup_fixed. reflexivity.
    + intros Σ' H'. iPureIntro. split; exact I.
    + cbn. repeat split; try reflexivity. unfold maxAddr, minAddr. lia.
    + apply Adequacy.contig_data_layout.
      * cbn. lia.
      * intros i s Hi.
        exact (concretize_data_addrs ι countdown_mem_data_q I (init_addr + 16) i s Hi).
    + cbn. lia.
    + solve_valid valid_countdown_mem_cfg_contract_param.
Qed.

(* SANITY CHECK (PLAN-spec-layer D20): the universal theorem at the
   default load address init_addr = 0 -- its premise is satisfiable there. *)
Lemma countdown_mem_noninterferent :
  noninterferent_strong init_addr countdown_mem_instrs
    (init_addr + 4 * N.of_nat (length countdown_mem_instrs))
    (countdown_mem_regs init_addr)
    (compile (init_addr + 4 * N.of_nat (length countdown_mem_instrs)) countdown_mem_data).
Proof.
  apply countdown_mem_noninterferent_param.
  unfold fits; vm_compute; reflexivity.
Qed.
