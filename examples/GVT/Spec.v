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

From Stdlib Require Import
     ZArith.ZArith
     Strings.String
     Lists.List.
From Equations Require Import
     Equations.
From Katamaran Require Import
     Iris.Instance
     Iris.Base
     Notations
     Bitvector
     Sep.Hoare
     MicroSail.ShallowExecutor
     MicroSail.ShallowSoundness
     MicroSail.SymbolicExecutor
     MicroSail.RefineExecutor
     MicroSail.Soundness
     RiscvPmp.GVT.PmpCheck
     RiscvPmp.GVT.IrisModel
     RiscvPmp.GVT.IrisInstance
     RiscvPmp.GVT.Machine
     RiscvPmp.GVT.Sig
     RiscvPmp.GVT.Logic
     RiscvPmp.GVT.Model
     RiscvPmp.GVT.trace
     RiscvPmp.iostate
     RiscvPmp.GVT.Contracts
     RiscvPmp.GVT.Reification.
From Katamaran Require RiscvPmp.GVT.Model.

From iris.program_logic Require Import total_lifting.

Import RiscvPmpProgram.
Import RiscvPmpProgramLogic.
Import RiscvPmpIrisInstancePredicates.
Import RiscvPmpShallowSoundness.
Import RiscvPmpSymbolicSoundness.
Import ListNotations.

Set Implicit Arguments.
Import ctx.resolution.
Import ctx.notations.
Import env.notations.

Module Assembly.
  (* Instruction synonyms. *)
  Definition ADD (rd rs1 rs2 : RegIdx) : AST :=
    RTYPE rs2 rs1 rd RISCV_ADD.
  Definition SUB (rd rs1 rs2 : RegIdx) : AST :=
    RTYPE rs2 rs1 rd RISCV_SUB.
  Definition BEQ (rs1 rs2 : RegIdx) (imm : bv 13) : AST :=
    BTYPE imm rs2 rs1 RISCV_BEQ.
  Definition BNE (rs1 rs2 : RegIdx) (imm : bv 13) : AST :=
    BTYPE imm rs2 rs1 RISCV_BNE.
  Definition ADDI (rd rs1 : RegIdx) (imm : bv 12) : AST :=
    ITYPE imm rs1 rd RISCV_ADDI.
  Definition JALR (rd rs1 : RegIdx) (imm : bv 12) : AST :=
    RISCV_JALR imm rs1 rd.
  Definition RET : AST :=
    JALR (bv.of_N 0) (bv.of_N 1) bv.zero.
  Definition MV (rd rs1 : RegIdx) : AST :=
    ADDI rd rs1 bv.zero.
  Definition MUL (rd rs1 rs2 : RegIdx) : AST :=
    Base.MUL rs2 rs1 rd false true true.
  Definition MULH (rd rs1 rs2 : RegIdx) : AST :=
    Base.MUL rs2 rs1 rd true true true.
  Definition MULHSU (rd rs1 rs2 : RegIdx) : AST :=
    Base.MUL rs2 rs1 rd true true false.
  Definition MULHU (rd rs1 rs2 : RegIdx) : AST :=
    Base.MUL rs2 rs1 rd true false false.
End Assembly.

Module RiscvPmpBlockVerifSpec.
  Section ContractDefKit.

  Import asn.notations.
  Abbreviation asn_bool t := (asn.formula (formula_bool t)).
  Abbreviation asn_match_option T opt xl alt_inl alt_inr := (asn.match_sum T ty.unit opt xl alt_inl "_" alt_inr).
  Notation "a '↦ₘ' t" := (asn.chunk (chunk_user (@ptstomem bytes_per_word) [a; t])) (at level 70).
  Notation "a '↦ᵣ' t" := (asn.chunk (chunk_user (@ptstomem_readonly bytes_per_word) [a; t])) (at level 70).
  Notation "a '↦ᵢ' t" := (asn.chunk (chunk_user ptstoinstr [a; t])) (at level 70).
  Notation "a <ₜ b" := (term_binop bop.lt a b) (at level 60).
  Notation "a <=ₜ b" := (term_binop bop.le a b) (at level 60).
  Notation "a &&ₜ b" := (term_binop bop.and a b) (at level 80).
  Notation "a ||ₜ b" := (term_binop bop.or a b) (at level 85).
  Abbreviation asn_pmp_entries l := (asn.chunk (chunk_user pmp_entries [l])).
  Abbreviation asn_pmp_addr_access l m := (asn.chunk (chunk_user pmp_addr_access [l; m])).
  Abbreviation asn_pmp_access addr width es m p := (asn.formula (formula_user pmp_access [addr;width;es;m;p])).
  (* The protocol state and its trace invariant belong to the device, not to
     the width of the access that touches it: IrisInstance.v interprets
     [mmio_state _] as [interp_mmio_state_pred] and [mmio_state_trace _] as
     [interp_mmio_trace_state_inv], discarding the index in both cases. So
     these two chunks are pinned to one canonical width here, while
     [mmio_event] keeps the real width (its value argument has type
     [ty.bvec (width * byte)]).

     Indexing them by the access width instead makes [mmio_state 2] and
     [mmio_state 4] distinct chunks denoting the same exclusive resource, so
     a block mixing 2- and 4-byte MMIO accesses cannot be verified: the
     width-2 access finds no chunk and the VC collapses to False. Supplying
     both in a precondition is not a fix either, since that claims the one
     protocol state twice. *)
  Abbreviation asn_mmio_pred bytes := (asn.chunk (chunk_user (mmio_state_trace bytes_per_word) [env])).
  Abbreviation asn_mmio_event bytes a w t s s' :=  (asn.formula (formula_user (mmio_event bytes) [a; w; t; s; s'])).
  Abbreviation asn_mmio_read_valid bytes a s :=  (asn.formula (formula_user (mmio_read_valid bytes) [a; s])).

  Definition term_eqb {Σ} (e1 e2 : Term Σ ty_regno) : Term Σ ty.bool :=
    term_binop (bop.relop bop.eq) e1 e2.

  Local Notation "e1 '=?' e2" := (term_eqb e1 e2).

  Definition z_term {Σ} : Z -> Term Σ ty.int := term_val ty.int.

  Definition sep_contract_logvars (Δ : PCtx) (Σ : LCtx) : LCtx :=
    ctx.map (fun '(x::σ) => x::σ) Δ ▻▻ Σ.

  Definition create_localstore (Δ : PCtx) (Σ : LCtx) : SStore Δ (sep_contract_logvars Δ Σ) :=
    (env.tabulate (fun '(x::σ) xIn =>
                     @term_var
                       (sep_contract_logvars Δ Σ)
                       x
                       σ
                       (ctx.in_cat_left Σ (ctx.in_map (fun '(y::τ) => y::τ) xIn)))).

  Fixpoint asn_exists {Σ} (Γ : NCtx string Ty) : Assertion (Σ ▻▻ Γ) -> Assertion Σ :=
    match Γ return Assertion (Σ ▻▻ Γ) -> Assertion Σ with
    | ctx.nil => fun asn => asn
    | ctx.snoc Γ (x :: τ) =>
      fun asn =>
        @asn_exists Σ Γ (asn.exist x τ asn)
    end.

  Definition asn_with_reg {Σ} (r : Term Σ ty_regno) (asn : Reg ty_xlenbits -> Assertion Σ) (asn_default : Assertion Σ) : Assertion Σ :=
     asn.match_bool (r =? term_val ty_regno (bv.of_N 0)) (asn_default)
    (asn.match_bool (r =? term_val ty_regno (bv.of_N 1)) (asn x1)
    (asn.match_bool (r =? term_val ty_regno (bv.of_N 2)) (asn x2)
    (asn.match_bool (r =? term_val ty_regno (bv.of_N 3)) (asn x3)
    (asn.match_bool (r =? term_val ty_regno (bv.of_N 4)) (asn x4)
    (asn.match_bool (r =? term_val ty_regno (bv.of_N 5)) (asn x5)
    (asn.match_bool (r =? term_val ty_regno (bv.of_N 6)) (asn x6)
    (asn.match_bool (r =? term_val ty_regno (bv.of_N 7)) (asn x7)
    (asn.match_bool (r =? term_val ty_regno (bv.of_N 8)) (asn x8)
    (asn.match_bool (r =? term_val ty_regno (bv.of_N 9)) (asn x9)
    (asn.match_bool (r =? term_val ty_regno (bv.of_N 10)) (asn x10)
    (asn.match_bool (r =? term_val ty_regno (bv.of_N 11)) (asn x11)
    (asn.match_bool (r =? term_val ty_regno (bv.of_N 12)) (asn x12)
    (asn.match_bool (r =? term_val ty_regno (bv.of_N 13)) (asn x13)
    (asn.match_bool (r =? term_val ty_regno (bv.of_N 14)) (asn x14)
    (asn.match_bool (r =? term_val ty_regno (bv.of_N 15)) (asn x15)
    (asn.match_bool (r =? term_val ty_regno (bv.of_N 16)) (asn x16)
    (asn.match_bool (r =? term_val ty_regno (bv.of_N 17)) (asn x17)
    (asn.match_bool (r =? term_val ty_regno (bv.of_N 18)) (asn x18)
    (asn.match_bool (r =? term_val ty_regno (bv.of_N 19)) (asn x19)
    (asn.match_bool (r =? term_val ty_regno (bv.of_N 20)) (asn x20)
    (asn.match_bool (r =? term_val ty_regno (bv.of_N 21)) (asn x21)
    (asn.match_bool (r =? term_val ty_regno (bv.of_N 22)) (asn x22)
    (asn.match_bool (r =? term_val ty_regno (bv.of_N 23)) (asn x23)
    (asn.match_bool (r =? term_val ty_regno (bv.of_N 24)) (asn x24)
    (asn.match_bool (r =? term_val ty_regno (bv.of_N 25)) (asn x25)
    (asn.match_bool (r =? term_val ty_regno (bv.of_N 26)) (asn x26)
    (asn.match_bool (r =? term_val ty_regno (bv.of_N 27)) (asn x27)
    (asn.match_bool (r =? term_val ty_regno (bv.of_N 28)) (asn x28)
    (asn.match_bool (r =? term_val ty_regno (bv.of_N 29)) (asn x29)
    (asn.match_bool (r =? term_val ty_regno (bv.of_N 30)) (asn x30)
    (asn.match_bool (r =? term_val ty_regno (bv.of_N 31)) (asn x31)
     ⊥))))))))))))))))))))))))))))))).

  Definition asn_reg_ptsto {Σ} (r : Term Σ ty_regno) (w : Term Σ ty_word) : Assertion Σ :=
    asn_with_reg r (fun r => asn.chunk (chunk_ptsreg r w)) (w = term_val ty_word bv.zero).

  Local Notation "e1 ',ₜ' e2" := (term_binop bop.pair e1 e2) (at level 100).

  (* TODO: abstract away the concrete type, look into unions for that *)
  (* TODO: length of list should be 16, no duplicates *)
  (* Definition pmp_entries {Σ} : Term Σ (ty.list (ty.prod ty_pmpcfgidx ty_pmpaddridx)) :=
    term_list
      (cons (term_val ty_pmpcfgidx PMP0CFG ,ₜ term_val ty_pmpaddridx PMPADDR0)
            (cons (term_val ty_pmpcfgidx PMP1CFG ,ₜ term_val ty_pmpaddridx PMPADDR1) nil)). *)

  End ContractDefKit.

  Import RiscvPmpSpecification.

  Import asn.notations.
  (* TODO: This notation is already defined with a different meaning in
     asn.notations. Resolve this.
   *)
  (* Notation "a '*↦ₘ[' n ']' xs" := (asn.chunk (chunk_user (@ptstomem n) [a; xs])) (at level 79). *)
  Local Notation "a '↦ₘ[' bytes ']' t" := (asn.chunk (chunk_user (@ptstomem bytes) [a; t])) (at level 70).
  Local Notation "a '↦ᵣ[' bytes ']' t" := (asn.chunk (chunk_user (@ptstomem_readonly bytes) [a; t])) (at level 70).
  #[global] Notation "r '↦ᵣ' val" := (asn_reg_ptsto r val) (at level 70) : asn_scope.
  #[global] Notation "a '↦ₘ' t" := (asn.chunk (chunk_user (@ptstomem bytes_per_word) [a; t])) (at level 70) : asn_scope.
  #[global] Notation "a '↦ᵢ' t" := (asn.chunk (chunk_user (@ptstomem_readonly bytes_per_word) [a; t])) (at level 70) : asn_scope.
  Local Notation "a '↦ᵢ' t" := (asn.chunk (chunk_user ptstoinstr [a; t])) (at level 70).
  Local Notation "a <ₜ b" := (term_binop bop.lt a b) (at level 60).
  Local Notation "a <=ₜ b" := (term_binop bop.le a b) (at level 60).
  Local Notation "a &&ₜ b" := (term_binop bop.and a b) (at level 80).
  Local Notation "a ||ₜ b" := (term_binop bop.or a b) (at level 85).
  Local Notation "x + y" := (term_binop bop.bvadd x y) : exp_scope.
  Local Abbreviation asn_match_option T opt xl alt_inl alt_inr := (asn.match_sum T ty.unit opt xl alt_inl "_" alt_inr).
  Local Abbreviation asn_pmp_entries l := (asn.chunk (chunk_user pmp_entries [l])).
  Local Abbreviation asn_pmp_addr_access l m := (asn.chunk (chunk_user pmp_addr_access [l; m])).
  Local Abbreviation asn_pmp_access addr width es m p := (asn.formula (formula_user pmp_access [addr;width;es;m;p])).
  Local Notation "e1 ',ₜ' e2" := (term_binop bop.pair e1 e2) (at level 100).
  (* TODO: clean up above notations to get rid of the following one *)
  Local Abbreviation asn_cur_privilege val := (asn.chunk (chunk_ptsreg cur_privilege val)).
  Local Abbreviation asn_bool t := (asn.formula (formula_bool t)).
  Local Abbreviation asn_in_mmio n l := (asn.formula (formula_user (in_mmio n) [l])).
  (* Width-independent; see the comment on asn_mmio_pred above. *)
  Local Abbreviation asn_mmio_state_pred bytes s := (asn.chunk (chunk_user (mmio_state bytes_per_word) [s])).
  Local Abbreviation asn_mmio_checked_write bytes a w s s' := (asn.chunk (chunk_user (mmio_state_checked_write bytes) [a; w; s; s'])).
  Local Abbreviation asn_mmio_checked_read bytes a w s s' := (asn.chunk (chunk_user (mmio_state_checked_read bytes) [a; w; s; s'])).

  (* Width-independent; see the comment on asn_mmio_pred above. *)
  Local Abbreviation asn_mmio_trace_pred bytes := (asn.chunk (chunk_user (mmio_state_trace bytes_per_word) [env])).
  Local Abbreviation asn_mmio_read_valid bytes a s :=  (asn.formula (formula_user (mmio_read_valid bytes) [a; s])).
  Local Abbreviation asn_mmio_event bytes a w t s s' :=  (asn.formula (formula_user (mmio_event bytes) [a; w; t; s; s'])).

  Import bv.notations.
  Import RiscvPmpSignature.ContractNotations.

  Definition sep_contract_rX : SepContractFun rX :=
    {{ term_var "rs" ↦ᵣ term_var "w" }}
      fn rX ["rs" :: ty_regno] ty_xlenbits
    {{ "result_rX",
       term_var "result_rX" = term_var "w" ∗
       term_var "rs" ↦ᵣ term_var "w" }}
    with ["w" :: ty_word].

  Definition sep_contract_wX : SepContractFun wX :=
    {{ term_var "rd" ↦ᵣ term_var "w" }}
      fn wX ["rd" :: ty_regno; "v" :: ty_xlenbits] ty.unit
    {{ "result_wX",
       term_var "result_wX" = term_val ty.unit tt ∗
       if: term_eqb (term_var "rd") (term_val ty_regno [bv 0])
       then term_var "rd" ↦ᵣ term_val ty_word bv.zero
       else term_var "rd" ↦ᵣ term_var "v" }}
    with ["w" :: ty_xlenbits].

  Definition sep_contract_fetch_instr : SepContractFun fetch :=
    {{ asn.chunk (chunk_ptsreg pc (term_var "a")) ∗
       term_var "a" ↦ᵢ term_var "i" ∗
       (term_val ty.int (Z.of_N minAddr) <= term_unsigned (term_var "a"))%asn ∗
       (term_binop bop.plus (term_unsigned (term_var "a")) (term_val ty.int (Z.of_nat bytes_per_instr))) <= term_val ty.int (Z.of_N maxAddr) ∗
       asn_cur_privilege (term_val ty_privilege Machine) ∗
       asn_pmp_entries (term_var "entries") ∗
       asn_pmp_access (term_var "a") (term_val ty_word bv_instrsize) (term_var "entries") (term_val ty_privilege Machine) (term_val ty_access_type Execute) }}
      fn fetch [] ty_fetch_result
    {{ "result_fetch",
       asn.chunk (chunk_ptsreg pc (term_var "a")) ∗ term_var "a" ↦ᵢ term_var "i" ∗
       asn.exist "w" _ (
         term_var "result_fetch" = term_union fetch_result KF_Base (term_var "w") ∗
         asn.chunk (chunk_user encodes_instr [term_var "w"; term_var "i"])) ∗
       asn_cur_privilege (term_val ty_privilege Machine) ∗
       asn_pmp_entries (term_var "entries") }}
    with ["a" :: ty_xlenbits; "i" :: ty_ast; "entries" :: ty.list ty_pmpentry].

  Definition sep_contract_checked_mem_read {bytes} {H: restrict_bytes bytes} : SepContractFun (@checked_mem_read bytes H) :=
    (* The RAM bounds only hold in the RAM case: the MMIO window lies below
       RAM (Target.v). *)
    {{ asn.match_bool (term_var "mmio")
       ( asn_in_mmio bytes (term_var "paddr") ∗
         term_binop bop.plus (term_unsigned (term_var "paddr")) (term_val ty.int (Z.of_nat bytes)) < (term_val ty.int (Z.of_N (bv.exp2 xlenbits))) ∗
         asn_mmio_trace_pred bytes ∗
         asn_mmio_state_pred bytes (term_var "s") ∗
         asn_mmio_read_valid bytes (term_var "paddr") (term_var "s")
       )
       ( (term_val ty.int (Z.of_N minAddr) <= term_unsigned (term_var "paddr"))%asn ∗
         term_binop bop.plus (term_unsigned (term_var "paddr")) (term_val ty.int (Z.of_nat bytes)) <= term_val ty.int (Z.of_N maxAddr) ∗
         asn.match_bool (term_var "inv") (term_var "paddr" ↦ᵣ[ bytes ] term_var "w") (term_var "paddr" ↦ₘ[ bytes ] term_var "w")) }}
      fn (@checked_mem_read bytes H) ["t" :: ty_access_type; "paddr" :: ty_xlenbits] (ty_memory_op_result bytes)
    {{ "result_mem_read",
       asn.match_bool (term_var "mmio")
       ( ∃ "s'", ∃ "v", (
         term_var "result_mem_read" = term_union (memory_op_result bytes) KMemValue (term_var "v") ∗
         asn_mmio_event bytes (term_var "paddr") (term_var "v") (term_val ty_ioeventType IORead) (term_var "s") (term_var "s'") ∗
         asn_mmio_state_pred bytes (term_var "s'")))
       (
         term_var "result_mem_read" = term_union (memory_op_result bytes) KMemValue (term_var "w") ∗
         asn.match_bool (term_var "inv") (term_var "paddr" ↦ᵣ[ bytes ] term_var "w") (term_var "paddr" ↦ₘ[ bytes ] term_var "w")) }}
    with ["mmio" :: ty.bool; "inv" :: ty.bool; "w" :: ty_bytes bytes; "s" :: ty_iostate].

  Definition sep_contract_checked_mem_write {bytes} {H: restrict_bytes bytes} : SepContractFun (@checked_mem_write bytes H) :=
    {{ asn.match_bool (term_var "mmio")
       ( asn_in_mmio bytes (term_var "paddr") ∗
         term_var "paddr" != term_val ty_xlenbits mmioShutdownAddr ∗
         term_binop bop.plus (term_unsigned (term_var "paddr")) (term_val ty.int (Z.of_nat bytes)) < (term_val ty.int (Z.of_N (bv.exp2 xlenbits))) ∗
         (asn_mmio_trace_pred bytes) ∗
         (asn_mmio_state_pred bytes (term_var "s")) ∗
         (asn_mmio_event bytes (term_var "paddr") (term_var "data") (term_val ty_ioeventType IOWrite) (term_var "s") (term_var "s'")))
       ( ∃ "w", term_var "paddr" ↦ₘ[ bytes ] term_var "w" ∗
         (term_val ty.int (Z.of_N minAddr) <= term_unsigned (term_var "paddr"))%asn ∗
         (term_binop bop.plus (term_unsigned (term_var "paddr")) (term_val ty.int (Z.of_nat bytes))) <= term_val ty.int (Z.of_N maxAddr)) }}
      fn (@checked_mem_write bytes H) ["paddr" :: ty_xlenbits; "data" :: ty_bytes bytes] (ty_memory_op_result 1)
    {{ "result_checked_mem_write",
       term_var "result_checked_mem_write" = term_union (memory_op_result 1) KMemValue (term_val ty_byte [bv 1]) ∗
       asn.match_bool (term_var "mmio")
         (asn_mmio_state_pred bytes (term_var "s'"))
         (term_var "paddr" ↦ₘ[ bytes ] term_var "data") }}
    with ["mmio" :: ty.bool; "s" :: (ty_iostate); "s'" :: (ty_iostate)].

  Definition sep_contract_pmpCheck {bytes : nat} {H : restrict_bytes bytes} : SepContractFun (@pmpCheck bytes H) :=
    {{ asn_pmp_entries (term_var "entries")
       ∗ term_var "priv" = term_val ty_privilege Machine
                             ∗ asn_pmp_access (term_var "addr") (term_get_slice_int (term_val ty.int (Z.of_nat bytes))) (term_var "entries") (term_var "priv") (term_var "acc") }}
      fn (@pmpCheck bytes H) ["addr" :: ty_xlenbits; "acc" :: ty_access_type; "priv" :: ty_privilege] (ty.option ty_exception_type)
    {{ "result_pmpCheck",
       term_var "result_pmpCheck" = term_inr (term_val ty.unit tt)
       ∗ asn_pmp_entries (term_var "entries") }}
    with ["entries" :: ty.list ty_pmpentry].

  (* The chain of pmpCheck (Machine.v), for the block verifier: if the access
     is allowed by entries i..15 with lower bound prev_pmpaddr, then
     pmpCheckFrom{i} answers true. This is the converse of the contracts in
     Contracts.v, which say that an answer true means the access is allowed. *)
  Definition sep_contract_pmpCheckFrom0 : SepContractFun pmpCheckFrom0 :=
    {{ asn.chunk (chunk_ptsreg pmp0cfg (term_var "cfg0")) ∗ asn.chunk (chunk_ptsreg pmpaddr0 (term_var "addr0")) ∗
       asn.chunk (chunk_ptsreg pmp1cfg (term_var "cfg1")) ∗ asn.chunk (chunk_ptsreg pmpaddr1 (term_var "addr1")) ∗
       asn.chunk (chunk_ptsreg pmp2cfg (term_var "cfg2")) ∗ asn.chunk (chunk_ptsreg pmpaddr2 (term_var "addr2")) ∗
       asn.chunk (chunk_ptsreg pmp3cfg (term_var "cfg3")) ∗ asn.chunk (chunk_ptsreg pmpaddr3 (term_var "addr3")) ∗
       asn.chunk (chunk_ptsreg pmp4cfg (term_var "cfg4")) ∗ asn.chunk (chunk_ptsreg pmpaddr4 (term_var "addr4")) ∗
       asn.chunk (chunk_ptsreg pmp5cfg (term_var "cfg5")) ∗ asn.chunk (chunk_ptsreg pmpaddr5 (term_var "addr5")) ∗
       asn.chunk (chunk_ptsreg pmp6cfg (term_var "cfg6")) ∗ asn.chunk (chunk_ptsreg pmpaddr6 (term_var "addr6")) ∗
       asn.chunk (chunk_ptsreg pmp7cfg (term_var "cfg7")) ∗ asn.chunk (chunk_ptsreg pmpaddr7 (term_var "addr7")) ∗
       asn.chunk (chunk_ptsreg pmp8cfg (term_var "cfg8")) ∗ asn.chunk (chunk_ptsreg pmpaddr8 (term_var "addr8")) ∗
       asn.chunk (chunk_ptsreg pmp9cfg (term_var "cfg9")) ∗ asn.chunk (chunk_ptsreg pmpaddr9 (term_var "addr9")) ∗
       asn.chunk (chunk_ptsreg pmp10cfg (term_var "cfg10")) ∗ asn.chunk (chunk_ptsreg pmpaddr10 (term_var "addr10")) ∗
       asn.chunk (chunk_ptsreg pmp11cfg (term_var "cfg11")) ∗ asn.chunk (chunk_ptsreg pmpaddr11 (term_var "addr11")) ∗
       asn.chunk (chunk_ptsreg pmp12cfg (term_var "cfg12")) ∗ asn.chunk (chunk_ptsreg pmpaddr12 (term_var "addr12")) ∗
       asn.chunk (chunk_ptsreg pmp13cfg (term_var "cfg13")) ∗ asn.chunk (chunk_ptsreg pmpaddr13 (term_var "addr13")) ∗
       asn.chunk (chunk_ptsreg pmp14cfg (term_var "cfg14")) ∗ asn.chunk (chunk_ptsreg pmpaddr14 (term_var "addr14")) ∗
       asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "priv" = term_val ty_privilege Machine ∗
       asn.formula (formula_user gen_pmp_access
                      [term_var "addr"; term_var "width"; term_var "prev_pmpaddr";
                       term_list [(term_var "cfg0" ,ₜ term_var "addr0"); (term_var "cfg1" ,ₜ term_var "addr1"); (term_var "cfg2" ,ₜ term_var "addr2"); (term_var "cfg3" ,ₜ term_var "addr3"); (term_var "cfg4" ,ₜ term_var "addr4"); (term_var "cfg5" ,ₜ term_var "addr5"); (term_var "cfg6" ,ₜ term_var "addr6"); (term_var "cfg7" ,ₜ term_var "addr7"); (term_var "cfg8" ,ₜ term_var "addr8"); (term_var "cfg9" ,ₜ term_var "addr9"); (term_var "cfg10" ,ₜ term_var "addr10"); (term_var "cfg11" ,ₜ term_var "addr11"); (term_var "cfg12" ,ₜ term_var "addr12"); (term_var "cfg13" ,ₜ term_var "addr13"); (term_var "cfg14" ,ₜ term_var "addr14"); (term_var "cfg15" ,ₜ term_var "addr15")]%list;
                       term_var "priv"; term_var "acc"]) }}
      fn pmpCheckFrom0 ["addr" :: ty_xlenbits; "width" :: ty_xlenbits; "acc" :: ty_access_type; "priv" :: ty_privilege; "prev_pmpaddr" :: ty_xlenbits] ty.bool
    {{ "result_pmpCheckFrom0",
       asn.chunk (chunk_ptsreg pmp0cfg (term_var "cfg0")) ∗ asn.chunk (chunk_ptsreg pmpaddr0 (term_var "addr0")) ∗
       asn.chunk (chunk_ptsreg pmp1cfg (term_var "cfg1")) ∗ asn.chunk (chunk_ptsreg pmpaddr1 (term_var "addr1")) ∗
       asn.chunk (chunk_ptsreg pmp2cfg (term_var "cfg2")) ∗ asn.chunk (chunk_ptsreg pmpaddr2 (term_var "addr2")) ∗
       asn.chunk (chunk_ptsreg pmp3cfg (term_var "cfg3")) ∗ asn.chunk (chunk_ptsreg pmpaddr3 (term_var "addr3")) ∗
       asn.chunk (chunk_ptsreg pmp4cfg (term_var "cfg4")) ∗ asn.chunk (chunk_ptsreg pmpaddr4 (term_var "addr4")) ∗
       asn.chunk (chunk_ptsreg pmp5cfg (term_var "cfg5")) ∗ asn.chunk (chunk_ptsreg pmpaddr5 (term_var "addr5")) ∗
       asn.chunk (chunk_ptsreg pmp6cfg (term_var "cfg6")) ∗ asn.chunk (chunk_ptsreg pmpaddr6 (term_var "addr6")) ∗
       asn.chunk (chunk_ptsreg pmp7cfg (term_var "cfg7")) ∗ asn.chunk (chunk_ptsreg pmpaddr7 (term_var "addr7")) ∗
       asn.chunk (chunk_ptsreg pmp8cfg (term_var "cfg8")) ∗ asn.chunk (chunk_ptsreg pmpaddr8 (term_var "addr8")) ∗
       asn.chunk (chunk_ptsreg pmp9cfg (term_var "cfg9")) ∗ asn.chunk (chunk_ptsreg pmpaddr9 (term_var "addr9")) ∗
       asn.chunk (chunk_ptsreg pmp10cfg (term_var "cfg10")) ∗ asn.chunk (chunk_ptsreg pmpaddr10 (term_var "addr10")) ∗
       asn.chunk (chunk_ptsreg pmp11cfg (term_var "cfg11")) ∗ asn.chunk (chunk_ptsreg pmpaddr11 (term_var "addr11")) ∗
       asn.chunk (chunk_ptsreg pmp12cfg (term_var "cfg12")) ∗ asn.chunk (chunk_ptsreg pmpaddr12 (term_var "addr12")) ∗
       asn.chunk (chunk_ptsreg pmp13cfg (term_var "cfg13")) ∗ asn.chunk (chunk_ptsreg pmpaddr13 (term_var "addr13")) ∗
       asn.chunk (chunk_ptsreg pmp14cfg (term_var "cfg14")) ∗ asn.chunk (chunk_ptsreg pmpaddr14 (term_var "addr14")) ∗
       asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "result_pmpCheckFrom0" = term_val ty.bool true }}
    with ["cfg0" :: ty_pmpcfg_ent; "addr0" :: ty_xlenbits; "cfg1" :: ty_pmpcfg_ent; "addr1" :: ty_xlenbits; "cfg2" :: ty_pmpcfg_ent; "addr2" :: ty_xlenbits; "cfg3" :: ty_pmpcfg_ent; "addr3" :: ty_xlenbits; "cfg4" :: ty_pmpcfg_ent; "addr4" :: ty_xlenbits; "cfg5" :: ty_pmpcfg_ent; "addr5" :: ty_xlenbits; "cfg6" :: ty_pmpcfg_ent; "addr6" :: ty_xlenbits; "cfg7" :: ty_pmpcfg_ent; "addr7" :: ty_xlenbits; "cfg8" :: ty_pmpcfg_ent; "addr8" :: ty_xlenbits; "cfg9" :: ty_pmpcfg_ent; "addr9" :: ty_xlenbits; "cfg10" :: ty_pmpcfg_ent; "addr10" :: ty_xlenbits; "cfg11" :: ty_pmpcfg_ent; "addr11" :: ty_xlenbits; "cfg12" :: ty_pmpcfg_ent; "addr12" :: ty_xlenbits; "cfg13" :: ty_pmpcfg_ent; "addr13" :: ty_xlenbits; "cfg14" :: ty_pmpcfg_ent; "addr14" :: ty_xlenbits; "cfg15" :: ty_pmpcfg_ent; "addr15" :: ty_xlenbits].

  Definition sep_contract_pmpCheckFrom1 : SepContractFun pmpCheckFrom1 :=
    {{ asn.chunk (chunk_ptsreg pmp1cfg (term_var "cfg1")) ∗ asn.chunk (chunk_ptsreg pmpaddr1 (term_var "addr1")) ∗
       asn.chunk (chunk_ptsreg pmp2cfg (term_var "cfg2")) ∗ asn.chunk (chunk_ptsreg pmpaddr2 (term_var "addr2")) ∗
       asn.chunk (chunk_ptsreg pmp3cfg (term_var "cfg3")) ∗ asn.chunk (chunk_ptsreg pmpaddr3 (term_var "addr3")) ∗
       asn.chunk (chunk_ptsreg pmp4cfg (term_var "cfg4")) ∗ asn.chunk (chunk_ptsreg pmpaddr4 (term_var "addr4")) ∗
       asn.chunk (chunk_ptsreg pmp5cfg (term_var "cfg5")) ∗ asn.chunk (chunk_ptsreg pmpaddr5 (term_var "addr5")) ∗
       asn.chunk (chunk_ptsreg pmp6cfg (term_var "cfg6")) ∗ asn.chunk (chunk_ptsreg pmpaddr6 (term_var "addr6")) ∗
       asn.chunk (chunk_ptsreg pmp7cfg (term_var "cfg7")) ∗ asn.chunk (chunk_ptsreg pmpaddr7 (term_var "addr7")) ∗
       asn.chunk (chunk_ptsreg pmp8cfg (term_var "cfg8")) ∗ asn.chunk (chunk_ptsreg pmpaddr8 (term_var "addr8")) ∗
       asn.chunk (chunk_ptsreg pmp9cfg (term_var "cfg9")) ∗ asn.chunk (chunk_ptsreg pmpaddr9 (term_var "addr9")) ∗
       asn.chunk (chunk_ptsreg pmp10cfg (term_var "cfg10")) ∗ asn.chunk (chunk_ptsreg pmpaddr10 (term_var "addr10")) ∗
       asn.chunk (chunk_ptsreg pmp11cfg (term_var "cfg11")) ∗ asn.chunk (chunk_ptsreg pmpaddr11 (term_var "addr11")) ∗
       asn.chunk (chunk_ptsreg pmp12cfg (term_var "cfg12")) ∗ asn.chunk (chunk_ptsreg pmpaddr12 (term_var "addr12")) ∗
       asn.chunk (chunk_ptsreg pmp13cfg (term_var "cfg13")) ∗ asn.chunk (chunk_ptsreg pmpaddr13 (term_var "addr13")) ∗
       asn.chunk (chunk_ptsreg pmp14cfg (term_var "cfg14")) ∗ asn.chunk (chunk_ptsreg pmpaddr14 (term_var "addr14")) ∗
       asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "priv" = term_val ty_privilege Machine ∗
       asn.formula (formula_user gen_pmp_access
                      [term_var "addr"; term_var "width"; term_var "prev_pmpaddr";
                       term_list [(term_var "cfg1" ,ₜ term_var "addr1"); (term_var "cfg2" ,ₜ term_var "addr2"); (term_var "cfg3" ,ₜ term_var "addr3"); (term_var "cfg4" ,ₜ term_var "addr4"); (term_var "cfg5" ,ₜ term_var "addr5"); (term_var "cfg6" ,ₜ term_var "addr6"); (term_var "cfg7" ,ₜ term_var "addr7"); (term_var "cfg8" ,ₜ term_var "addr8"); (term_var "cfg9" ,ₜ term_var "addr9"); (term_var "cfg10" ,ₜ term_var "addr10"); (term_var "cfg11" ,ₜ term_var "addr11"); (term_var "cfg12" ,ₜ term_var "addr12"); (term_var "cfg13" ,ₜ term_var "addr13"); (term_var "cfg14" ,ₜ term_var "addr14"); (term_var "cfg15" ,ₜ term_var "addr15")]%list;
                       term_var "priv"; term_var "acc"]) }}
      fn pmpCheckFrom1 ["addr" :: ty_xlenbits; "width" :: ty_xlenbits; "acc" :: ty_access_type; "priv" :: ty_privilege; "prev_pmpaddr" :: ty_xlenbits] ty.bool
    {{ "result_pmpCheckFrom1",
       asn.chunk (chunk_ptsreg pmp1cfg (term_var "cfg1")) ∗ asn.chunk (chunk_ptsreg pmpaddr1 (term_var "addr1")) ∗
       asn.chunk (chunk_ptsreg pmp2cfg (term_var "cfg2")) ∗ asn.chunk (chunk_ptsreg pmpaddr2 (term_var "addr2")) ∗
       asn.chunk (chunk_ptsreg pmp3cfg (term_var "cfg3")) ∗ asn.chunk (chunk_ptsreg pmpaddr3 (term_var "addr3")) ∗
       asn.chunk (chunk_ptsreg pmp4cfg (term_var "cfg4")) ∗ asn.chunk (chunk_ptsreg pmpaddr4 (term_var "addr4")) ∗
       asn.chunk (chunk_ptsreg pmp5cfg (term_var "cfg5")) ∗ asn.chunk (chunk_ptsreg pmpaddr5 (term_var "addr5")) ∗
       asn.chunk (chunk_ptsreg pmp6cfg (term_var "cfg6")) ∗ asn.chunk (chunk_ptsreg pmpaddr6 (term_var "addr6")) ∗
       asn.chunk (chunk_ptsreg pmp7cfg (term_var "cfg7")) ∗ asn.chunk (chunk_ptsreg pmpaddr7 (term_var "addr7")) ∗
       asn.chunk (chunk_ptsreg pmp8cfg (term_var "cfg8")) ∗ asn.chunk (chunk_ptsreg pmpaddr8 (term_var "addr8")) ∗
       asn.chunk (chunk_ptsreg pmp9cfg (term_var "cfg9")) ∗ asn.chunk (chunk_ptsreg pmpaddr9 (term_var "addr9")) ∗
       asn.chunk (chunk_ptsreg pmp10cfg (term_var "cfg10")) ∗ asn.chunk (chunk_ptsreg pmpaddr10 (term_var "addr10")) ∗
       asn.chunk (chunk_ptsreg pmp11cfg (term_var "cfg11")) ∗ asn.chunk (chunk_ptsreg pmpaddr11 (term_var "addr11")) ∗
       asn.chunk (chunk_ptsreg pmp12cfg (term_var "cfg12")) ∗ asn.chunk (chunk_ptsreg pmpaddr12 (term_var "addr12")) ∗
       asn.chunk (chunk_ptsreg pmp13cfg (term_var "cfg13")) ∗ asn.chunk (chunk_ptsreg pmpaddr13 (term_var "addr13")) ∗
       asn.chunk (chunk_ptsreg pmp14cfg (term_var "cfg14")) ∗ asn.chunk (chunk_ptsreg pmpaddr14 (term_var "addr14")) ∗
       asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "result_pmpCheckFrom1" = term_val ty.bool true }}
    with ["cfg1" :: ty_pmpcfg_ent; "addr1" :: ty_xlenbits; "cfg2" :: ty_pmpcfg_ent; "addr2" :: ty_xlenbits; "cfg3" :: ty_pmpcfg_ent; "addr3" :: ty_xlenbits; "cfg4" :: ty_pmpcfg_ent; "addr4" :: ty_xlenbits; "cfg5" :: ty_pmpcfg_ent; "addr5" :: ty_xlenbits; "cfg6" :: ty_pmpcfg_ent; "addr6" :: ty_xlenbits; "cfg7" :: ty_pmpcfg_ent; "addr7" :: ty_xlenbits; "cfg8" :: ty_pmpcfg_ent; "addr8" :: ty_xlenbits; "cfg9" :: ty_pmpcfg_ent; "addr9" :: ty_xlenbits; "cfg10" :: ty_pmpcfg_ent; "addr10" :: ty_xlenbits; "cfg11" :: ty_pmpcfg_ent; "addr11" :: ty_xlenbits; "cfg12" :: ty_pmpcfg_ent; "addr12" :: ty_xlenbits; "cfg13" :: ty_pmpcfg_ent; "addr13" :: ty_xlenbits; "cfg14" :: ty_pmpcfg_ent; "addr14" :: ty_xlenbits; "cfg15" :: ty_pmpcfg_ent; "addr15" :: ty_xlenbits].

  Definition sep_contract_pmpCheckFrom2 : SepContractFun pmpCheckFrom2 :=
    {{ asn.chunk (chunk_ptsreg pmp2cfg (term_var "cfg2")) ∗ asn.chunk (chunk_ptsreg pmpaddr2 (term_var "addr2")) ∗
       asn.chunk (chunk_ptsreg pmp3cfg (term_var "cfg3")) ∗ asn.chunk (chunk_ptsreg pmpaddr3 (term_var "addr3")) ∗
       asn.chunk (chunk_ptsreg pmp4cfg (term_var "cfg4")) ∗ asn.chunk (chunk_ptsreg pmpaddr4 (term_var "addr4")) ∗
       asn.chunk (chunk_ptsreg pmp5cfg (term_var "cfg5")) ∗ asn.chunk (chunk_ptsreg pmpaddr5 (term_var "addr5")) ∗
       asn.chunk (chunk_ptsreg pmp6cfg (term_var "cfg6")) ∗ asn.chunk (chunk_ptsreg pmpaddr6 (term_var "addr6")) ∗
       asn.chunk (chunk_ptsreg pmp7cfg (term_var "cfg7")) ∗ asn.chunk (chunk_ptsreg pmpaddr7 (term_var "addr7")) ∗
       asn.chunk (chunk_ptsreg pmp8cfg (term_var "cfg8")) ∗ asn.chunk (chunk_ptsreg pmpaddr8 (term_var "addr8")) ∗
       asn.chunk (chunk_ptsreg pmp9cfg (term_var "cfg9")) ∗ asn.chunk (chunk_ptsreg pmpaddr9 (term_var "addr9")) ∗
       asn.chunk (chunk_ptsreg pmp10cfg (term_var "cfg10")) ∗ asn.chunk (chunk_ptsreg pmpaddr10 (term_var "addr10")) ∗
       asn.chunk (chunk_ptsreg pmp11cfg (term_var "cfg11")) ∗ asn.chunk (chunk_ptsreg pmpaddr11 (term_var "addr11")) ∗
       asn.chunk (chunk_ptsreg pmp12cfg (term_var "cfg12")) ∗ asn.chunk (chunk_ptsreg pmpaddr12 (term_var "addr12")) ∗
       asn.chunk (chunk_ptsreg pmp13cfg (term_var "cfg13")) ∗ asn.chunk (chunk_ptsreg pmpaddr13 (term_var "addr13")) ∗
       asn.chunk (chunk_ptsreg pmp14cfg (term_var "cfg14")) ∗ asn.chunk (chunk_ptsreg pmpaddr14 (term_var "addr14")) ∗
       asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "priv" = term_val ty_privilege Machine ∗
       asn.formula (formula_user gen_pmp_access
                      [term_var "addr"; term_var "width"; term_var "prev_pmpaddr";
                       term_list [(term_var "cfg2" ,ₜ term_var "addr2"); (term_var "cfg3" ,ₜ term_var "addr3"); (term_var "cfg4" ,ₜ term_var "addr4"); (term_var "cfg5" ,ₜ term_var "addr5"); (term_var "cfg6" ,ₜ term_var "addr6"); (term_var "cfg7" ,ₜ term_var "addr7"); (term_var "cfg8" ,ₜ term_var "addr8"); (term_var "cfg9" ,ₜ term_var "addr9"); (term_var "cfg10" ,ₜ term_var "addr10"); (term_var "cfg11" ,ₜ term_var "addr11"); (term_var "cfg12" ,ₜ term_var "addr12"); (term_var "cfg13" ,ₜ term_var "addr13"); (term_var "cfg14" ,ₜ term_var "addr14"); (term_var "cfg15" ,ₜ term_var "addr15")]%list;
                       term_var "priv"; term_var "acc"]) }}
      fn pmpCheckFrom2 ["addr" :: ty_xlenbits; "width" :: ty_xlenbits; "acc" :: ty_access_type; "priv" :: ty_privilege; "prev_pmpaddr" :: ty_xlenbits] ty.bool
    {{ "result_pmpCheckFrom2",
       asn.chunk (chunk_ptsreg pmp2cfg (term_var "cfg2")) ∗ asn.chunk (chunk_ptsreg pmpaddr2 (term_var "addr2")) ∗
       asn.chunk (chunk_ptsreg pmp3cfg (term_var "cfg3")) ∗ asn.chunk (chunk_ptsreg pmpaddr3 (term_var "addr3")) ∗
       asn.chunk (chunk_ptsreg pmp4cfg (term_var "cfg4")) ∗ asn.chunk (chunk_ptsreg pmpaddr4 (term_var "addr4")) ∗
       asn.chunk (chunk_ptsreg pmp5cfg (term_var "cfg5")) ∗ asn.chunk (chunk_ptsreg pmpaddr5 (term_var "addr5")) ∗
       asn.chunk (chunk_ptsreg pmp6cfg (term_var "cfg6")) ∗ asn.chunk (chunk_ptsreg pmpaddr6 (term_var "addr6")) ∗
       asn.chunk (chunk_ptsreg pmp7cfg (term_var "cfg7")) ∗ asn.chunk (chunk_ptsreg pmpaddr7 (term_var "addr7")) ∗
       asn.chunk (chunk_ptsreg pmp8cfg (term_var "cfg8")) ∗ asn.chunk (chunk_ptsreg pmpaddr8 (term_var "addr8")) ∗
       asn.chunk (chunk_ptsreg pmp9cfg (term_var "cfg9")) ∗ asn.chunk (chunk_ptsreg pmpaddr9 (term_var "addr9")) ∗
       asn.chunk (chunk_ptsreg pmp10cfg (term_var "cfg10")) ∗ asn.chunk (chunk_ptsreg pmpaddr10 (term_var "addr10")) ∗
       asn.chunk (chunk_ptsreg pmp11cfg (term_var "cfg11")) ∗ asn.chunk (chunk_ptsreg pmpaddr11 (term_var "addr11")) ∗
       asn.chunk (chunk_ptsreg pmp12cfg (term_var "cfg12")) ∗ asn.chunk (chunk_ptsreg pmpaddr12 (term_var "addr12")) ∗
       asn.chunk (chunk_ptsreg pmp13cfg (term_var "cfg13")) ∗ asn.chunk (chunk_ptsreg pmpaddr13 (term_var "addr13")) ∗
       asn.chunk (chunk_ptsreg pmp14cfg (term_var "cfg14")) ∗ asn.chunk (chunk_ptsreg pmpaddr14 (term_var "addr14")) ∗
       asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "result_pmpCheckFrom2" = term_val ty.bool true }}
    with ["cfg2" :: ty_pmpcfg_ent; "addr2" :: ty_xlenbits; "cfg3" :: ty_pmpcfg_ent; "addr3" :: ty_xlenbits; "cfg4" :: ty_pmpcfg_ent; "addr4" :: ty_xlenbits; "cfg5" :: ty_pmpcfg_ent; "addr5" :: ty_xlenbits; "cfg6" :: ty_pmpcfg_ent; "addr6" :: ty_xlenbits; "cfg7" :: ty_pmpcfg_ent; "addr7" :: ty_xlenbits; "cfg8" :: ty_pmpcfg_ent; "addr8" :: ty_xlenbits; "cfg9" :: ty_pmpcfg_ent; "addr9" :: ty_xlenbits; "cfg10" :: ty_pmpcfg_ent; "addr10" :: ty_xlenbits; "cfg11" :: ty_pmpcfg_ent; "addr11" :: ty_xlenbits; "cfg12" :: ty_pmpcfg_ent; "addr12" :: ty_xlenbits; "cfg13" :: ty_pmpcfg_ent; "addr13" :: ty_xlenbits; "cfg14" :: ty_pmpcfg_ent; "addr14" :: ty_xlenbits; "cfg15" :: ty_pmpcfg_ent; "addr15" :: ty_xlenbits].

  Definition sep_contract_pmpCheckFrom3 : SepContractFun pmpCheckFrom3 :=
    {{ asn.chunk (chunk_ptsreg pmp3cfg (term_var "cfg3")) ∗ asn.chunk (chunk_ptsreg pmpaddr3 (term_var "addr3")) ∗
       asn.chunk (chunk_ptsreg pmp4cfg (term_var "cfg4")) ∗ asn.chunk (chunk_ptsreg pmpaddr4 (term_var "addr4")) ∗
       asn.chunk (chunk_ptsreg pmp5cfg (term_var "cfg5")) ∗ asn.chunk (chunk_ptsreg pmpaddr5 (term_var "addr5")) ∗
       asn.chunk (chunk_ptsreg pmp6cfg (term_var "cfg6")) ∗ asn.chunk (chunk_ptsreg pmpaddr6 (term_var "addr6")) ∗
       asn.chunk (chunk_ptsreg pmp7cfg (term_var "cfg7")) ∗ asn.chunk (chunk_ptsreg pmpaddr7 (term_var "addr7")) ∗
       asn.chunk (chunk_ptsreg pmp8cfg (term_var "cfg8")) ∗ asn.chunk (chunk_ptsreg pmpaddr8 (term_var "addr8")) ∗
       asn.chunk (chunk_ptsreg pmp9cfg (term_var "cfg9")) ∗ asn.chunk (chunk_ptsreg pmpaddr9 (term_var "addr9")) ∗
       asn.chunk (chunk_ptsreg pmp10cfg (term_var "cfg10")) ∗ asn.chunk (chunk_ptsreg pmpaddr10 (term_var "addr10")) ∗
       asn.chunk (chunk_ptsreg pmp11cfg (term_var "cfg11")) ∗ asn.chunk (chunk_ptsreg pmpaddr11 (term_var "addr11")) ∗
       asn.chunk (chunk_ptsreg pmp12cfg (term_var "cfg12")) ∗ asn.chunk (chunk_ptsreg pmpaddr12 (term_var "addr12")) ∗
       asn.chunk (chunk_ptsreg pmp13cfg (term_var "cfg13")) ∗ asn.chunk (chunk_ptsreg pmpaddr13 (term_var "addr13")) ∗
       asn.chunk (chunk_ptsreg pmp14cfg (term_var "cfg14")) ∗ asn.chunk (chunk_ptsreg pmpaddr14 (term_var "addr14")) ∗
       asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "priv" = term_val ty_privilege Machine ∗
       asn.formula (formula_user gen_pmp_access
                      [term_var "addr"; term_var "width"; term_var "prev_pmpaddr";
                       term_list [(term_var "cfg3" ,ₜ term_var "addr3"); (term_var "cfg4" ,ₜ term_var "addr4"); (term_var "cfg5" ,ₜ term_var "addr5"); (term_var "cfg6" ,ₜ term_var "addr6"); (term_var "cfg7" ,ₜ term_var "addr7"); (term_var "cfg8" ,ₜ term_var "addr8"); (term_var "cfg9" ,ₜ term_var "addr9"); (term_var "cfg10" ,ₜ term_var "addr10"); (term_var "cfg11" ,ₜ term_var "addr11"); (term_var "cfg12" ,ₜ term_var "addr12"); (term_var "cfg13" ,ₜ term_var "addr13"); (term_var "cfg14" ,ₜ term_var "addr14"); (term_var "cfg15" ,ₜ term_var "addr15")]%list;
                       term_var "priv"; term_var "acc"]) }}
      fn pmpCheckFrom3 ["addr" :: ty_xlenbits; "width" :: ty_xlenbits; "acc" :: ty_access_type; "priv" :: ty_privilege; "prev_pmpaddr" :: ty_xlenbits] ty.bool
    {{ "result_pmpCheckFrom3",
       asn.chunk (chunk_ptsreg pmp3cfg (term_var "cfg3")) ∗ asn.chunk (chunk_ptsreg pmpaddr3 (term_var "addr3")) ∗
       asn.chunk (chunk_ptsreg pmp4cfg (term_var "cfg4")) ∗ asn.chunk (chunk_ptsreg pmpaddr4 (term_var "addr4")) ∗
       asn.chunk (chunk_ptsreg pmp5cfg (term_var "cfg5")) ∗ asn.chunk (chunk_ptsreg pmpaddr5 (term_var "addr5")) ∗
       asn.chunk (chunk_ptsreg pmp6cfg (term_var "cfg6")) ∗ asn.chunk (chunk_ptsreg pmpaddr6 (term_var "addr6")) ∗
       asn.chunk (chunk_ptsreg pmp7cfg (term_var "cfg7")) ∗ asn.chunk (chunk_ptsreg pmpaddr7 (term_var "addr7")) ∗
       asn.chunk (chunk_ptsreg pmp8cfg (term_var "cfg8")) ∗ asn.chunk (chunk_ptsreg pmpaddr8 (term_var "addr8")) ∗
       asn.chunk (chunk_ptsreg pmp9cfg (term_var "cfg9")) ∗ asn.chunk (chunk_ptsreg pmpaddr9 (term_var "addr9")) ∗
       asn.chunk (chunk_ptsreg pmp10cfg (term_var "cfg10")) ∗ asn.chunk (chunk_ptsreg pmpaddr10 (term_var "addr10")) ∗
       asn.chunk (chunk_ptsreg pmp11cfg (term_var "cfg11")) ∗ asn.chunk (chunk_ptsreg pmpaddr11 (term_var "addr11")) ∗
       asn.chunk (chunk_ptsreg pmp12cfg (term_var "cfg12")) ∗ asn.chunk (chunk_ptsreg pmpaddr12 (term_var "addr12")) ∗
       asn.chunk (chunk_ptsreg pmp13cfg (term_var "cfg13")) ∗ asn.chunk (chunk_ptsreg pmpaddr13 (term_var "addr13")) ∗
       asn.chunk (chunk_ptsreg pmp14cfg (term_var "cfg14")) ∗ asn.chunk (chunk_ptsreg pmpaddr14 (term_var "addr14")) ∗
       asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "result_pmpCheckFrom3" = term_val ty.bool true }}
    with ["cfg3" :: ty_pmpcfg_ent; "addr3" :: ty_xlenbits; "cfg4" :: ty_pmpcfg_ent; "addr4" :: ty_xlenbits; "cfg5" :: ty_pmpcfg_ent; "addr5" :: ty_xlenbits; "cfg6" :: ty_pmpcfg_ent; "addr6" :: ty_xlenbits; "cfg7" :: ty_pmpcfg_ent; "addr7" :: ty_xlenbits; "cfg8" :: ty_pmpcfg_ent; "addr8" :: ty_xlenbits; "cfg9" :: ty_pmpcfg_ent; "addr9" :: ty_xlenbits; "cfg10" :: ty_pmpcfg_ent; "addr10" :: ty_xlenbits; "cfg11" :: ty_pmpcfg_ent; "addr11" :: ty_xlenbits; "cfg12" :: ty_pmpcfg_ent; "addr12" :: ty_xlenbits; "cfg13" :: ty_pmpcfg_ent; "addr13" :: ty_xlenbits; "cfg14" :: ty_pmpcfg_ent; "addr14" :: ty_xlenbits; "cfg15" :: ty_pmpcfg_ent; "addr15" :: ty_xlenbits].

  Definition sep_contract_pmpCheckFrom4 : SepContractFun pmpCheckFrom4 :=
    {{ asn.chunk (chunk_ptsreg pmp4cfg (term_var "cfg4")) ∗ asn.chunk (chunk_ptsreg pmpaddr4 (term_var "addr4")) ∗
       asn.chunk (chunk_ptsreg pmp5cfg (term_var "cfg5")) ∗ asn.chunk (chunk_ptsreg pmpaddr5 (term_var "addr5")) ∗
       asn.chunk (chunk_ptsreg pmp6cfg (term_var "cfg6")) ∗ asn.chunk (chunk_ptsreg pmpaddr6 (term_var "addr6")) ∗
       asn.chunk (chunk_ptsreg pmp7cfg (term_var "cfg7")) ∗ asn.chunk (chunk_ptsreg pmpaddr7 (term_var "addr7")) ∗
       asn.chunk (chunk_ptsreg pmp8cfg (term_var "cfg8")) ∗ asn.chunk (chunk_ptsreg pmpaddr8 (term_var "addr8")) ∗
       asn.chunk (chunk_ptsreg pmp9cfg (term_var "cfg9")) ∗ asn.chunk (chunk_ptsreg pmpaddr9 (term_var "addr9")) ∗
       asn.chunk (chunk_ptsreg pmp10cfg (term_var "cfg10")) ∗ asn.chunk (chunk_ptsreg pmpaddr10 (term_var "addr10")) ∗
       asn.chunk (chunk_ptsreg pmp11cfg (term_var "cfg11")) ∗ asn.chunk (chunk_ptsreg pmpaddr11 (term_var "addr11")) ∗
       asn.chunk (chunk_ptsreg pmp12cfg (term_var "cfg12")) ∗ asn.chunk (chunk_ptsreg pmpaddr12 (term_var "addr12")) ∗
       asn.chunk (chunk_ptsreg pmp13cfg (term_var "cfg13")) ∗ asn.chunk (chunk_ptsreg pmpaddr13 (term_var "addr13")) ∗
       asn.chunk (chunk_ptsreg pmp14cfg (term_var "cfg14")) ∗ asn.chunk (chunk_ptsreg pmpaddr14 (term_var "addr14")) ∗
       asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "priv" = term_val ty_privilege Machine ∗
       asn.formula (formula_user gen_pmp_access
                      [term_var "addr"; term_var "width"; term_var "prev_pmpaddr";
                       term_list [(term_var "cfg4" ,ₜ term_var "addr4"); (term_var "cfg5" ,ₜ term_var "addr5"); (term_var "cfg6" ,ₜ term_var "addr6"); (term_var "cfg7" ,ₜ term_var "addr7"); (term_var "cfg8" ,ₜ term_var "addr8"); (term_var "cfg9" ,ₜ term_var "addr9"); (term_var "cfg10" ,ₜ term_var "addr10"); (term_var "cfg11" ,ₜ term_var "addr11"); (term_var "cfg12" ,ₜ term_var "addr12"); (term_var "cfg13" ,ₜ term_var "addr13"); (term_var "cfg14" ,ₜ term_var "addr14"); (term_var "cfg15" ,ₜ term_var "addr15")]%list;
                       term_var "priv"; term_var "acc"]) }}
      fn pmpCheckFrom4 ["addr" :: ty_xlenbits; "width" :: ty_xlenbits; "acc" :: ty_access_type; "priv" :: ty_privilege; "prev_pmpaddr" :: ty_xlenbits] ty.bool
    {{ "result_pmpCheckFrom4",
       asn.chunk (chunk_ptsreg pmp4cfg (term_var "cfg4")) ∗ asn.chunk (chunk_ptsreg pmpaddr4 (term_var "addr4")) ∗
       asn.chunk (chunk_ptsreg pmp5cfg (term_var "cfg5")) ∗ asn.chunk (chunk_ptsreg pmpaddr5 (term_var "addr5")) ∗
       asn.chunk (chunk_ptsreg pmp6cfg (term_var "cfg6")) ∗ asn.chunk (chunk_ptsreg pmpaddr6 (term_var "addr6")) ∗
       asn.chunk (chunk_ptsreg pmp7cfg (term_var "cfg7")) ∗ asn.chunk (chunk_ptsreg pmpaddr7 (term_var "addr7")) ∗
       asn.chunk (chunk_ptsreg pmp8cfg (term_var "cfg8")) ∗ asn.chunk (chunk_ptsreg pmpaddr8 (term_var "addr8")) ∗
       asn.chunk (chunk_ptsreg pmp9cfg (term_var "cfg9")) ∗ asn.chunk (chunk_ptsreg pmpaddr9 (term_var "addr9")) ∗
       asn.chunk (chunk_ptsreg pmp10cfg (term_var "cfg10")) ∗ asn.chunk (chunk_ptsreg pmpaddr10 (term_var "addr10")) ∗
       asn.chunk (chunk_ptsreg pmp11cfg (term_var "cfg11")) ∗ asn.chunk (chunk_ptsreg pmpaddr11 (term_var "addr11")) ∗
       asn.chunk (chunk_ptsreg pmp12cfg (term_var "cfg12")) ∗ asn.chunk (chunk_ptsreg pmpaddr12 (term_var "addr12")) ∗
       asn.chunk (chunk_ptsreg pmp13cfg (term_var "cfg13")) ∗ asn.chunk (chunk_ptsreg pmpaddr13 (term_var "addr13")) ∗
       asn.chunk (chunk_ptsreg pmp14cfg (term_var "cfg14")) ∗ asn.chunk (chunk_ptsreg pmpaddr14 (term_var "addr14")) ∗
       asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "result_pmpCheckFrom4" = term_val ty.bool true }}
    with ["cfg4" :: ty_pmpcfg_ent; "addr4" :: ty_xlenbits; "cfg5" :: ty_pmpcfg_ent; "addr5" :: ty_xlenbits; "cfg6" :: ty_pmpcfg_ent; "addr6" :: ty_xlenbits; "cfg7" :: ty_pmpcfg_ent; "addr7" :: ty_xlenbits; "cfg8" :: ty_pmpcfg_ent; "addr8" :: ty_xlenbits; "cfg9" :: ty_pmpcfg_ent; "addr9" :: ty_xlenbits; "cfg10" :: ty_pmpcfg_ent; "addr10" :: ty_xlenbits; "cfg11" :: ty_pmpcfg_ent; "addr11" :: ty_xlenbits; "cfg12" :: ty_pmpcfg_ent; "addr12" :: ty_xlenbits; "cfg13" :: ty_pmpcfg_ent; "addr13" :: ty_xlenbits; "cfg14" :: ty_pmpcfg_ent; "addr14" :: ty_xlenbits; "cfg15" :: ty_pmpcfg_ent; "addr15" :: ty_xlenbits].

  Definition sep_contract_pmpCheckFrom5 : SepContractFun pmpCheckFrom5 :=
    {{ asn.chunk (chunk_ptsreg pmp5cfg (term_var "cfg5")) ∗ asn.chunk (chunk_ptsreg pmpaddr5 (term_var "addr5")) ∗
       asn.chunk (chunk_ptsreg pmp6cfg (term_var "cfg6")) ∗ asn.chunk (chunk_ptsreg pmpaddr6 (term_var "addr6")) ∗
       asn.chunk (chunk_ptsreg pmp7cfg (term_var "cfg7")) ∗ asn.chunk (chunk_ptsreg pmpaddr7 (term_var "addr7")) ∗
       asn.chunk (chunk_ptsreg pmp8cfg (term_var "cfg8")) ∗ asn.chunk (chunk_ptsreg pmpaddr8 (term_var "addr8")) ∗
       asn.chunk (chunk_ptsreg pmp9cfg (term_var "cfg9")) ∗ asn.chunk (chunk_ptsreg pmpaddr9 (term_var "addr9")) ∗
       asn.chunk (chunk_ptsreg pmp10cfg (term_var "cfg10")) ∗ asn.chunk (chunk_ptsreg pmpaddr10 (term_var "addr10")) ∗
       asn.chunk (chunk_ptsreg pmp11cfg (term_var "cfg11")) ∗ asn.chunk (chunk_ptsreg pmpaddr11 (term_var "addr11")) ∗
       asn.chunk (chunk_ptsreg pmp12cfg (term_var "cfg12")) ∗ asn.chunk (chunk_ptsreg pmpaddr12 (term_var "addr12")) ∗
       asn.chunk (chunk_ptsreg pmp13cfg (term_var "cfg13")) ∗ asn.chunk (chunk_ptsreg pmpaddr13 (term_var "addr13")) ∗
       asn.chunk (chunk_ptsreg pmp14cfg (term_var "cfg14")) ∗ asn.chunk (chunk_ptsreg pmpaddr14 (term_var "addr14")) ∗
       asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "priv" = term_val ty_privilege Machine ∗
       asn.formula (formula_user gen_pmp_access
                      [term_var "addr"; term_var "width"; term_var "prev_pmpaddr";
                       term_list [(term_var "cfg5" ,ₜ term_var "addr5"); (term_var "cfg6" ,ₜ term_var "addr6"); (term_var "cfg7" ,ₜ term_var "addr7"); (term_var "cfg8" ,ₜ term_var "addr8"); (term_var "cfg9" ,ₜ term_var "addr9"); (term_var "cfg10" ,ₜ term_var "addr10"); (term_var "cfg11" ,ₜ term_var "addr11"); (term_var "cfg12" ,ₜ term_var "addr12"); (term_var "cfg13" ,ₜ term_var "addr13"); (term_var "cfg14" ,ₜ term_var "addr14"); (term_var "cfg15" ,ₜ term_var "addr15")]%list;
                       term_var "priv"; term_var "acc"]) }}
      fn pmpCheckFrom5 ["addr" :: ty_xlenbits; "width" :: ty_xlenbits; "acc" :: ty_access_type; "priv" :: ty_privilege; "prev_pmpaddr" :: ty_xlenbits] ty.bool
    {{ "result_pmpCheckFrom5",
       asn.chunk (chunk_ptsreg pmp5cfg (term_var "cfg5")) ∗ asn.chunk (chunk_ptsreg pmpaddr5 (term_var "addr5")) ∗
       asn.chunk (chunk_ptsreg pmp6cfg (term_var "cfg6")) ∗ asn.chunk (chunk_ptsreg pmpaddr6 (term_var "addr6")) ∗
       asn.chunk (chunk_ptsreg pmp7cfg (term_var "cfg7")) ∗ asn.chunk (chunk_ptsreg pmpaddr7 (term_var "addr7")) ∗
       asn.chunk (chunk_ptsreg pmp8cfg (term_var "cfg8")) ∗ asn.chunk (chunk_ptsreg pmpaddr8 (term_var "addr8")) ∗
       asn.chunk (chunk_ptsreg pmp9cfg (term_var "cfg9")) ∗ asn.chunk (chunk_ptsreg pmpaddr9 (term_var "addr9")) ∗
       asn.chunk (chunk_ptsreg pmp10cfg (term_var "cfg10")) ∗ asn.chunk (chunk_ptsreg pmpaddr10 (term_var "addr10")) ∗
       asn.chunk (chunk_ptsreg pmp11cfg (term_var "cfg11")) ∗ asn.chunk (chunk_ptsreg pmpaddr11 (term_var "addr11")) ∗
       asn.chunk (chunk_ptsreg pmp12cfg (term_var "cfg12")) ∗ asn.chunk (chunk_ptsreg pmpaddr12 (term_var "addr12")) ∗
       asn.chunk (chunk_ptsreg pmp13cfg (term_var "cfg13")) ∗ asn.chunk (chunk_ptsreg pmpaddr13 (term_var "addr13")) ∗
       asn.chunk (chunk_ptsreg pmp14cfg (term_var "cfg14")) ∗ asn.chunk (chunk_ptsreg pmpaddr14 (term_var "addr14")) ∗
       asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "result_pmpCheckFrom5" = term_val ty.bool true }}
    with ["cfg5" :: ty_pmpcfg_ent; "addr5" :: ty_xlenbits; "cfg6" :: ty_pmpcfg_ent; "addr6" :: ty_xlenbits; "cfg7" :: ty_pmpcfg_ent; "addr7" :: ty_xlenbits; "cfg8" :: ty_pmpcfg_ent; "addr8" :: ty_xlenbits; "cfg9" :: ty_pmpcfg_ent; "addr9" :: ty_xlenbits; "cfg10" :: ty_pmpcfg_ent; "addr10" :: ty_xlenbits; "cfg11" :: ty_pmpcfg_ent; "addr11" :: ty_xlenbits; "cfg12" :: ty_pmpcfg_ent; "addr12" :: ty_xlenbits; "cfg13" :: ty_pmpcfg_ent; "addr13" :: ty_xlenbits; "cfg14" :: ty_pmpcfg_ent; "addr14" :: ty_xlenbits; "cfg15" :: ty_pmpcfg_ent; "addr15" :: ty_xlenbits].

  Definition sep_contract_pmpCheckFrom6 : SepContractFun pmpCheckFrom6 :=
    {{ asn.chunk (chunk_ptsreg pmp6cfg (term_var "cfg6")) ∗ asn.chunk (chunk_ptsreg pmpaddr6 (term_var "addr6")) ∗
       asn.chunk (chunk_ptsreg pmp7cfg (term_var "cfg7")) ∗ asn.chunk (chunk_ptsreg pmpaddr7 (term_var "addr7")) ∗
       asn.chunk (chunk_ptsreg pmp8cfg (term_var "cfg8")) ∗ asn.chunk (chunk_ptsreg pmpaddr8 (term_var "addr8")) ∗
       asn.chunk (chunk_ptsreg pmp9cfg (term_var "cfg9")) ∗ asn.chunk (chunk_ptsreg pmpaddr9 (term_var "addr9")) ∗
       asn.chunk (chunk_ptsreg pmp10cfg (term_var "cfg10")) ∗ asn.chunk (chunk_ptsreg pmpaddr10 (term_var "addr10")) ∗
       asn.chunk (chunk_ptsreg pmp11cfg (term_var "cfg11")) ∗ asn.chunk (chunk_ptsreg pmpaddr11 (term_var "addr11")) ∗
       asn.chunk (chunk_ptsreg pmp12cfg (term_var "cfg12")) ∗ asn.chunk (chunk_ptsreg pmpaddr12 (term_var "addr12")) ∗
       asn.chunk (chunk_ptsreg pmp13cfg (term_var "cfg13")) ∗ asn.chunk (chunk_ptsreg pmpaddr13 (term_var "addr13")) ∗
       asn.chunk (chunk_ptsreg pmp14cfg (term_var "cfg14")) ∗ asn.chunk (chunk_ptsreg pmpaddr14 (term_var "addr14")) ∗
       asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "priv" = term_val ty_privilege Machine ∗
       asn.formula (formula_user gen_pmp_access
                      [term_var "addr"; term_var "width"; term_var "prev_pmpaddr";
                       term_list [(term_var "cfg6" ,ₜ term_var "addr6"); (term_var "cfg7" ,ₜ term_var "addr7"); (term_var "cfg8" ,ₜ term_var "addr8"); (term_var "cfg9" ,ₜ term_var "addr9"); (term_var "cfg10" ,ₜ term_var "addr10"); (term_var "cfg11" ,ₜ term_var "addr11"); (term_var "cfg12" ,ₜ term_var "addr12"); (term_var "cfg13" ,ₜ term_var "addr13"); (term_var "cfg14" ,ₜ term_var "addr14"); (term_var "cfg15" ,ₜ term_var "addr15")]%list;
                       term_var "priv"; term_var "acc"]) }}
      fn pmpCheckFrom6 ["addr" :: ty_xlenbits; "width" :: ty_xlenbits; "acc" :: ty_access_type; "priv" :: ty_privilege; "prev_pmpaddr" :: ty_xlenbits] ty.bool
    {{ "result_pmpCheckFrom6",
       asn.chunk (chunk_ptsreg pmp6cfg (term_var "cfg6")) ∗ asn.chunk (chunk_ptsreg pmpaddr6 (term_var "addr6")) ∗
       asn.chunk (chunk_ptsreg pmp7cfg (term_var "cfg7")) ∗ asn.chunk (chunk_ptsreg pmpaddr7 (term_var "addr7")) ∗
       asn.chunk (chunk_ptsreg pmp8cfg (term_var "cfg8")) ∗ asn.chunk (chunk_ptsreg pmpaddr8 (term_var "addr8")) ∗
       asn.chunk (chunk_ptsreg pmp9cfg (term_var "cfg9")) ∗ asn.chunk (chunk_ptsreg pmpaddr9 (term_var "addr9")) ∗
       asn.chunk (chunk_ptsreg pmp10cfg (term_var "cfg10")) ∗ asn.chunk (chunk_ptsreg pmpaddr10 (term_var "addr10")) ∗
       asn.chunk (chunk_ptsreg pmp11cfg (term_var "cfg11")) ∗ asn.chunk (chunk_ptsreg pmpaddr11 (term_var "addr11")) ∗
       asn.chunk (chunk_ptsreg pmp12cfg (term_var "cfg12")) ∗ asn.chunk (chunk_ptsreg pmpaddr12 (term_var "addr12")) ∗
       asn.chunk (chunk_ptsreg pmp13cfg (term_var "cfg13")) ∗ asn.chunk (chunk_ptsreg pmpaddr13 (term_var "addr13")) ∗
       asn.chunk (chunk_ptsreg pmp14cfg (term_var "cfg14")) ∗ asn.chunk (chunk_ptsreg pmpaddr14 (term_var "addr14")) ∗
       asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "result_pmpCheckFrom6" = term_val ty.bool true }}
    with ["cfg6" :: ty_pmpcfg_ent; "addr6" :: ty_xlenbits; "cfg7" :: ty_pmpcfg_ent; "addr7" :: ty_xlenbits; "cfg8" :: ty_pmpcfg_ent; "addr8" :: ty_xlenbits; "cfg9" :: ty_pmpcfg_ent; "addr9" :: ty_xlenbits; "cfg10" :: ty_pmpcfg_ent; "addr10" :: ty_xlenbits; "cfg11" :: ty_pmpcfg_ent; "addr11" :: ty_xlenbits; "cfg12" :: ty_pmpcfg_ent; "addr12" :: ty_xlenbits; "cfg13" :: ty_pmpcfg_ent; "addr13" :: ty_xlenbits; "cfg14" :: ty_pmpcfg_ent; "addr14" :: ty_xlenbits; "cfg15" :: ty_pmpcfg_ent; "addr15" :: ty_xlenbits].

  Definition sep_contract_pmpCheckFrom7 : SepContractFun pmpCheckFrom7 :=
    {{ asn.chunk (chunk_ptsreg pmp7cfg (term_var "cfg7")) ∗ asn.chunk (chunk_ptsreg pmpaddr7 (term_var "addr7")) ∗
       asn.chunk (chunk_ptsreg pmp8cfg (term_var "cfg8")) ∗ asn.chunk (chunk_ptsreg pmpaddr8 (term_var "addr8")) ∗
       asn.chunk (chunk_ptsreg pmp9cfg (term_var "cfg9")) ∗ asn.chunk (chunk_ptsreg pmpaddr9 (term_var "addr9")) ∗
       asn.chunk (chunk_ptsreg pmp10cfg (term_var "cfg10")) ∗ asn.chunk (chunk_ptsreg pmpaddr10 (term_var "addr10")) ∗
       asn.chunk (chunk_ptsreg pmp11cfg (term_var "cfg11")) ∗ asn.chunk (chunk_ptsreg pmpaddr11 (term_var "addr11")) ∗
       asn.chunk (chunk_ptsreg pmp12cfg (term_var "cfg12")) ∗ asn.chunk (chunk_ptsreg pmpaddr12 (term_var "addr12")) ∗
       asn.chunk (chunk_ptsreg pmp13cfg (term_var "cfg13")) ∗ asn.chunk (chunk_ptsreg pmpaddr13 (term_var "addr13")) ∗
       asn.chunk (chunk_ptsreg pmp14cfg (term_var "cfg14")) ∗ asn.chunk (chunk_ptsreg pmpaddr14 (term_var "addr14")) ∗
       asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "priv" = term_val ty_privilege Machine ∗
       asn.formula (formula_user gen_pmp_access
                      [term_var "addr"; term_var "width"; term_var "prev_pmpaddr";
                       term_list [(term_var "cfg7" ,ₜ term_var "addr7"); (term_var "cfg8" ,ₜ term_var "addr8"); (term_var "cfg9" ,ₜ term_var "addr9"); (term_var "cfg10" ,ₜ term_var "addr10"); (term_var "cfg11" ,ₜ term_var "addr11"); (term_var "cfg12" ,ₜ term_var "addr12"); (term_var "cfg13" ,ₜ term_var "addr13"); (term_var "cfg14" ,ₜ term_var "addr14"); (term_var "cfg15" ,ₜ term_var "addr15")]%list;
                       term_var "priv"; term_var "acc"]) }}
      fn pmpCheckFrom7 ["addr" :: ty_xlenbits; "width" :: ty_xlenbits; "acc" :: ty_access_type; "priv" :: ty_privilege; "prev_pmpaddr" :: ty_xlenbits] ty.bool
    {{ "result_pmpCheckFrom7",
       asn.chunk (chunk_ptsreg pmp7cfg (term_var "cfg7")) ∗ asn.chunk (chunk_ptsreg pmpaddr7 (term_var "addr7")) ∗
       asn.chunk (chunk_ptsreg pmp8cfg (term_var "cfg8")) ∗ asn.chunk (chunk_ptsreg pmpaddr8 (term_var "addr8")) ∗
       asn.chunk (chunk_ptsreg pmp9cfg (term_var "cfg9")) ∗ asn.chunk (chunk_ptsreg pmpaddr9 (term_var "addr9")) ∗
       asn.chunk (chunk_ptsreg pmp10cfg (term_var "cfg10")) ∗ asn.chunk (chunk_ptsreg pmpaddr10 (term_var "addr10")) ∗
       asn.chunk (chunk_ptsreg pmp11cfg (term_var "cfg11")) ∗ asn.chunk (chunk_ptsreg pmpaddr11 (term_var "addr11")) ∗
       asn.chunk (chunk_ptsreg pmp12cfg (term_var "cfg12")) ∗ asn.chunk (chunk_ptsreg pmpaddr12 (term_var "addr12")) ∗
       asn.chunk (chunk_ptsreg pmp13cfg (term_var "cfg13")) ∗ asn.chunk (chunk_ptsreg pmpaddr13 (term_var "addr13")) ∗
       asn.chunk (chunk_ptsreg pmp14cfg (term_var "cfg14")) ∗ asn.chunk (chunk_ptsreg pmpaddr14 (term_var "addr14")) ∗
       asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "result_pmpCheckFrom7" = term_val ty.bool true }}
    with ["cfg7" :: ty_pmpcfg_ent; "addr7" :: ty_xlenbits; "cfg8" :: ty_pmpcfg_ent; "addr8" :: ty_xlenbits; "cfg9" :: ty_pmpcfg_ent; "addr9" :: ty_xlenbits; "cfg10" :: ty_pmpcfg_ent; "addr10" :: ty_xlenbits; "cfg11" :: ty_pmpcfg_ent; "addr11" :: ty_xlenbits; "cfg12" :: ty_pmpcfg_ent; "addr12" :: ty_xlenbits; "cfg13" :: ty_pmpcfg_ent; "addr13" :: ty_xlenbits; "cfg14" :: ty_pmpcfg_ent; "addr14" :: ty_xlenbits; "cfg15" :: ty_pmpcfg_ent; "addr15" :: ty_xlenbits].

  Definition sep_contract_pmpCheckFrom8 : SepContractFun pmpCheckFrom8 :=
    {{ asn.chunk (chunk_ptsreg pmp8cfg (term_var "cfg8")) ∗ asn.chunk (chunk_ptsreg pmpaddr8 (term_var "addr8")) ∗
       asn.chunk (chunk_ptsreg pmp9cfg (term_var "cfg9")) ∗ asn.chunk (chunk_ptsreg pmpaddr9 (term_var "addr9")) ∗
       asn.chunk (chunk_ptsreg pmp10cfg (term_var "cfg10")) ∗ asn.chunk (chunk_ptsreg pmpaddr10 (term_var "addr10")) ∗
       asn.chunk (chunk_ptsreg pmp11cfg (term_var "cfg11")) ∗ asn.chunk (chunk_ptsreg pmpaddr11 (term_var "addr11")) ∗
       asn.chunk (chunk_ptsreg pmp12cfg (term_var "cfg12")) ∗ asn.chunk (chunk_ptsreg pmpaddr12 (term_var "addr12")) ∗
       asn.chunk (chunk_ptsreg pmp13cfg (term_var "cfg13")) ∗ asn.chunk (chunk_ptsreg pmpaddr13 (term_var "addr13")) ∗
       asn.chunk (chunk_ptsreg pmp14cfg (term_var "cfg14")) ∗ asn.chunk (chunk_ptsreg pmpaddr14 (term_var "addr14")) ∗
       asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "priv" = term_val ty_privilege Machine ∗
       asn.formula (formula_user gen_pmp_access
                      [term_var "addr"; term_var "width"; term_var "prev_pmpaddr";
                       term_list [(term_var "cfg8" ,ₜ term_var "addr8"); (term_var "cfg9" ,ₜ term_var "addr9"); (term_var "cfg10" ,ₜ term_var "addr10"); (term_var "cfg11" ,ₜ term_var "addr11"); (term_var "cfg12" ,ₜ term_var "addr12"); (term_var "cfg13" ,ₜ term_var "addr13"); (term_var "cfg14" ,ₜ term_var "addr14"); (term_var "cfg15" ,ₜ term_var "addr15")]%list;
                       term_var "priv"; term_var "acc"]) }}
      fn pmpCheckFrom8 ["addr" :: ty_xlenbits; "width" :: ty_xlenbits; "acc" :: ty_access_type; "priv" :: ty_privilege; "prev_pmpaddr" :: ty_xlenbits] ty.bool
    {{ "result_pmpCheckFrom8",
       asn.chunk (chunk_ptsreg pmp8cfg (term_var "cfg8")) ∗ asn.chunk (chunk_ptsreg pmpaddr8 (term_var "addr8")) ∗
       asn.chunk (chunk_ptsreg pmp9cfg (term_var "cfg9")) ∗ asn.chunk (chunk_ptsreg pmpaddr9 (term_var "addr9")) ∗
       asn.chunk (chunk_ptsreg pmp10cfg (term_var "cfg10")) ∗ asn.chunk (chunk_ptsreg pmpaddr10 (term_var "addr10")) ∗
       asn.chunk (chunk_ptsreg pmp11cfg (term_var "cfg11")) ∗ asn.chunk (chunk_ptsreg pmpaddr11 (term_var "addr11")) ∗
       asn.chunk (chunk_ptsreg pmp12cfg (term_var "cfg12")) ∗ asn.chunk (chunk_ptsreg pmpaddr12 (term_var "addr12")) ∗
       asn.chunk (chunk_ptsreg pmp13cfg (term_var "cfg13")) ∗ asn.chunk (chunk_ptsreg pmpaddr13 (term_var "addr13")) ∗
       asn.chunk (chunk_ptsreg pmp14cfg (term_var "cfg14")) ∗ asn.chunk (chunk_ptsreg pmpaddr14 (term_var "addr14")) ∗
       asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "result_pmpCheckFrom8" = term_val ty.bool true }}
    with ["cfg8" :: ty_pmpcfg_ent; "addr8" :: ty_xlenbits; "cfg9" :: ty_pmpcfg_ent; "addr9" :: ty_xlenbits; "cfg10" :: ty_pmpcfg_ent; "addr10" :: ty_xlenbits; "cfg11" :: ty_pmpcfg_ent; "addr11" :: ty_xlenbits; "cfg12" :: ty_pmpcfg_ent; "addr12" :: ty_xlenbits; "cfg13" :: ty_pmpcfg_ent; "addr13" :: ty_xlenbits; "cfg14" :: ty_pmpcfg_ent; "addr14" :: ty_xlenbits; "cfg15" :: ty_pmpcfg_ent; "addr15" :: ty_xlenbits].

  Definition sep_contract_pmpCheckFrom9 : SepContractFun pmpCheckFrom9 :=
    {{ asn.chunk (chunk_ptsreg pmp9cfg (term_var "cfg9")) ∗ asn.chunk (chunk_ptsreg pmpaddr9 (term_var "addr9")) ∗
       asn.chunk (chunk_ptsreg pmp10cfg (term_var "cfg10")) ∗ asn.chunk (chunk_ptsreg pmpaddr10 (term_var "addr10")) ∗
       asn.chunk (chunk_ptsreg pmp11cfg (term_var "cfg11")) ∗ asn.chunk (chunk_ptsreg pmpaddr11 (term_var "addr11")) ∗
       asn.chunk (chunk_ptsreg pmp12cfg (term_var "cfg12")) ∗ asn.chunk (chunk_ptsreg pmpaddr12 (term_var "addr12")) ∗
       asn.chunk (chunk_ptsreg pmp13cfg (term_var "cfg13")) ∗ asn.chunk (chunk_ptsreg pmpaddr13 (term_var "addr13")) ∗
       asn.chunk (chunk_ptsreg pmp14cfg (term_var "cfg14")) ∗ asn.chunk (chunk_ptsreg pmpaddr14 (term_var "addr14")) ∗
       asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "priv" = term_val ty_privilege Machine ∗
       asn.formula (formula_user gen_pmp_access
                      [term_var "addr"; term_var "width"; term_var "prev_pmpaddr";
                       term_list [(term_var "cfg9" ,ₜ term_var "addr9"); (term_var "cfg10" ,ₜ term_var "addr10"); (term_var "cfg11" ,ₜ term_var "addr11"); (term_var "cfg12" ,ₜ term_var "addr12"); (term_var "cfg13" ,ₜ term_var "addr13"); (term_var "cfg14" ,ₜ term_var "addr14"); (term_var "cfg15" ,ₜ term_var "addr15")]%list;
                       term_var "priv"; term_var "acc"]) }}
      fn pmpCheckFrom9 ["addr" :: ty_xlenbits; "width" :: ty_xlenbits; "acc" :: ty_access_type; "priv" :: ty_privilege; "prev_pmpaddr" :: ty_xlenbits] ty.bool
    {{ "result_pmpCheckFrom9",
       asn.chunk (chunk_ptsreg pmp9cfg (term_var "cfg9")) ∗ asn.chunk (chunk_ptsreg pmpaddr9 (term_var "addr9")) ∗
       asn.chunk (chunk_ptsreg pmp10cfg (term_var "cfg10")) ∗ asn.chunk (chunk_ptsreg pmpaddr10 (term_var "addr10")) ∗
       asn.chunk (chunk_ptsreg pmp11cfg (term_var "cfg11")) ∗ asn.chunk (chunk_ptsreg pmpaddr11 (term_var "addr11")) ∗
       asn.chunk (chunk_ptsreg pmp12cfg (term_var "cfg12")) ∗ asn.chunk (chunk_ptsreg pmpaddr12 (term_var "addr12")) ∗
       asn.chunk (chunk_ptsreg pmp13cfg (term_var "cfg13")) ∗ asn.chunk (chunk_ptsreg pmpaddr13 (term_var "addr13")) ∗
       asn.chunk (chunk_ptsreg pmp14cfg (term_var "cfg14")) ∗ asn.chunk (chunk_ptsreg pmpaddr14 (term_var "addr14")) ∗
       asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "result_pmpCheckFrom9" = term_val ty.bool true }}
    with ["cfg9" :: ty_pmpcfg_ent; "addr9" :: ty_xlenbits; "cfg10" :: ty_pmpcfg_ent; "addr10" :: ty_xlenbits; "cfg11" :: ty_pmpcfg_ent; "addr11" :: ty_xlenbits; "cfg12" :: ty_pmpcfg_ent; "addr12" :: ty_xlenbits; "cfg13" :: ty_pmpcfg_ent; "addr13" :: ty_xlenbits; "cfg14" :: ty_pmpcfg_ent; "addr14" :: ty_xlenbits; "cfg15" :: ty_pmpcfg_ent; "addr15" :: ty_xlenbits].

  Definition sep_contract_pmpCheckFrom10 : SepContractFun pmpCheckFrom10 :=
    {{ asn.chunk (chunk_ptsreg pmp10cfg (term_var "cfg10")) ∗ asn.chunk (chunk_ptsreg pmpaddr10 (term_var "addr10")) ∗
       asn.chunk (chunk_ptsreg pmp11cfg (term_var "cfg11")) ∗ asn.chunk (chunk_ptsreg pmpaddr11 (term_var "addr11")) ∗
       asn.chunk (chunk_ptsreg pmp12cfg (term_var "cfg12")) ∗ asn.chunk (chunk_ptsreg pmpaddr12 (term_var "addr12")) ∗
       asn.chunk (chunk_ptsreg pmp13cfg (term_var "cfg13")) ∗ asn.chunk (chunk_ptsreg pmpaddr13 (term_var "addr13")) ∗
       asn.chunk (chunk_ptsreg pmp14cfg (term_var "cfg14")) ∗ asn.chunk (chunk_ptsreg pmpaddr14 (term_var "addr14")) ∗
       asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "priv" = term_val ty_privilege Machine ∗
       asn.formula (formula_user gen_pmp_access
                      [term_var "addr"; term_var "width"; term_var "prev_pmpaddr";
                       term_list [(term_var "cfg10" ,ₜ term_var "addr10"); (term_var "cfg11" ,ₜ term_var "addr11"); (term_var "cfg12" ,ₜ term_var "addr12"); (term_var "cfg13" ,ₜ term_var "addr13"); (term_var "cfg14" ,ₜ term_var "addr14"); (term_var "cfg15" ,ₜ term_var "addr15")]%list;
                       term_var "priv"; term_var "acc"]) }}
      fn pmpCheckFrom10 ["addr" :: ty_xlenbits; "width" :: ty_xlenbits; "acc" :: ty_access_type; "priv" :: ty_privilege; "prev_pmpaddr" :: ty_xlenbits] ty.bool
    {{ "result_pmpCheckFrom10",
       asn.chunk (chunk_ptsreg pmp10cfg (term_var "cfg10")) ∗ asn.chunk (chunk_ptsreg pmpaddr10 (term_var "addr10")) ∗
       asn.chunk (chunk_ptsreg pmp11cfg (term_var "cfg11")) ∗ asn.chunk (chunk_ptsreg pmpaddr11 (term_var "addr11")) ∗
       asn.chunk (chunk_ptsreg pmp12cfg (term_var "cfg12")) ∗ asn.chunk (chunk_ptsreg pmpaddr12 (term_var "addr12")) ∗
       asn.chunk (chunk_ptsreg pmp13cfg (term_var "cfg13")) ∗ asn.chunk (chunk_ptsreg pmpaddr13 (term_var "addr13")) ∗
       asn.chunk (chunk_ptsreg pmp14cfg (term_var "cfg14")) ∗ asn.chunk (chunk_ptsreg pmpaddr14 (term_var "addr14")) ∗
       asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "result_pmpCheckFrom10" = term_val ty.bool true }}
    with ["cfg10" :: ty_pmpcfg_ent; "addr10" :: ty_xlenbits; "cfg11" :: ty_pmpcfg_ent; "addr11" :: ty_xlenbits; "cfg12" :: ty_pmpcfg_ent; "addr12" :: ty_xlenbits; "cfg13" :: ty_pmpcfg_ent; "addr13" :: ty_xlenbits; "cfg14" :: ty_pmpcfg_ent; "addr14" :: ty_xlenbits; "cfg15" :: ty_pmpcfg_ent; "addr15" :: ty_xlenbits].

  Definition sep_contract_pmpCheckFrom11 : SepContractFun pmpCheckFrom11 :=
    {{ asn.chunk (chunk_ptsreg pmp11cfg (term_var "cfg11")) ∗ asn.chunk (chunk_ptsreg pmpaddr11 (term_var "addr11")) ∗
       asn.chunk (chunk_ptsreg pmp12cfg (term_var "cfg12")) ∗ asn.chunk (chunk_ptsreg pmpaddr12 (term_var "addr12")) ∗
       asn.chunk (chunk_ptsreg pmp13cfg (term_var "cfg13")) ∗ asn.chunk (chunk_ptsreg pmpaddr13 (term_var "addr13")) ∗
       asn.chunk (chunk_ptsreg pmp14cfg (term_var "cfg14")) ∗ asn.chunk (chunk_ptsreg pmpaddr14 (term_var "addr14")) ∗
       asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "priv" = term_val ty_privilege Machine ∗
       asn.formula (formula_user gen_pmp_access
                      [term_var "addr"; term_var "width"; term_var "prev_pmpaddr";
                       term_list [(term_var "cfg11" ,ₜ term_var "addr11"); (term_var "cfg12" ,ₜ term_var "addr12"); (term_var "cfg13" ,ₜ term_var "addr13"); (term_var "cfg14" ,ₜ term_var "addr14"); (term_var "cfg15" ,ₜ term_var "addr15")]%list;
                       term_var "priv"; term_var "acc"]) }}
      fn pmpCheckFrom11 ["addr" :: ty_xlenbits; "width" :: ty_xlenbits; "acc" :: ty_access_type; "priv" :: ty_privilege; "prev_pmpaddr" :: ty_xlenbits] ty.bool
    {{ "result_pmpCheckFrom11",
       asn.chunk (chunk_ptsreg pmp11cfg (term_var "cfg11")) ∗ asn.chunk (chunk_ptsreg pmpaddr11 (term_var "addr11")) ∗
       asn.chunk (chunk_ptsreg pmp12cfg (term_var "cfg12")) ∗ asn.chunk (chunk_ptsreg pmpaddr12 (term_var "addr12")) ∗
       asn.chunk (chunk_ptsreg pmp13cfg (term_var "cfg13")) ∗ asn.chunk (chunk_ptsreg pmpaddr13 (term_var "addr13")) ∗
       asn.chunk (chunk_ptsreg pmp14cfg (term_var "cfg14")) ∗ asn.chunk (chunk_ptsreg pmpaddr14 (term_var "addr14")) ∗
       asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "result_pmpCheckFrom11" = term_val ty.bool true }}
    with ["cfg11" :: ty_pmpcfg_ent; "addr11" :: ty_xlenbits; "cfg12" :: ty_pmpcfg_ent; "addr12" :: ty_xlenbits; "cfg13" :: ty_pmpcfg_ent; "addr13" :: ty_xlenbits; "cfg14" :: ty_pmpcfg_ent; "addr14" :: ty_xlenbits; "cfg15" :: ty_pmpcfg_ent; "addr15" :: ty_xlenbits].

  Definition sep_contract_pmpCheckFrom12 : SepContractFun pmpCheckFrom12 :=
    {{ asn.chunk (chunk_ptsreg pmp12cfg (term_var "cfg12")) ∗ asn.chunk (chunk_ptsreg pmpaddr12 (term_var "addr12")) ∗
       asn.chunk (chunk_ptsreg pmp13cfg (term_var "cfg13")) ∗ asn.chunk (chunk_ptsreg pmpaddr13 (term_var "addr13")) ∗
       asn.chunk (chunk_ptsreg pmp14cfg (term_var "cfg14")) ∗ asn.chunk (chunk_ptsreg pmpaddr14 (term_var "addr14")) ∗
       asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "priv" = term_val ty_privilege Machine ∗
       asn.formula (formula_user gen_pmp_access
                      [term_var "addr"; term_var "width"; term_var "prev_pmpaddr";
                       term_list [(term_var "cfg12" ,ₜ term_var "addr12"); (term_var "cfg13" ,ₜ term_var "addr13"); (term_var "cfg14" ,ₜ term_var "addr14"); (term_var "cfg15" ,ₜ term_var "addr15")]%list;
                       term_var "priv"; term_var "acc"]) }}
      fn pmpCheckFrom12 ["addr" :: ty_xlenbits; "width" :: ty_xlenbits; "acc" :: ty_access_type; "priv" :: ty_privilege; "prev_pmpaddr" :: ty_xlenbits] ty.bool
    {{ "result_pmpCheckFrom12",
       asn.chunk (chunk_ptsreg pmp12cfg (term_var "cfg12")) ∗ asn.chunk (chunk_ptsreg pmpaddr12 (term_var "addr12")) ∗
       asn.chunk (chunk_ptsreg pmp13cfg (term_var "cfg13")) ∗ asn.chunk (chunk_ptsreg pmpaddr13 (term_var "addr13")) ∗
       asn.chunk (chunk_ptsreg pmp14cfg (term_var "cfg14")) ∗ asn.chunk (chunk_ptsreg pmpaddr14 (term_var "addr14")) ∗
       asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "result_pmpCheckFrom12" = term_val ty.bool true }}
    with ["cfg12" :: ty_pmpcfg_ent; "addr12" :: ty_xlenbits; "cfg13" :: ty_pmpcfg_ent; "addr13" :: ty_xlenbits; "cfg14" :: ty_pmpcfg_ent; "addr14" :: ty_xlenbits; "cfg15" :: ty_pmpcfg_ent; "addr15" :: ty_xlenbits].

  Definition sep_contract_pmpCheckFrom13 : SepContractFun pmpCheckFrom13 :=
    {{ asn.chunk (chunk_ptsreg pmp13cfg (term_var "cfg13")) ∗ asn.chunk (chunk_ptsreg pmpaddr13 (term_var "addr13")) ∗
       asn.chunk (chunk_ptsreg pmp14cfg (term_var "cfg14")) ∗ asn.chunk (chunk_ptsreg pmpaddr14 (term_var "addr14")) ∗
       asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "priv" = term_val ty_privilege Machine ∗
       asn.formula (formula_user gen_pmp_access
                      [term_var "addr"; term_var "width"; term_var "prev_pmpaddr";
                       term_list [(term_var "cfg13" ,ₜ term_var "addr13"); (term_var "cfg14" ,ₜ term_var "addr14"); (term_var "cfg15" ,ₜ term_var "addr15")]%list;
                       term_var "priv"; term_var "acc"]) }}
      fn pmpCheckFrom13 ["addr" :: ty_xlenbits; "width" :: ty_xlenbits; "acc" :: ty_access_type; "priv" :: ty_privilege; "prev_pmpaddr" :: ty_xlenbits] ty.bool
    {{ "result_pmpCheckFrom13",
       asn.chunk (chunk_ptsreg pmp13cfg (term_var "cfg13")) ∗ asn.chunk (chunk_ptsreg pmpaddr13 (term_var "addr13")) ∗
       asn.chunk (chunk_ptsreg pmp14cfg (term_var "cfg14")) ∗ asn.chunk (chunk_ptsreg pmpaddr14 (term_var "addr14")) ∗
       asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "result_pmpCheckFrom13" = term_val ty.bool true }}
    with ["cfg13" :: ty_pmpcfg_ent; "addr13" :: ty_xlenbits; "cfg14" :: ty_pmpcfg_ent; "addr14" :: ty_xlenbits; "cfg15" :: ty_pmpcfg_ent; "addr15" :: ty_xlenbits].

  Definition sep_contract_pmpCheckFrom14 : SepContractFun pmpCheckFrom14 :=
    {{ asn.chunk (chunk_ptsreg pmp14cfg (term_var "cfg14")) ∗ asn.chunk (chunk_ptsreg pmpaddr14 (term_var "addr14")) ∗
       asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "priv" = term_val ty_privilege Machine ∗
       asn.formula (formula_user gen_pmp_access
                      [term_var "addr"; term_var "width"; term_var "prev_pmpaddr";
                       term_list [(term_var "cfg14" ,ₜ term_var "addr14"); (term_var "cfg15" ,ₜ term_var "addr15")]%list;
                       term_var "priv"; term_var "acc"]) }}
      fn pmpCheckFrom14 ["addr" :: ty_xlenbits; "width" :: ty_xlenbits; "acc" :: ty_access_type; "priv" :: ty_privilege; "prev_pmpaddr" :: ty_xlenbits] ty.bool
    {{ "result_pmpCheckFrom14",
       asn.chunk (chunk_ptsreg pmp14cfg (term_var "cfg14")) ∗ asn.chunk (chunk_ptsreg pmpaddr14 (term_var "addr14")) ∗
       asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "result_pmpCheckFrom14" = term_val ty.bool true }}
    with ["cfg14" :: ty_pmpcfg_ent; "addr14" :: ty_xlenbits; "cfg15" :: ty_pmpcfg_ent; "addr15" :: ty_xlenbits].

  Definition sep_contract_pmpCheckFrom15 : SepContractFun pmpCheckFrom15 :=
    {{ asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "priv" = term_val ty_privilege Machine ∗
       asn.formula (formula_user gen_pmp_access
                      [term_var "addr"; term_var "width"; term_var "prev_pmpaddr";
                       term_list [(term_var "cfg15" ,ₜ term_var "addr15")]%list;
                       term_var "priv"; term_var "acc"]) }}
      fn pmpCheckFrom15 ["addr" :: ty_xlenbits; "width" :: ty_xlenbits; "acc" :: ty_access_type; "priv" :: ty_privilege; "prev_pmpaddr" :: ty_xlenbits] ty.bool
    {{ "result_pmpCheckFrom15",
       asn.chunk (chunk_ptsreg pmp15cfg (term_var "cfg15")) ∗ asn.chunk (chunk_ptsreg pmpaddr15 (term_var "addr15")) ∗
       term_var "result_pmpCheckFrom15" = term_val ty.bool true }}
    with ["cfg15" :: ty_pmpcfg_ent; "addr15" :: ty_xlenbits].

  Definition sep_contract_pmpCheckFrom16 : SepContractFun pmpCheckFrom16 :=
    {{ term_var "priv" = term_val ty_privilege Machine }}
      fn pmpCheckFrom16 ["addr" :: ty_xlenbits; "width" :: ty_xlenbits; "acc" :: ty_access_type; "priv" :: ty_privilege; "prev_pmpaddr" :: ty_xlenbits] ty.bool
    {{ "result_pmpCheckFrom16",
       term_var "result_pmpCheckFrom16" = term_val ty.bool true }}.

  Definition sep_contract_pmp_mem_read {bytes} {H : restrict_bytes bytes} : SepContractFun (@pmp_mem_read bytes H) :=
    {{ asn.match_bool (term_var "mmio")
         (  asn_in_mmio bytes (term_var "paddr") ∗
            term_binop bop.plus (term_unsigned (term_var "paddr")) (term_val ty.int (Z.of_nat bytes)) < (term_val ty.int (Z.of_N (bv.exp2 xlenbits))) ∗
            asn_mmio_trace_pred bytes ∗
            asn_mmio_state_pred bytes (term_var "s") ∗
            asn_mmio_read_valid bytes (term_var "paddr") (term_var "s"))
         (  (term_val ty.int (Z.of_N minAddr) <= term_unsigned (term_var "paddr"))%asn ∗
            (term_binop bop.plus (term_unsigned (term_var "paddr")) (term_val ty.int (Z.of_nat bytes))) <= term_val ty.int (Z.of_N maxAddr) ∗
            asn.match_bool (term_var "inv") (term_var "paddr" ↦ᵣ[ bytes ] term_var "w") (term_var "paddr" ↦ₘ[ bytes ] term_var "w")) ∗
       term_var "p" = term_val ty_privilege Machine ∗
       asn_cur_privilege (term_var "p") ∗
       asn_pmp_entries (term_var "entries") ∗
       asn_pmp_access (term_var "paddr") (term_get_slice_int (term_val ty.int (Z.of_nat bytes))) (term_var "entries") (term_var "p") (term_var "t") }}
      fn (@pmp_mem_read bytes H) ["t" :: ty_access_type; "p" :: ty_privilege; "paddr" :: ty_xlenbits] (ty_memory_op_result bytes)
    {{ "result_mem_read",
       asn.match_bool (term_var "mmio")
       ( ∃ "s'", ∃ "v", (
         term_var "result_mem_read" = term_union (memory_op_result bytes) KMemValue (term_var "v") ∗
         asn_mmio_event bytes (term_var "paddr") (term_var "v") (term_val ty_ioeventType IORead) (term_var "s") (term_var "s'") ∗
         asn_mmio_state_pred bytes (term_var "s'")))
       ( term_var "result_mem_read" = term_union (memory_op_result bytes) KMemValue (term_var "w") ∗
         asn.match_bool (term_var "inv") (term_var "paddr" ↦ᵣ[ bytes ] term_var "w") (term_var "paddr" ↦ₘ[ bytes ] term_var "w")) ∗
       asn_cur_privilege (term_val ty_privilege Machine) ∗
       asn_pmp_entries (term_var "entries") }}
    with ["mmio" :: ty.bool; "inv" :: ty.bool; "entries" :: ty.list ty_pmpentry;
          "w" :: ty_bytes bytes; "s" :: ty_iostate].

  Definition sep_contract_pmp_mem_write {bytes} {H: restrict_bytes bytes} : SepContractFun (@pmp_mem_write bytes H) :=
    {{ asn.match_bool (term_var "mmio")
         (
          (asn_in_mmio bytes (term_var "paddr")) ∗
          term_var "paddr" != term_val ty_xlenbits mmioShutdownAddr ∗
          (term_binop bop.plus (term_unsigned (term_var "paddr")) (term_val ty.int (Z.of_nat bytes)) < (term_val ty.int (Z.of_N (bv.exp2 xlenbits)))) ∗
          (asn_mmio_trace_pred bytes) ∗
          (asn_mmio_state_pred bytes (term_var "s")) ∗
          (asn_mmio_event bytes (term_var "paddr") (term_var "data") (term_val ty_ioeventType IOWrite) (term_var "s") (term_var "s'"))
         )
         (∃ "w", term_var "paddr" ↦ₘ[ bytes ] term_var "w" ∗
          (term_val ty.int (Z.of_N minAddr) <= term_unsigned (term_var "paddr"))%asn ∗
          (term_binop bop.plus (term_unsigned (term_var "paddr")) (term_val ty.int (Z.of_nat bytes))) <= term_val ty.int (Z.of_N maxAddr)) ∗
       asn_cur_privilege (term_var "priv") ∗
       term_var "priv" = term_val ty_privilege Machine ∗
       asn_pmp_entries (term_var "entries") ∗
       asn_pmp_access (term_var "paddr") (term_get_slice_int (term_val ty.int (Z.of_nat bytes))) (term_var "entries") (term_var "priv") (term_var "typ") }}
      fn (@pmp_mem_write bytes H) ["paddr" :: ty_xlenbits; "data" :: ty_bytes bytes; "typ" :: ty_access_type; "priv" :: ty_privilege] (ty_memory_op_result 1)
    {{ "result_mem_write",
       term_var "result_mem_write" = term_union (memory_op_result 1) KMemValue (term_val ty_byte [bv 1]) ∗
       asn.match_bool (term_var "mmio")
         (asn_mmio_state_pred bytes (term_var "s'"))
         (term_var "paddr" ↦ₘ[ bytes ] term_var "data") ∗
       asn_cur_privilege (term_var "priv") ∗
       asn_pmp_entries (term_var "entries") }}
    with ["mmio" :: ty.bool; "entries" :: ty.list ty_pmpentry; "s" :: ty_iostate;
          "s'" :: ty_iostate].


  Definition sep_contract_mem_read {bytes} {H : restrict_bytes bytes} : SepContractFun (@mem_read bytes H) :=
    {{ asn.match_bool (term_var "mmio")
         (  asn_in_mmio bytes (term_var "paddr") ∗
            term_binop bop.plus (term_unsigned (term_var "paddr")) (term_val ty.int (Z.of_nat bytes)) < (term_val ty.int (Z.of_N (bv.exp2 xlenbits))) ∗
            asn_mmio_trace_pred bytes ∗
            asn_mmio_state_pred bytes (term_var "s") ∗
            asn_mmio_read_valid bytes (term_var "paddr") (term_var "s"))
         (  (term_val ty.int (Z.of_N minAddr) <= term_unsigned (term_var "paddr"))%asn ∗
            (term_binop bop.plus (term_unsigned (term_var "paddr")) (term_val ty.int (Z.of_nat bytes))) <= term_val ty.int (Z.of_N maxAddr) ∗
            asn.match_bool (term_var "inv") (term_var "paddr" ↦ᵣ[ bytes ] term_var "w") (term_var "paddr" ↦ₘ[ bytes ] term_var "w")) ∗
       asn_cur_privilege (term_val ty_privilege Machine) ∗
       asn_pmp_entries (term_var "entries") ∗
       asn_pmp_access (term_var "paddr") (term_get_slice_int (term_val ty.int (Z.of_nat bytes))) (term_var "entries") (term_val ty_privilege Machine) (term_var "typ") }}
      fn (@mem_read bytes H) ["typ" :: ty_access_type; "paddr" :: ty_xlenbits] (ty_memory_op_result bytes)
    {{ "result_mem_read",
       asn.match_bool (term_var "mmio")
         ( ∃ "s'", ∃ "v", (
           term_var "result_mem_read" = term_union (memory_op_result bytes) KMemValue (term_var "v") ∗
           asn_mmio_event bytes (term_var "paddr") (term_var "v") (term_val ty_ioeventType IORead) (term_var "s") (term_var "s'") ∗
           asn_mmio_state_pred bytes (term_var "s'")))
         ( term_var "result_mem_read" = term_union (memory_op_result bytes) KMemValue (term_var "w") ∗
           asn.match_bool (term_var "inv") (term_var "paddr" ↦ᵣ[ bytes ] term_var "w") (term_var "paddr" ↦ₘ[ bytes ] term_var "w")) ∗
       asn_cur_privilege (term_val ty_privilege Machine) ∗
       asn_pmp_entries (term_var "entries") }}
    with ["mmio" :: ty.bool; "inv" :: ty.bool; "entries" :: ty.list ty_pmpentry;
          "w" :: ty_bytes bytes; "s" :: ty_iostate].


  (* Access type `Write` needed here, as `mem_write_value` calls `pmp_mem_write` with this access type*)
  Definition sep_contract_mem_write_value {bytes} {H: restrict_bytes bytes} : SepContractFun (@mem_write_value bytes H) :=
    {{ asn.match_bool (term_var "mmio")
         (
           (asn_in_mmio bytes (term_var "paddr")) ∗
           term_var "paddr" != term_val ty_xlenbits mmioShutdownAddr ∗
             (term_binop bop.plus (term_unsigned (term_var "paddr")) (term_val ty.int (Z.of_nat bytes)) < (term_val ty.int (Z.of_N (bv.exp2 xlenbits)))) ∗
             (asn_mmio_state_pred bytes (term_var "s")) ∗
             (asn_mmio_trace_pred bytes) ∗
             (asn_mmio_event bytes (term_var "paddr") (term_var "value") (term_val ty_ioeventType IOWrite) (term_var "s") (term_var "s'"))
         )
         (∃ "w", term_var "paddr" ↦ₘ[ bytes ] term_var "w" ∗
          (term_val ty.int (Z.of_N minAddr) <= term_unsigned (term_var "paddr"))%asn ∗
          (term_binop bop.plus (term_unsigned (term_var "paddr")) (term_val ty.int (Z.of_nat bytes))) <= term_val ty.int (Z.of_N maxAddr)) ∗
       asn_cur_privilege (term_val ty_privilege Machine) ∗
       asn_pmp_entries (term_var "entries") ∗
       asn_pmp_access (term_var "paddr") (term_get_slice_int (term_val ty.int (Z.of_nat bytes))) (term_var "entries") (term_val ty_privilege Machine) (term_val ty_access_type Write) }}
      fn (@mem_write_value bytes H) ["paddr" :: ty_xlenbits; "value" :: ty_bytes bytes] (ty_memory_op_result 1)
    {{ "result_mem_write",
       term_var "result_mem_write" = term_union (memory_op_result 1) KMemValue (term_val ty_byte [bv 1]) ∗
       asn.match_bool (term_var "mmio")
         ((asn_mmio_trace_pred bytes) ∗ asn_mmio_state_pred bytes (term_var "s'"))
         (term_var "paddr" ↦ₘ[ bytes ] term_var "value") ∗
       asn_cur_privilege (term_val ty_privilege Machine) ∗
       asn_pmp_entries (term_var "entries") }}
    with ["mmio" :: ty.bool; "entries" :: ty.list ty_pmpentry; "s" :: ty_iostate;
          "s'" :: ty_iostate].


  Definition sep_contract_tick_pc : SepContractFun tick_pc :=
    {{ asn.chunk (chunk_ptsreg pc (term_var "ao")) ∗
       asn.chunk (chunk_ptsreg nextpc (term_var "an")) }}
      fn tick_pc [] ty.unit
    {{ "result_tick_pc",
       asn.chunk (chunk_ptsreg pc (term_var "an")) ∗
       asn.chunk (chunk_ptsreg nextpc (term_var "an")) ∗
       term_var "result_tick_pc" = term_val ty.unit tt }}
    with ["ao" :: ty_xlenbits; "an" :: ty_xlenbits].

  Definition sep_contract_within_phys_mem : SepContractFun within_phys_mem :=
    {{ let paddr_int : Term _ ty.int := term_unsigned (term_var "paddr") in
       (term_val ty.int (Z.of_N minAddr) <= paddr_int) ∗
         (term_binop bop.plus paddr_int (term_var "width")) <= term_val ty.int (Z.of_N maxAddr) }}
      fn within_phys_mem ["paddr" :: ty_xlenbits; "width" :: ty.int] ty.bool
    {{ "result_within_phys_mem",
       term_var "result_within_phys_mem" = term_val ty.bool true }}.

  Definition sep_contract_execute_EBREAK : SepContractFun execute_EBREAK :=
    RiscvPmpExecutor.Symbolic.Statistics.extend_postcond_with_debug sep_contract_execute_EBREAK.

  Definition contract_environment : SepContractEnv :=
    fun Δ τ f =>
      match f with
      | rX                         => Some sep_contract_rX
      | wX                         => Some sep_contract_wX
      | fetch                      => Some sep_contract_fetch_instr
      | @mem_read bytes H          => Some (@sep_contract_mem_read bytes H)
      | @mem_write_value bytes H   => Some (@sep_contract_mem_write_value bytes H)
      | tick_pc                    => Some sep_contract_tick_pc
      | @pmpCheck bytes H          => Some (@sep_contract_pmpCheck bytes H)
      | pmpCheckFrom0                  => Some sep_contract_pmpCheckFrom0
      | pmpCheckFrom1                  => Some sep_contract_pmpCheckFrom1
      | pmpCheckFrom2                  => Some sep_contract_pmpCheckFrom2
      | pmpCheckFrom3                  => Some sep_contract_pmpCheckFrom3
      | pmpCheckFrom4                  => Some sep_contract_pmpCheckFrom4
      | pmpCheckFrom5                  => Some sep_contract_pmpCheckFrom5
      | pmpCheckFrom6                  => Some sep_contract_pmpCheckFrom6
      | pmpCheckFrom7                  => Some sep_contract_pmpCheckFrom7
      | pmpCheckFrom8                  => Some sep_contract_pmpCheckFrom8
      | pmpCheckFrom9                  => Some sep_contract_pmpCheckFrom9
      | pmpCheckFrom10                 => Some sep_contract_pmpCheckFrom10
      | pmpCheckFrom11                 => Some sep_contract_pmpCheckFrom11
      | pmpCheckFrom12                 => Some sep_contract_pmpCheckFrom12
      | pmpCheckFrom13                 => Some sep_contract_pmpCheckFrom13
      | pmpCheckFrom14                 => Some sep_contract_pmpCheckFrom14
      | pmpCheckFrom15                 => Some sep_contract_pmpCheckFrom15
      | pmpCheckFrom16                 => Some sep_contract_pmpCheckFrom16
      | within_phys_mem            => Some sep_contract_within_phys_mem
      | pmpMatchAddr               => Some sep_contract_pmpMatchAddr
      | @pmp_mem_read bytes H      => Some (@sep_contract_pmp_mem_read bytes H)
      | @pmp_mem_write bytes H     => Some (@sep_contract_pmp_mem_write bytes H)
      | @checked_mem_read bytes H  => Some (@sep_contract_checked_mem_read bytes H)
      | @checked_mem_write bytes H => Some (@sep_contract_checked_mem_write bytes H)
      | execute_EBREAK            => Some sep_contract_execute_EBREAK
      | _                         => None
      end.

  Lemma linted_contract_environment :
    forall Δ τ (f : Fun Δ τ),
    match contract_environment f with
      | Some c => Linted c
      | None   => True
      end.
  Proof. intros ? ? []; try constructor. Qed.

  Definition sep_contract_read_ram {bytes} : SepContractFunX (read_ram bytes) :=
    {{ asn.match_bool (term_var "inv")  (term_var "paddr" ↦ᵣ[ bytes ] term_var "w") (term_var "paddr" ↦ₘ[ bytes ] term_var "w") }}
      fn (read_ram bytes) ["paddr" :: ty_xlenbits] (ty_bytes bytes)
    {{ "result_read_ram",
       asn.match_bool (term_var "inv")
       (term_var "paddr" ↦ᵣ[ bytes ] term_var "w") (term_var "paddr" ↦ₘ[ bytes ] term_var "w") ∗
          term_var "result_read_ram" = term_var "w" }}
    with ["inv" :: ty.bool; "w" :: ty_bytes bytes].

  Definition sep_contract_write_ram {bytes} : SepContractFunX (write_ram bytes) :=
    {{ ∃ "w", (asn.chunk (chunk_user (ptstomem bytes) [term_var "paddr"; term_var "w"])) }}
      fn (write_ram bytes) ["paddr" :: ty_word; "data" :: ty_bytes bytes] ty.bool
    {{ "result_write_ram", term_var "paddr" ↦ₘ[ bytes ] term_var "data" }}.

  (* Note; we define the contract like this, because it matches the PRE of
     `checked_mem_read`/`checked_mem_write` quite well. The RAM case takes the
     memory chunk of the access, owned or read-only, and gives it back: owning
     the bytes rules out MMIO (interp_ptsto contains ¬ withinMMIO), also for
     symbolic addresses. RAM bounds would not, as MMIO windows can lie inside
     the RAM range (Target.ram_mmio_windows). *)
  Definition sep_contract_within_mmio `(H : restrict_bytes bytes) : SepContractFunX (within_mmio H) :=
    {{ asn.match_bool (term_var "inv")
       (asn_in_mmio bytes (term_var "paddr") ∗
        term_binop bop.plus (term_unsigned (term_var "paddr")) (term_val ty.int (Z.of_nat bytes)) < (term_val ty.int (Z.of_N (bv.exp2 xlenbits))))
       (asn.match_bool (term_var "ro") (term_var "paddr" ↦ᵣ[ bytes ] term_var "w") (term_var "paddr" ↦ₘ[ bytes ] term_var "w")) }}
      fn (within_mmio H) ["paddr" :: ty_xlenbits] ty.bool
    {{ "result_is_within",
       term_var "result_is_within" = term_var "inv" ∗
       asn.match_bool (term_var "inv")
       (asn_in_mmio bytes (term_var "paddr") ∗
        term_binop bop.plus (term_unsigned (term_var "paddr")) (term_val ty.int (Z.of_nat bytes)) < (term_val ty.int (Z.of_N (bv.exp2 xlenbits))))
       (asn.match_bool (term_var "ro") (term_var "paddr" ↦ᵣ[ bytes ] term_var "w") (term_var "paddr" ↦ₘ[ bytes ] term_var "w")) }}
    with ["inv" :: ty.bool; "ro" :: ty.bool; "w" :: ty_bytes bytes].

  Definition sep_contract_mmio_read {bytes} {H: restrict_bytes bytes} : SepContractFunX (mmio_read H) :=
    {{ asn_in_mmio bytes (term_var "paddr") ∗
       asn_mmio_trace_pred bytes ∗
       asn_mmio_state_pred bytes (term_var "s") ∗
       asn_mmio_read_valid bytes (term_var "paddr") (term_var "s") }}
      fn (mmio_read H) ["paddr" :: ty_xlenbits] (ty_bytes bytes)
    {{ "result_read_mmio",
       ∃ "s'", (
         asn_mmio_event bytes (term_var "paddr") (term_var "result_read_mmio") (term_val ty_ioeventType IORead ) (term_var "s") (term_var "s'") ∗
         asn_mmio_state_pred bytes (term_var "s'")) ∗
       asn_in_mmio bytes (term_var "paddr") ∗
       asn_mmio_trace_pred bytes }}
    with ["s" :: ty_iostate].

  (* NOTE: if overflow is important, a no-overflow statement can be added to the `asn_mmio_checked_write` resource *)
  Definition sep_contract_mmio_write (bytes : nat) {H: restrict_bytes bytes} : SepContractFunX (mmio_write H) :=
    {{ asn_in_mmio bytes (term_var "paddr") ∗
       term_var "paddr" != term_val ty_xlenbits mmioShutdownAddr ∗
       asn_mmio_trace_pred bytes ∗
       asn_mmio_state_pred bytes (term_var "s") ∗
       asn_mmio_event bytes (term_var "paddr") (term_var "data") (term_val ty_ioeventType IOWrite) (term_var "s") (term_var "s'") }}
      fn (mmio_write H) ["paddr" :: ty_xlenbits; "data" :: ty_bytes bytes] ty.bool
    {{ "result_write_mmio",
       term_var "result_write_mmio" = term_val ty.bool true ∗
       asn_in_mmio bytes (term_var "paddr") ∗
       asn_mmio_trace_pred bytes ∗
       asn_mmio_state_pred bytes (term_var "s'") }}
    with ["s" :: ty_iostate; "s'" :: ty_iostate].

  Definition sep_contract_decode    : SepContractFunX decode :=
    {{ asn.chunk (chunk_user encodes_instr [term_var "bv"; term_var "instr"]) }}
      fn decode ["bv" :: ty_word] ty_ast
    {{ "result_decode", term_var "result_decode" = term_var "instr" }}
    with ["instr" :: ty_ast].

  Definition contract_environment_foreign : SepContractEnvEx :=
    fun Δ τ f =>
      match f with
      | read_ram bytes       => sep_contract_read_ram
      | write_ram bytes      => sep_contract_write_ram
      | within_mmio res      => sep_contract_within_mmio res
      | mmio_read res        => @sep_contract_mmio_read _ res
      | mmio_write res       => @sep_contract_mmio_write _ res
      | decode               => sep_contract_decode
      | externalWorldUpdates => sep_contract_externalWorldUpdates
      | powered_on           => RiscvPmpSpecification.sep_contract_powered_on
      end.

  Lemma linted_contract_environment_foreign :
    forall Δ τ (f : FunX Δ τ),
      Linted (contract_environment_foreign f).
  Proof.
    intros ? ? []; try constructor.
  Qed.

  Definition lemma_open_gprs : SepLemma open_gprs :=
    {{ ⊤ }}
      lem open_gprs []
    {{ ⊤ }}.

  Definition lemma_close_gprs : SepLemma close_gprs :=
    {{ ⊤ }}
      lem close_gprs []
    {{ ⊤ }}.

  Definition lemma_open_ptsto_instr : SepLemma open_ptsto_instr :=
    {{ asn.chunk (chunk_user ptstoinstr [term_var "paddr"; term_var "i"]) }}
      lem open_ptsto_instr ["paddr" :: ty_word]
    {{ ∃ "w", (asn.chunk (chunk_user (ptstomem bytes_per_word) [term_var "paddr"; term_var "w"]) ∗
       asn.chunk (chunk_user encodes_instr [term_var "w"; term_var "i"])) }}
    with ["i" :: ty_ast].

  Definition lemma_close_ptsto_instr : SepLemma close_ptsto_instr :=
    {{ asn.chunk (chunk_user (ptstomem bytes_per_word) [term_var "paddr"; term_var "w"]) ∗
       asn.chunk (chunk_user encodes_instr [term_var "w"; term_var "i"]) }}
      lem close_ptsto_instr ["paddr" :: ty_word; "w" :: ty_word]
    {{ asn.chunk (chunk_user ptstoinstr [term_var "paddr"; term_var "i"]) }}
    with ["i" :: ty_ast].

  Definition lemma_extract_pmp_ptsto bytes : SepLemma (extract_pmp_ptsto bytes) :=
    {{ ⊤ }} lem (extract_pmp_ptsto bytes) ["paddr" :: ty_xlenbits] {{ ⊤ }}.

  Definition lemma_return_pmp_ptsto bytes : SepLemma (return_pmp_ptsto bytes) :=
    {{ ⊤ }} lem (return_pmp_ptsto bytes) ["paddr" :: ty_xlenbits] {{ ⊤ }}.

  Definition map_wordwidth (w : WordWidth) : nat :=
    match w with
    | BYTE => 1
    | HALF => 2
    | WORD => 4 end.

  (* Use bounds Lemma to calculate bounds on truncation *)
  Local Lemma wordwidth_upper_bound widthh : IsTrue (map_wordwidth widthh * byte <=? bytes_per_word * byte)%nat.
  Proof. destruct widthh; now compute. Qed.
  Local Hint Resolve wordwidth_upper_bound : typeclass_instances.

  Import TermNotations.

   Definition lemma_environment : LemmaEnv :=
     fun Δ l =>
       match l with
       | open_gprs                    => lemma_open_gprs
       | close_gprs                   => lemma_close_gprs
       | open_ptsto_instr             => lemma_open_ptsto_instr
       | close_ptsto_instr            => lemma_close_ptsto_instr
       (* the variant tuned for block VCs; see Contracts.v *)
       | open_pmp_entries             => lemma_open_pmp_entries_lean
       | close_pmp_entries            => lemma_close_pmp_entries
       | extract_pmp_ptsto bytes      => lemma_extract_pmp_ptsto bytes
       | return_pmp_ptsto bytes       => lemma_return_pmp_ptsto bytes
       | close_mmio_write immm widthh => lemma_close_mmio_write immm widthh
      end.

   #[export] Instance riscvpmp_blockverif_specification : Specification :=
     {| CEnv   := contract_environment;
        CEnvEx := contract_environment_foreign;
        LEnv   := lemma_environment;
        fail_rule_pre := false;
     |}.

End RiscvPmpBlockVerifSpec.

Module RiscvPmpSpecVerif.
  (* Import RiscvPmpSpecification. *)
  Import RiscvPmpBlockVerifSpec.
  Import RiscvPmpExecutor.
  Import RiscvPmpExecutor.Symbolic.

  Notation "r '↦' val" := (chunk_ptsreg r val) (at level 79).

  Import ModalNotations.

  Definition ValidContractDebug {Δ τ} (f : Fun Δ τ) : Prop :=
    match CEnv f with
    | Some c => ValidContract c (FunDef f)
    | None => False
    end.

  Definition ValidContractWithFuelDebug {Δ τ} (fuel : nat) (f : Fun Δ τ) : Prop :=
    match CEnv f with
    | Some c => ValidContractWithFuel fuel c (FunDef f)
    | None => False
    end.

  Definition ValidContract {Δ τ} (f : Fun Δ τ) : Prop :=
    match CEnv f with
    | Some c => ValidContractReflect c (FunDef f)
    | None => False
    end.

  Definition ValidContractWithFuel {Δ τ} (fuel : nat) (f : Fun Δ τ) : Prop :=
    match CEnv f with
    | Some c => ValidContractReflectWithFuel fuel c (FunDef f)
    | None => False
    end.

  Lemma valid_execute_rX : ValidContract rX.
  Proof. vm_reflexivity. Qed.

  Lemma valid_execute_wX : ValidContract wX.
  Proof. vm_reflexivity. Qed.

  (* Import SymProp.notations. *)
  (* Set Printing Depth 200. *)
  (* Eval vm_compute in (postprocess (RiscvPmpBlockVerifExecutor.SHeapSpecM.vcgen RiscvPmpBlockVerifExecutor.default_config 1 *)
  (*            sep_contract_fetch_instr (FunDef fetch))). *)
  Lemma valid_execute_fetch : ValidContractDebug fetch.
  Proof. vm_compute. econstructor. cbn. intros. exists bv.zero. eauto. Qed.

  (* Lemma valid_execute_fetch_instr : SMut.ValidContract sep_contract_fetch_instr (FunDef fetch). *)
  (* Proof. compute. Admitted. *)

  Lemma valid_execute_tick_pc : ValidContract tick_pc.
  Proof. now vm_compute. Qed.

  Ltac symbolic_simpl :=
    apply validcontract_with_erasure_sound;
    vm_compute;
    constructor;
    cbn.

  Lemma valid_checked_mem_read {bytes} {H : restrict_bytes bytes} : ValidContractDebug (@checked_mem_read bytes H).
  Proof. destruct H; vm_compute; constructor; cbn; intros; eexists; eauto. Qed.

  Lemma valid_checked_mem_write {bytes} {H : restrict_bytes bytes} : ValidContractDebug (@checked_mem_write bytes H).
  Proof. destruct H; vm_compute; constructor; cbn; intros; eexists; eauto; constructor. Qed.

  Lemma valid_pmp_mem_read {bytes} {H : restrict_bytes bytes} : ValidContractDebug (@pmp_mem_read bytes H).
  Proof. destruct H; vm_compute; constructor; cbn; intros; split; intros; eauto. Qed.

  Lemma valid_pmp_mem_write {bytes} {H : restrict_bytes bytes} : ValidContractDebug (@pmp_mem_write bytes H).
  Proof. destruct H; vm_compute; constructor; cbn; intros; split; intros; eauto. Qed.

  Import Bitvector.bv.notations.

  Lemma valid_pmpMatchAddr : ValidContractDebug pmpMatchAddr.
  Proof.
    symbolic_simpl.
    intros; split; intros; bv_comp; auto.
    destruct (v + v0 <=ᵘ? v1)%bv eqn:?; bv_comp; auto.
  Qed.

  (* Pure lemmas for the pmpCheckFrom{i} chain. Each peels the head entry off a
     gen_pmp_access hypothesis, given the facts the executor collected about
     that entry (from pmpAddrRange and pmpMatchAddr's postcondition). *)
  Lemma pmp_match_addr_unfold (a w lo hi : Xlenbits) :
    pmp_match_addr a w (Some (lo, hi)) =
      if hi <ᵘ? lo then PMP_NoMatch
      else if ((bv.add a w <=ᵘ? lo) || (hi <=ᵘ? a))%bool then PMP_NoMatch
      else if ((lo <=ᵘ? a) && (bv.add a w <=ᵘ? hi))%bool then PMP_Match
      else PMP_PartialMatch.
  Proof. reflexivity. Qed.

  Lemma pmp_match_addr_nomatch_1 (a w lo hi : Xlenbits) :
    hi <ᵘ lo -> pmp_match_addr a w (Some (lo, hi)) = PMP_NoMatch.
  Proof.
    intros H. rewrite pmp_match_addr_unfold. rewrite (proj2 (bv.ultb_ult _ _) H).
    reflexivity.
  Qed.

  Lemma pmp_match_addr_nomatch_2 (a w lo hi : Xlenbits) :
    bv.add a w <=ᵘ lo -> pmp_match_addr a w (Some (lo, hi)) = PMP_NoMatch.
  Proof.
    intros H. rewrite pmp_match_addr_unfold. rewrite (proj2 (bv.uleb_ule _ _) H).
    now destruct (hi <ᵘ? lo).
  Qed.

  Lemma pmp_match_addr_nomatch_3 (a w lo hi : Xlenbits) :
    hi <=ᵘ a -> pmp_match_addr a w (Some (lo, hi)) = PMP_NoMatch.
  Proof.
    intros H. rewrite pmp_match_addr_unfold. rewrite (proj2 (bv.uleb_ule _ _) H). rewrite Bool.orb_true_r.
    now destruct (hi <ᵘ? lo).
  Qed.

  Lemma pmp_match_addr_partial_1 (a w lo hi : Xlenbits) :
    lo <=ᵘ hi -> lo <ᵘ bv.add a w -> a <ᵘ hi -> a <ᵘ lo ->
    pmp_match_addr a w (Some (lo, hi)) = PMP_PartialMatch.
  Proof.
    intros H1 H2 H3 H4.
    rewrite pmp_match_addr_unfold.
    rewrite (proj2 (bv.ultb_uge hi lo) H1).
    rewrite (proj2 (bv.uleb_ugt (bv.add a w) lo) H2).
    rewrite (proj2 (bv.uleb_ugt hi a) H3).
    rewrite (proj2 (bv.uleb_ugt lo a) H4).
    reflexivity.
  Qed.

  Lemma pmp_match_addr_partial_2 (a w lo hi : Xlenbits) :
    lo <=ᵘ hi -> lo <ᵘ bv.add a w -> a <ᵘ hi -> hi <ᵘ bv.add a w ->
    pmp_match_addr a w (Some (lo, hi)) = PMP_PartialMatch.
  Proof.
    intros H1 H2 H3 H4.
    rewrite pmp_match_addr_unfold.
    rewrite (proj2 (bv.ultb_uge hi lo) H1).
    rewrite (proj2 (bv.uleb_ugt (bv.add a w) lo) H2).
    rewrite (proj2 (bv.uleb_ugt hi a) H3).
    rewrite (proj2 (bv.uleb_ugt (bv.add a w) hi) H4).
    rewrite  Bool.andb_false_r.
    reflexivity.
  Qed.

  Lemma pmp_match_addr_match (a w lo hi : Xlenbits) :
    lo <=ᵘ hi -> lo <ᵘ bv.add a w -> lo <=ᵘ a -> a <ᵘ hi -> bv.add a w <=ᵘ hi ->
    pmp_match_addr a w (Some (lo, hi)) = PMP_Match.
  Proof.
    intros H1 H2 H3 H4 H5.
    rewrite pmp_match_addr_unfold.
    rewrite (proj2 (bv.ultb_uge hi lo) H1).
    rewrite (proj2 (bv.uleb_ugt (bv.add a w) lo) H2).
    rewrite (proj2 (bv.uleb_ugt hi a) H4).
    rewrite (proj2 (bv.uleb_ule lo a) H3).
    rewrite (proj2 (bv.uleb_ule (bv.add a w) hi) H5).
    reflexivity.
  Qed.

  Section PmpChain.
    Context {a w lo hi : Xlenbits} {cfg : Pmpcfg_ent} {es : list PmpEntryCfg}
            {p : Privilege} {acc : AccessType}.

    Lemma gen_pmp_access_cons :
      Gen_Pmp_access a w lo ((cfg, hi) :: es)%list p acc ->
      match pmp_match_addr a w (pmp_addr_range cfg hi lo) with
      | PMP_NoMatch      => Gen_Pmp_access a w hi es p acc
      | PMP_PartialMatch => False
      | PMP_Match        => decide_access_pmp_perm acc (pmp_get_perms cfg p) = true
      end.
    Proof.
      unfold Gen_Pmp_access, pmp_check_aux.
      cbn [pmp_check_rec].
      unfold pmp_match_entry; cbv zeta.
      destruct (pmp_match_addr a w (pmp_addr_range cfg hi lo));
        intros Hc; first [exact Hc | discriminate Hc].
    Qed.

    Lemma gen_pmp_access_cons_tor r :
      Gen_Pmp_access a w lo ((cfg, hi) :: es)%list p acc ->
      A cfg = TOR ->
      pmp_match_addr a w (Some (pmp_bound lo, pmp_bound hi)) = r ->
      match r with
      | PMP_NoMatch      => Gen_Pmp_access a w hi es p acc
      | PMP_PartialMatch => False
      | PMP_Match        => decide_access_pmp_perm acc (pmp_get_perms cfg p) = true
      end.
    Proof.
      intros H HA <-. apply gen_pmp_access_cons in H.
      now rewrite (pmp_addr_range_Some_TOR cfg hi lo HA) in H.
    Qed.

    Lemma gen_pmp_access_cons_off :
      Gen_Pmp_access a w lo ((cfg, hi) :: es)%list p acc ->
      A cfg = OFF ->
      Gen_Pmp_access a w hi es p acc.
    Proof.
      intros H HA. apply gen_pmp_access_cons in H.
      unfold pmp_addr_range in H. rewrite HA in H. exact H.
    Qed.

    Lemma gen_pmp_access_cons_nomatch_1 :
      Gen_Pmp_access a w lo ((cfg, hi) :: es)%list p acc ->
      A cfg = TOR ->
      pmp_bound hi <ᵘ pmp_bound lo ->
      Gen_Pmp_access a w hi es p acc.
    Proof.
      intros H HA H1.
      eapply gen_pmp_access_cons_tor with (r := PMP_NoMatch); [exact H | exact HA |].
      apply pmp_match_addr_nomatch_1; assumption.
    Qed.

    Lemma gen_pmp_access_cons_nomatch_2 :
      Gen_Pmp_access a w lo ((cfg, hi) :: es)%list p acc ->
      A cfg = TOR ->
      bv.add a w <=ᵘ pmp_bound lo ->
      Gen_Pmp_access a w hi es p acc.
    Proof.
      intros H HA H1.
      eapply gen_pmp_access_cons_tor with (r := PMP_NoMatch); [exact H | exact HA |].
      apply pmp_match_addr_nomatch_2; assumption.
    Qed.

    Lemma gen_pmp_access_cons_nomatch_3 :
      Gen_Pmp_access a w lo ((cfg, hi) :: es)%list p acc ->
      A cfg = TOR ->
      pmp_bound hi <=ᵘ a ->
      Gen_Pmp_access a w hi es p acc.
    Proof.
      intros H HA H1.
      eapply gen_pmp_access_cons_tor with (r := PMP_NoMatch); [exact H | exact HA |].
      apply pmp_match_addr_nomatch_3; assumption.
    Qed.

    Lemma gen_pmp_access_cons_partial_1 :
      Gen_Pmp_access a w lo ((cfg, hi) :: es)%list p acc ->
      A cfg = TOR ->
      pmp_bound lo <=ᵘ pmp_bound hi ->
      pmp_bound lo <ᵘ bv.add a w ->
      a <ᵘ pmp_bound hi ->
      a <ᵘ pmp_bound lo ->
      False.
    Proof.
      intros H HA H1 H2 H3 H4.
      eapply gen_pmp_access_cons_tor with (r := PMP_PartialMatch); [exact H | exact HA |].
      apply pmp_match_addr_partial_1; assumption.
    Qed.

    Lemma gen_pmp_access_cons_partial_2 :
      Gen_Pmp_access a w lo ((cfg, hi) :: es)%list p acc ->
      A cfg = TOR ->
      pmp_bound lo <=ᵘ pmp_bound hi ->
      pmp_bound lo <ᵘ bv.add a w ->
      a <ᵘ pmp_bound hi ->
      pmp_bound hi <ᵘ bv.add a w ->
      False.
    Proof.
      intros H HA H1 H2 H3 H4.
      eapply gen_pmp_access_cons_tor with (r := PMP_PartialMatch); [exact H | exact HA |].
      apply pmp_match_addr_partial_2; assumption.
    Qed.

    Lemma gen_pmp_access_cons_denied :
      Gen_Pmp_access a w lo ((cfg, hi) :: es)%list p acc ->
      A cfg = TOR ->
      pmp_bound lo <=ᵘ pmp_bound hi ->
      pmp_bound lo <ᵘ bv.add a w ->
      pmp_bound lo <=ᵘ a ->
      a <ᵘ pmp_bound hi ->
      bv.add a w <=ᵘ pmp_bound hi ->
      decide_access_pmp_perm acc (pmp_get_perms cfg p) = false ->
      False.
    Proof.
      intros H HA H1 H2 H3 H4 H5 Hd.
      assert (Hp : decide_access_pmp_perm acc (pmp_get_perms cfg p) = true).
      { eapply gen_pmp_access_cons_tor with (r := PMP_Match); [exact H | exact HA |].
        apply pmp_match_addr_match; assumption. }
      rewrite Hd in Hp. discriminate Hp.
    Qed.

  End PmpChain.

  (* Residual obligations of the chain: a gen_pmp_access for the next callee
     (the entry did not match), or False (the entry matched partially, or
     matched and denied the access). *)
  Ltac pmp_chain_close :=
    first [ eassumption
          | reflexivity
          | solve [ repeat match goal with b : bool |- _ => destruct b end;
                    reflexivity ] ].

  Ltac pmp_bv_contra :=
    repeat match goal with
      | H : _ <ᵘ _  |- _ => apply bv.ult_iff_unsigned_lt in H
      | H : _ <=ᵘ _ |- _ => apply bv.ule_iff_unsigned_le in H
      end;
    Lia.lia.

  Ltac pmp_perms_contra :=
    match goal with
    | H : Pmp_check_perms _ _ _ |- _ =>
        unfold Pmp_check_perms, decide_pmp_check_perms, pmp_check_RWX in H
    end;
    repeat match goal with b : bool |- _ => destruct b end;
    cbn in *; discriminate.

  Ltac pmp_chain_vc :=
    repeat match goal with
      | |- forall _, _ => intro
      | |- _ /\ _ => split
      | |- True => exact I
      | H : _ /\ _ |- _ => destruct H
      | H : _ \/ _ |- _ => destruct H
      end;
    bv_comp;
    repeat match goal with
      | H : negb _ = true |- _ => apply Bool.negb_true_iff in H
      end;
    subst;
    first
      [ solve [ eassumption ]
      | solve [ eapply gen_pmp_access_cons_off;       pmp_chain_close ]
      | solve [ eapply gen_pmp_access_cons_nomatch_1; pmp_chain_close ]
      | solve [ eapply gen_pmp_access_cons_nomatch_2; pmp_chain_close ]
      | solve [ eapply gen_pmp_access_cons_nomatch_3; pmp_chain_close ]
      | solve [ exfalso; eapply gen_pmp_access_cons_partial_1; pmp_chain_close ]
      | solve [ exfalso; eapply gen_pmp_access_cons_partial_2; pmp_chain_close ]
      | solve [ exfalso; eapply gen_pmp_access_cons_denied;    pmp_chain_close ]
      | solve [ exfalso; pmp_bv_contra ]
      | solve [ exfalso; pmp_perms_contra ] ].

  Lemma valid_pmpCheckFrom0 : ValidContractWithFuelDebug 4 pmpCheckFrom0.
  Proof.
    apply verification_condition_with_erasure_sound; vm_compute; reify_vc; cbn.
    all: pmp_chain_vc.
  Qed.

  Lemma valid_pmpCheckFrom1 : ValidContractWithFuelDebug 4 pmpCheckFrom1.
  Proof.
    apply verification_condition_with_erasure_sound; vm_compute; reify_vc; cbn.
    all: pmp_chain_vc.
  Qed.

  Lemma valid_pmpCheckFrom2 : ValidContractWithFuelDebug 4 pmpCheckFrom2.
  Proof.
    apply verification_condition_with_erasure_sound; vm_compute; reify_vc; cbn.
    all: pmp_chain_vc.
  Qed.

  Lemma valid_pmpCheckFrom3 : ValidContractWithFuelDebug 4 pmpCheckFrom3.
  Proof.
    apply verification_condition_with_erasure_sound; vm_compute; reify_vc; cbn.
    all: pmp_chain_vc.
  Qed.

  Lemma valid_pmpCheckFrom4 : ValidContractWithFuelDebug 4 pmpCheckFrom4.
  Proof.
    apply verification_condition_with_erasure_sound; vm_compute; reify_vc; cbn.
    all: pmp_chain_vc.
  Qed.

  Lemma valid_pmpCheckFrom5 : ValidContractWithFuelDebug 4 pmpCheckFrom5.
  Proof.
    apply verification_condition_with_erasure_sound; vm_compute; reify_vc; cbn.
    all: pmp_chain_vc.
  Qed.

  Lemma valid_pmpCheckFrom6 : ValidContractWithFuelDebug 4 pmpCheckFrom6.
  Proof.
    apply verification_condition_with_erasure_sound; vm_compute; reify_vc; cbn.
    all: pmp_chain_vc.
  Qed.

  Lemma valid_pmpCheckFrom7 : ValidContractWithFuelDebug 4 pmpCheckFrom7.
  Proof.
    apply verification_condition_with_erasure_sound; vm_compute; reify_vc; cbn.
    all: pmp_chain_vc.
  Qed.

  Lemma valid_pmpCheckFrom8 : ValidContractWithFuelDebug 4 pmpCheckFrom8.
  Proof.
    apply verification_condition_with_erasure_sound; vm_compute; reify_vc; cbn.
    all: pmp_chain_vc.
  Qed.

  Lemma valid_pmpCheckFrom9 : ValidContractWithFuelDebug 4 pmpCheckFrom9.
  Proof.
    apply verification_condition_with_erasure_sound; vm_compute; reify_vc; cbn.
    all: pmp_chain_vc.
  Qed.

  Lemma valid_pmpCheckFrom10 : ValidContractWithFuelDebug 4 pmpCheckFrom10.
  Proof.
    apply verification_condition_with_erasure_sound; vm_compute; reify_vc; cbn.
    all: pmp_chain_vc.
  Qed.

  Lemma valid_pmpCheckFrom11 : ValidContractWithFuelDebug 4 pmpCheckFrom11.
  Proof.
    apply verification_condition_with_erasure_sound; vm_compute; reify_vc; cbn.
    all: pmp_chain_vc.
  Qed.

  Lemma valid_pmpCheckFrom12 : ValidContractWithFuelDebug 4 pmpCheckFrom12.
  Proof.
    apply verification_condition_with_erasure_sound; vm_compute; reify_vc; cbn.
    all: pmp_chain_vc.
  Qed.

  Lemma valid_pmpCheckFrom13 : ValidContractWithFuelDebug 4 pmpCheckFrom13.
  Proof.
    apply verification_condition_with_erasure_sound; vm_compute; reify_vc; cbn.
    all: pmp_chain_vc.
  Qed.

  Lemma valid_pmpCheckFrom14 : ValidContractWithFuelDebug 4 pmpCheckFrom14.
  Proof.
    apply verification_condition_with_erasure_sound; vm_compute; reify_vc; cbn.
    all: pmp_chain_vc.
  Qed.

  Lemma valid_pmpCheckFrom15 : ValidContractWithFuelDebug 4 pmpCheckFrom15.
  Proof.
    apply verification_condition_with_erasure_sound; vm_compute; reify_vc; cbn.
    all: pmp_chain_vc.
  Qed.

  Lemma valid_pmpCheckFrom16 : ValidContractWithFuelDebug 4 pmpCheckFrom16.
  Proof.
    apply verification_condition_with_erasure_sound; vm_compute; reify_vc; cbn.
    all: pmp_chain_vc.
  Qed.

  Lemma valid_pmpCheck {bytes : nat} {H : restrict_bytes bytes} : ValidContractWithFuelDebug 4 (@pmpCheck bytes H).
  Proof.
    destruct H; apply verification_condition_with_erasure_sound; vm_compute; reify_vc; cbn.
    all: pmp_chain_vc.
  Qed.

  Lemma valid_mem_read {bytes} {H : restrict_bytes bytes} : ValidContractDebug (@mem_read bytes H).
  Proof.
    destruct H; vm_compute; constructor; cbn.
    1 - 3: intros; split; intros; eauto; split; intros; left; eexists; eauto.
  Qed.

  Lemma valid_mem_write_value {bytes} {H : restrict_bytes bytes} : ValidContractDebug (@mem_write_value bytes H).
  Proof.
    destruct H; vm_compute; constructor; cbn.
    1 - 3: intros; split; intros; eauto.
  Qed.

  Lemma valid_contract_within_phys_mem : ValidContractDebug within_phys_mem.
  Proof. symbolic_simpl. intros. Lia.lia. Qed.

  Lemma valid_contract_execute_EBREAK : ValidContractDebug execute_EBREAK.
  Proof. now symbolic_simpl. Qed.

  Lemma valid_contract : forall {Δ τ} (f : Fun Δ τ) (c : SepContract Δ τ),
      CEnv f = Some c ->
      ValidContract f ->
      Symbolic.ValidContract c (FunDef f).
  Proof.
    intros ? ? f c Hcenv Hvc.
    unfold ValidContract in Hvc.
    rewrite Hcenv in Hvc.
    apply Symbolic.validcontract_reflect_sound.
    apply Hvc.
  Qed.

  Lemma valid_contract_with_fuel_debug : forall {Δ τ} (fuel : nat) (f : Fun Δ τ) (c : SepContract Δ τ),
      CEnv f = Some c ->
      ValidContractWithFuelDebug fuel f ->
      Symbolic.ValidContractWithFuel fuel c (FunDef f).
  Proof.
    intros ? ? fuel f c Hcenv Hvc.
    unfold ValidContractWithFuelDebug in Hvc.
    now rewrite Hcenv in Hvc.
  Qed.

  Lemma valid_contract_debug : forall {Δ τ} (f : Fun Δ τ) (c : SepContract Δ τ),
      CEnv f = Some c ->
      ValidContractDebug f ->
      Symbolic.ValidContract c (FunDef f).
  Proof.
    intros ? ? f c Hcenv Hvc.
    unfold ValidContractDebug in Hvc.
    now rewrite Hcenv in Hvc.
  Qed.

  Lemma ValidContracts : forall {Δ τ} (f : Fun Δ τ) (c : SepContract Δ τ),
      CEnv f = Some c ->
      exists fuel, Symbolic.ValidContractWithFuel fuel c (FunDef f).
  Proof.
    intros.
    destruct f; try discriminate H; eexists.
    - refine (valid_contract _ H valid_execute_rX).
    - refine (valid_contract _ H valid_execute_wX).
    - refine (valid_contract _ H valid_execute_tick_pc).
    - refine (valid_contract_debug _ H valid_contract_within_phys_mem).
    - refine (valid_contract_debug _ H valid_mem_read).
    - refine (valid_contract_debug _ H valid_checked_mem_read).
    - refine (valid_contract_debug _ H valid_checked_mem_write).
    - refine (valid_contract_debug _ H valid_pmp_mem_read).
    - refine (valid_contract_debug _ H valid_pmp_mem_write).
    - refine (valid_contract_with_fuel_debug _ _ H valid_pmpCheck).
    - refine (valid_contract_with_fuel_debug _ _ H valid_pmpCheckFrom0).
    - refine (valid_contract_with_fuel_debug _ _ H valid_pmpCheckFrom1).
    - refine (valid_contract_with_fuel_debug _ _ H valid_pmpCheckFrom2).
    - refine (valid_contract_with_fuel_debug _ _ H valid_pmpCheckFrom3).
    - refine (valid_contract_with_fuel_debug _ _ H valid_pmpCheckFrom4).
    - refine (valid_contract_with_fuel_debug _ _ H valid_pmpCheckFrom5).
    - refine (valid_contract_with_fuel_debug _ _ H valid_pmpCheckFrom6).
    - refine (valid_contract_with_fuel_debug _ _ H valid_pmpCheckFrom7).
    - refine (valid_contract_with_fuel_debug _ _ H valid_pmpCheckFrom8).
    - refine (valid_contract_with_fuel_debug _ _ H valid_pmpCheckFrom9).
    - refine (valid_contract_with_fuel_debug _ _ H valid_pmpCheckFrom10).
    - refine (valid_contract_with_fuel_debug _ _ H valid_pmpCheckFrom11).
    - refine (valid_contract_with_fuel_debug _ _ H valid_pmpCheckFrom12).
    - refine (valid_contract_with_fuel_debug _ _ H valid_pmpCheckFrom13).
    - refine (valid_contract_with_fuel_debug _ _ H valid_pmpCheckFrom14).
    - refine (valid_contract_with_fuel_debug _ _ H valid_pmpCheckFrom15).
    - refine (valid_contract_with_fuel_debug _ _ H valid_pmpCheckFrom16).
    - refine (valid_contract_debug _ H valid_pmpMatchAddr).
    - refine (valid_contract_debug _ H valid_mem_write_value).
    - refine (valid_contract_debug _ H valid_execute_fetch).
    - refine (valid_contract_debug _ H valid_contract_execute_EBREAK).
  Qed.
End RiscvPmpSpecVerif.

Module RiscvPmpIrisInstanceWithContracts.

  Import RiscvPmpIrisPrelims RiscvPmpIrisBase.
  Import RiscvPmpIrisInstance.
  Import RiscvPmpBlockVerifSpec.
  Import RiscvPmpModel2.

  Import iris.bi.interface.
  Import iris.bi.big_op.
  Import iris.base_logic.lib.iprop.
  Import iris.program_logic.weakestpre.
  Import iris.program_logic.total_weakestpre.
  Import iris.base_logic.lib.gen_heap.
  Import iris.proofmode.string_ident.
  Import iris.proofmode.proofmode.

  Lemma read_ram_sound `{sailGS Σ} {rG : iostateG IOState Σ} {bytes} :
    TValidContractForeign RiscvPmpBlockVerifSpec.sep_contract_read_ram (read_ram bytes).
  Proof.
      intros Γ es δ ι Heq. cbn. destruct_syminstance ι.
      iIntros "H". cbn in *. iApply semTWP_foreign.
      iIntros (? ?) "(Hregs & % & Hmem & %Hmap & Htr)".
      iMod (fupd_mask_subseteq empty) as "Hclose"; auto. iModIntro.
      iIntros (res ? ? Hf). rewrite Heq in Hf. cbn in Hf. inversion Hf; subst.
      iMod "Hclose" as "_". destruct inv.
      - (* readonly case *)
        iDestruct "H" as "#H".
        iInv "H" as "Hptsto" "Hclose_ptsto".
        iDestruct (bi.later_mono _ _ (RiscvPmpModel2.fun_read_ram_works Hmap) with "[$Hptsto $Hmem]") as "#>%eq_fun_read_ram".
        iMod ("Hclose_ptsto" with "Hptsto") as "_". iModIntro.
        iFrame "Hregs Hmem Htr". iSplitR; first auto.
        iApply semTWP_val. iModIntro.
        now iFrame "H".
      - (* old case *)
        iModIntro.
        iPoseProof (RiscvPmpModel2.fun_read_ram_works Hmap with "[$H $Hmem]") as "%eq_fun_read_ram".
        iPoseProof (RiscvPmpModel2.mem_state_interp_not_modified $! Hmap with "Hmem Htr") as "Hmem".
        iFrame "Hregs Hmem". iApply semTWP_val. now iFrame "H".
  Qed.

  Lemma write_ram_sound `{sailGS Σ} {rG : iostateG IOState Σ} {bytes} :
    TValidContractForeign RiscvPmpBlockVerifSpec.sep_contract_write_ram (write_ram bytes).
  Proof.
    intros Γ es δ ι Heq. destruct_syminstance ι. cbn in *.
    iIntros "[%w H]". iApply semTWP_foreign.
    iIntros (? ?) "(Hregs & % & Hmem & %Hmap & Htr)".
    iMod (fupd_mask_subseteq empty) as "Hclose"; auto. iModIntro.
    iIntros (res ? ? Hf). rewrite Heq in Hf. cbn in Hf. inversion Hf; subst.
    iMod "Hclose" as "_".
    iMod (RiscvPmpModel2.fun_write_ram_works with "[$H $Hmem $Htr]") as "[$ H]"; auto.
    rewrite semTWP_val. now iFrame "Hregs H".
 Qed.

  Lemma mmio_read_sound `{!sailGS Σ} {rG : iostateG IOState Σ} `(rB: restrict_bytes bytes) :
    TValidContractForeign (@RiscvPmpBlockVerifSpec.sep_contract_mmio_read _ rB) (mmio_read rB).
  Proof.
    intros Γ es δ ι Heq. destruct_syminstance ι. cbn in *.
    iIntros "([%Hmmio _] & #Hinv & Hstf & [%Hrv _])".
    iApply semTWP_foreign.
    iIntros (? ?) "[Hregs [%a (Hmem & %Hmap & Htra)]]".
    iInv "Hinv" as ">(%σ & %t & Htrf & Hsta & %Hpred & Hio)" "Hclose".
    iDestruct (trace.trace_full_frag_eq with "Htra Htrf") as "%Heqt".
    iDestruct (iostate.iost_full_frag_eq with "Hsta Hstf") as "%Heqs". subst.
    destruct bytes as [|bytes1]; first (destruct Hmmio; lia).
    destruct (is_reg_access paddr (S bytes1)) eqn:Hreg.
    - (* The IO register: the read returns the RAM word, whose low bit is the
         state (the coupling in the invariant). *)
      pose proof Hreg as Hreg'.
      apply is_reg_access_spec in Hreg as [-> Hlen].
      assert (bytes1 = 3) as -> by (unfold ioRegLen, bytes_per_word in Hlen; lia).
      iDestruct "Hio" as (v) "[Hcell %Hcoup]".
      iPoseProof (RiscvPmpModel2.fun_read_ram_works_mmio (bytes := 4) Hmap with "[$Hcell $Hmem]") as "%Hrd".
      set (ev := {| event_type := IORead; event_addr := ioRegBase; event_nbbytes := 4; event_contents := v |}).
      assert (Hrm : fun_read_mmio μ 4 ioRegBase = (memory_append_trace μ ev, v)).
      { cbn [fun_read_mmio]. rewrite Hreg' Hrd. reflexivity. }
      assert (Hev : @Mmio_event_prot 4 ioRegBase v IORead s s).
      { unfold Mmio_event_prot.
        eapply IORreg; [ reflexivity | split; reflexivity | exact Hcoup | reflexivity ]. }
      iMod (trace.trace_update _ _ (cons ev _) with "[$Htra $Htrf]") as "[Htra Htrf]".
      iMod ("Hclose" with "[Htrf Hsta Hcell]") as "_".
      { iNext. iExists (bv2s s), _. iFrame "Htrf Hsta". iSplitR.
        - iPureIntro. econstructor; [ exact Hev | exact Hpred ].
        - iExists v. iFrame "Hcell". iPureIntro. exact Hcoup. }
      iMod (fupd_mask_subseteq empty) as "Hclose"; auto. iModIntro.
      unfold mem_state_interp.
      iIntros (res ? ? Hf). rewrite Heq in Hf. cbn - [fun_read_mmio] in Hf.
      rewrite Hrm in Hf. cbv beta iota zeta in Hf. inversion Hf; subst.
      iMod "Hclose" as "_". iModIntro.
      iSplitL "Hregs Hmem Htra".
      { iFrame "Hregs". iExists _. iFrame "Hmem Htra". iPureIntro. exact Hmap. }
      rewrite semTWP_val. iModIntro.
      iFrame "Hstf Hinv". iPureIntro. intuition.
    - (* Any other address: the abstract device. A read of the button byte
         records its events (IORbtn); any other read leaves the state alone
         (IOR), and it does not touch the button byte (Mmio_read_valid). *)
      assert (Hnreg : ¬ (paddr = ioRegBase ∧ S bytes1 = ioRegLen)).
      { intros Hr%is_reg_access_spec. congruence. }
      destruct (state_tra_read (memory_state μ) paddr (S bytes1)) as [st' rv] eqn:Hdev.
      set (ev := {| event_type := IORead; event_addr := paddr; event_nbbytes := S bytes1; event_contents := rv |}).
      assert (Hrm : fun_read_mmio μ (S bytes1) paddr
                    = (memory_append_trace (memory_update_state μ st') ev, rv)).
      { cbn [fun_read_mmio]. rewrite Hreg Hdev. reflexivity. }
      iMod (trace.trace_update _ _ (cons ev _) with "[$Htra $Htrf]") as "[Htra Htrf]".
      destruct (is_rx_access paddr (S bytes1)) eqn:Hrx.
      + (* The button byte. *)
        apply is_rx_access_spec in Hrx as [Hpa Hlen].
        assert (bytes1 = 0) as -> by lia.
        assert (Hev : @Mmio_event_prot 1 paddr rv IORead s (s2bv (io_fold (bv2s s) rv))).
        { unfold Mmio_event_prot.
          eapply IORbtn; [ reflexivity | split; [ exact Hpa | reflexivity ] | apply bv2s_s2bv ]. }
        iMod (iostate.state_update _ _ (bv2s (s2bv (io_fold (bv2s s) rv))) with "[$Hsta $Hstf]")
          as "[Hsta Hstf]".
        iDestruct "Hio" as (v) "[Hcell %Hc]".
        iMod ("Hclose" with "[Htrf Hsta Hcell]") as "_".
        { iNext. iExists (bv2s (s2bv (io_fold (bv2s s) rv))), _. iFrame "Htrf Hsta". iSplitR.
          - iPureIntro. econstructor; [ exact Hev | exact Hpred ].
          - iExists v. iFrame "Hcell". iPureIntro. rewrite bv2s_s2bv. exact Hc. }
        iMod (fupd_mask_subseteq empty) as "Hclose"; auto. iModIntro.
        unfold mem_state_interp.
        iIntros (res ? ? Hf). rewrite Heq in Hf. cbn - [fun_read_mmio] in Hf.
        rewrite Hrm in Hf. cbv beta iota zeta in Hf. inversion Hf; subst.
        iMod "Hclose" as "_". iModIntro.
        iSplitL "Hregs Hmem Htra".
        { iFrame "Hregs". iExists _. iFrame "Hmem Htra". iPureIntro. exact Hmap. }
        rewrite semTWP_val. iModIntro.
        iFrame "Hstf Hinv". iPureIntro. intuition.
      + (* Anything else: the read misses the button byte. *)
        assert (Hdis : rx_disjoint paddr (S bytes1) = true).
        { change (orb (is_rx_access paddr (S bytes1)) (rx_disjoint paddr (S bytes1)) = true) in Hrv.
          rewrite Hrx in Hrv. exact Hrv. }
        assert (Hev : @Mmio_event_prot (S bytes1) paddr rv IORead s s).
        { unfold Mmio_event_prot. eapply IOR; [ reflexivity | exact Hnreg | exact Hdis | reflexivity ]. }
        iMod ("Hclose" with "[Htrf Hsta Hio]") as "_".
        { iNext. iExists (bv2s s), _. iFrame "Htrf Hsta Hio". iPureIntro.
          econstructor; [ exact Hev | exact Hpred ]. }
        iMod (fupd_mask_subseteq empty) as "Hclose"; auto. iModIntro.
        unfold mem_state_interp.
        iIntros (res ? ? Hf). rewrite Heq in Hf. cbn - [fun_read_mmio] in Hf.
        rewrite Hrm in Hf. cbv beta iota zeta in Hf. inversion Hf; subst.
        iMod "Hclose" as "_". iModIntro.
        iSplitL "Hregs Hmem Htra".
        { iFrame "Hregs". iExists _. iFrame "Hmem Htra". iPureIntro. exact Hmap. }
        rewrite semTWP_val. iModIntro.
        iFrame "Hstf Hinv". iPureIntro. intuition.
  Qed.

  Lemma mmio_write_sound `{!sailGS Σ} {rG : iostateG IOState Σ} `(rB: restrict_bytes bytes) :
    TValidContractForeign (@RiscvPmpBlockVerifSpec.sep_contract_mmio_write _ rB) (mmio_write rB).
  Proof.
    intros Γ es δ ι Heq. destruct_syminstance ι. cbn in *.
    iIntros "([%Hmmio _] & [%Hneq _] & #Hinv & Hstf & [%Hstate _])". iApply semTWP_foreign.
    iIntros (? ?) "[Hregs [%a (Hmem & %Hmap & Htra)]]".
    iInv "Hinv" as ">(%ss & %t & Htrf & Hsta & %Hpred & Hio)" "Hclose".
    iDestruct (trace.trace_full_frag_eq with "Htra Htrf") as "%Heqt". subst.
    iDestruct (iostate.iost_full_frag_eq with "Hsta Hstf") as "%Heqs". subst.
    destruct bytes as [|bytes1]; first (destruct Hmmio; lia).
    set (ev := {| event_type := IOWrite; event_addr := paddr; event_nbbytes := S bytes1; event_contents := data |}).
    assert (Hprot : impl_mmio_event_prot ev (bv2s s) (bv2s s')) by exact Hstate.
    assert (Hnsd : ¬ isShutdownAddr paddr) by exact Hneq.
    iMod (trace.trace_update _ _ (cons ev _) with "[$Htra $Htrf]") as "[Htra Htrf]".
    iMod (iostate.state_update _ _ (bv2s s') with "[$Hsta $Hstf]") as "[Hsta Hstf]".
    destruct (is_reg_access paddr (S bytes1)) eqn:Hreg.
    - (* The IO register: the write goes to the RAM word and sets the state. *)
      pose proof Hreg as Hreg'.
      apply is_reg_access_spec in Hreg as [-> Hlen].
      assert (bytes1 = 3) as -> by (unfold ioRegLen, bytes_per_word in Hlen; lia).
      assert (Hs' : bv2s s' = io_idle (decision_of_word data)).
      { exact (proj2 (@mmio_event_prot_write_reg ev (bv2s s) (bv2s s') eq_refl (conj eq_refl eq_refl) Hprot)). }
      iDestruct "Hio" as (v) "[Hcell _]".
      iMod (RiscvPmpModel2.fun_write_ram_works_mmio _ _ data Hmap with "[$Hcell $Hmem]")
        as (memmap') "(%Hmap' & Hmem & Hcell)".
      iMod ("Hclose" with "[Htrf Hsta Hcell]") as "_".
      { iNext. iExists (bv2s s'), _. iFrame "Htrf Hsta". iSplitR.
        - iPureIntro. econstructor; [ exact Hprot | exact Hpred ].
        - iExists data. iFrame "Hcell". iPureIntro. rewrite Hs'. reflexivity. }
      assert (Hw : @fun_handle_write_mmio μ 4 ioRegBase data
                   = (true, memory_append_trace (fun_write_ram μ 4 ioRegBase data) ev)).
      { cbn [fun_handle_write_mmio].
        destruct (decide (isShutdownAddr ioRegBase)) as [Hsd|_]; [contradiction|].
        cbn [fun_write_mmio]. rewrite Hreg'. reflexivity. }
      assert (Htr : memory_trace (memory_append_trace (fun_write_ram μ 4 ioRegBase data) ev)
                    = ev :: memory_trace μ).
      { cbn [memory_append_trace memory_update_trace memory_trace].
        rewrite fun_write_ram_trace. reflexivity. }
      iMod (fupd_mask_subseteq empty) as "Hclose"; auto. iModIntro.
      unfold mem_state_interp.
      iIntros (res ? ? Hf). rewrite Heq in Hf. cbn - [fun_handle_write_mmio] in Hf.
      rewrite Hw in Hf. cbv beta iota zeta in Hf. inversion Hf; subst.
      iMod "Hclose" as "_". iModIntro.
      iSplitL "Hregs Hmem Htra".
      { iFrame "Hregs". iExists memmap'. iFrame "Hmem". iSplitR; first (iPureIntro; exact Hmap').
        rewrite Htr. iFrame "Htra". }
      rewrite semTWP_val. iModIntro.
      iFrame "Hstf Hinv". iPureIntro. intuition.
    - (* Any other address: the abstract device; the state does not change. *)
      assert (Hnreg : ¬ (paddr = ioRegBase ∧ S bytes1 = ioRegLen)).
      { intros Hr%is_reg_access_spec. congruence. }
      assert (Hss : bv2s s = bv2s s').
      { exact (@mmio_event_prot_write_nonreg ev (bv2s s) (bv2s s') eq_refl Hnreg Hprot). }
      iMod ("Hclose" with "[Htrf Hsta Hio]") as "_".
      { iNext. iExists (bv2s s'), _. iFrame "Htrf Hsta". iSplitR.
        - iPureIntro. econstructor; [ exact Hprot | exact Hpred ].
        - rewrite -Hss. iFrame "Hio". }
      assert (Hw : @fun_handle_write_mmio μ (S bytes1) paddr data
                   = (true, memory_append_trace
                              (memory_update_state μ (state_tra_write (memory_state μ) paddr (S bytes1) data)) ev)).
      { cbn [fun_handle_write_mmio].
        destruct (decide (isShutdownAddr paddr)) as [Hsd|_]; [contradiction|].
        cbn [fun_write_mmio]. rewrite Hreg. reflexivity. }
      iMod (fupd_mask_subseteq empty) as "Hclose"; auto. iModIntro.
      unfold mem_state_interp.
      iIntros (res ? ? Hf). rewrite Heq in Hf. cbn - [fun_handle_write_mmio] in Hf.
      rewrite Hw in Hf. cbv beta iota zeta in Hf. inversion Hf; subst.
      iMod "Hclose" as "_". iModIntro.
      iSplitL "Hregs Hmem Htra".
      { iFrame "Hregs". iExists _. iFrame "Hmem Htra". iPureIntro. exact Hmap. }
      rewrite semTWP_val. iModIntro.
      iFrame "Hstf Hinv". iPureIntro. intuition.
  Qed.

  Lemma decode_sound `{sailGS Σ} {rG : iostateG IOState Σ} :
    TValidContractForeign RiscvPmpBlockVerifSpec.sep_contract_decode RiscvPmpProgram.decode.
  Proof.
    intros Γ es δ ι Heq. destruct_syminstance ι. cbn in *.
    iIntros "%Hdecode". iApply semTWP_foreign.
    iIntros (? ?) "[Hregs [% (Hmem & %Hmap & Htr)]]".
    iMod (fupd_mask_subseteq empty) as "Hclose"; auto. iModIntro.
    iIntros (? ? ? Hf). iMod "Hclose" as "_".
    rewrite Heq in Hf. cbn in Hf. inversion Hf; subst.
    iPoseProof (RiscvPmpModel2.mem_state_interp_not_modified $! Hmap with "Hmem Htr") as "Hmem".
    rewrite semTWP_val. now iFrame "Hregs Hmem".
  Qed.

  Lemma within_mmio_sound `{!sailGS Σ} {rG : iostateG IOState Σ} `(rB: restrict_bytes bytes):
    TValidContractForeign (RiscvPmpBlockVerifSpec.sep_contract_within_mmio rB) (RiscvPmpProgram.within_mmio rB).
  Proof.
    intros Γ es δ ι Heq. destruct_syminstance ι. cbn in *.
    iIntros "Hpre". iApply semTWP_foreign.
    iIntros (? ?) "(Hregs & Hmem)".
    iMod (fupd_mask_subseteq empty) as "Hclose"; auto. iModIntro.
    iIntros (? ? ? Hf). rewrite Heq in Hf. cbn in Hf. inversion Hf; subst.
    rewrite semTWP_val. iMod "Hclose" as "_". iFrame "Hregs Hmem".
    rewrite /fun_within_mmio.
    destruct inv; [|destruct ro].
    - (* MMIO *)
      iDestruct "Hpre" as "([%Hlft _] & [%Hrght _])".
      rewrite bool_decide_true //.
    - (* RAM, read-only: the invariant holds the bytes *)
      iDestruct "Hpre" as "#Hpre".
      iMod (interp_ptstomem_readonly_not_mmio with "Hpre") as %Hnm.
      rewrite bool_decide_false; last tauto. repeat iModIntro. cbn.
      now iFrame "Hpre".
    - (* RAM, owned *)
      iDestruct (interp_ptstomem_not_mmio with "Hpre") as "[Hpre %Hnm]".
      rewrite bool_decide_false; last tauto. repeat iModIntro. cbn.
      now iFrame "Hpre".
  Qed.

  Lemma externalWorldUpdates_sound `{sailGS Σ} {rG : iostateG IOState Σ} :
    TValidContractForeign RiscvPmpSpecification.sep_contract_externalWorldUpdates externalWorldUpdates.
  Proof.
    intros Γ es δ ι Heq. destruct_syminstance ι. cbn.
    iIntros "Hmip". cbn in *. iApply semTWP_foreign.
    iIntros (? ?) "(Hregs & Hmem)".
    iMod (fupd_mask_subseteq empty) as "Hclose"; auto.
    iModIntro.
    iIntros (res ? ? Hf). rewrite Heq in Hf. cbn in Hf.
    (* unfold fun_externalWorldUpdates in Hf. *)
    (* destruct state_tra_world_updates as (vmip' , s'). *)
    inversion Hf; subst.
    iMod (reg_update γ mip vmip _ with "Hregs Hmip") as "[Hregs Hmip]".
    iMod "Hclose" as "_". iModIntro. iFrame "Hregs Hmem".
    iApply semTWP_val.
    iModIntro; now iSplitL; first now iExists _.
  Qed.

  Lemma powered_on_sound `{sailGS Σ} {rG : iostateG IOState Σ} :
    TValidContractForeign RiscvPmpSpecification.sep_contract_powered_on powered_on.
  Proof.
    intros Γ es δ ι Heq. destruct_syminstance ι. cbn.
    now iIntros "[%HFalse _]".
  Qed.

  Lemma TforeignSemBlockVerif `{sailGS Σ} {rG : iostateG IOState Σ} : TForeignSem.
    intros Δ τ f; destruct f; cbn;
      eauto using read_ram_sound, write_ram_sound, mmio_read_sound, mmio_write_sound, within_mmio_sound, decode_sound, externalWorldUpdates_sound, powered_on_sound.
  Qed.

  Lemma foreignSemBlockVerif `{sailGS Σ} {rG : iostateG IOState Σ} : ForeignSem.
  Proof. apply (TForeignSem_ForeignSem TforeignSemBlockVerif). Qed.

  Ltac destruct_syminstance ι :=
    (* Contracts written with the contract notations have a logic variable
       context that is only a list after computation. *)
    lazymatch type of ι with
    | Env ?D ?Σ => let Σ' := eval cbn in Σ in change (Env D Σ') in ι
    | _ => idtac
    end;
    repeat
      match type of ι with
      | Env _ (ctx.snoc _ (MkB ?s _)) =>
          string_to_ident_cps s
            ltac:(fun id =>
                    let fr := fresh id in
                    destruct (env.view ι) as [ι fr];
                    destruct_syminstance ι)
      | Env _ ctx.nil => destruct (env.view ι)
      | _ => idtac
      end.

  Lemma open_ptsto_instr_sound `{sailGS Σ} {rG : iostateG IOState Σ} :
    ValidLemma RiscvPmpBlockVerifSpec.lemma_open_ptsto_instr.
  Proof.
    intros ι; destruct_syminstance ι; cbn.
    iIntros "[%w (Hptsto & Henc )]".
    iExists w.
    now iFrame.
  Qed.

  Lemma close_ptsto_instr_sound `{sailGS Σ} {rG : iostateG IOState Σ} :
    ValidLemma RiscvPmpBlockVerifSpec.lemma_close_ptsto_instr.
  Proof.
    intros ι; destruct_syminstance ι; cbn.
    iIntros "(Hptsto & Henc )".
    iExists w.
    now iFrame.
  Qed.

  Lemma open_pmp_entries_sound `{sailGS Σ} {rG : iostateG IOState Σ} :
    ValidLemma RiscvPmpSpecification.lemma_open_pmp_entries_lean.
  Proof.
    intros ι; destruct_syminstance ι; cbn.
    rewrite pmp_entries_ptsto.
    iIntros "(% & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & -> & e1 & e2 & e3 & e4 & e5 & e6 & e7 & e8 & e9 & e10 & e11 & e12 & e13 & e14 & e15 & e16 & e17 & e18 & e19 & e20 & e21 & e22 & e23 & e24 & e25 & e26 & e27 & e28 & e29 & e30 & e31 & e32)".
    repeat iExists _.
    now iFrame "e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 e32".
  Qed.

  Lemma close_pmp_entries_sound `{sailGS Σ} {rG : iostateG IOState Σ} :
    ValidLemma RiscvPmpSpecification.lemma_close_pmp_entries.
  Proof. intros ι; destruct_syminstance ι; cbn; auto. Qed.

  Lemma lemSemBlockVerif `{sailGS Σ} {rG : iostateG IOState Σ} : LemmaSem.
  Proof.
    intros Δ []; cbn - [ValidLemma];
      first [ apply open_pmp_entries_sound
            | apply close_pmp_entries_sound
            | apply open_ptsto_instr_sound
            | apply close_ptsto_instr_sound
            | intros ι; destruct_syminstance ι; now iIntros "_" ].
  Qed.

  Import RiscvPmpBlockVerifSpec.

  Lemma TcontractsSound `{sailGS Σ} {rG : iostateG IOState Σ} : ⊢ TValidContractEnvSem CEnv.
  Proof.
    apply (tsound TforeignSemBlockVerif lemSemBlockVerif).
    intros Γ τ f c Heq.
    pose proof (RiscvPmpSpecVerif.ValidContracts f Heq) as [fuel Hvc].
    eapply shallow_vcgen_fuel_soundness, symbolic_vcgen_fuel_soundness.
    eauto.
  Qed.

  Lemma TValidContractEnvSem_ValidContractEnvSem `{sailGS Σ} {rG : iostateG IOState Σ} :
    TValidContractEnvSem CEnv ⊢
    ValidContractEnvSem CEnv.
  Proof.
    unfold TValidContractEnvSem, TValidContractEnvN, HasValidContract, ValidContractEnvSem.
    iIntros "H" (σs σ f). iSpecialize ("H" $! (callgraph.mkNode f)). simpl.
    destruct (contract_environment f) eqn:Ef; auto.
    iApply TValidContractSem_ValidContractSem.
    iApply "H". iPureIntro.
    destruct f; try discriminate Ef; typeclasses eauto.
  Qed.

  Lemma contractsSound `{sailGS Σ} {rG : iostateG IOState Σ} : ⊢ ValidContractEnvSem CEnv.
  Proof.
    iApply (TValidContractEnvSem_ValidContractEnvSem $! TcontractsSound).
  Qed.

End RiscvPmpIrisInstanceWithContracts.
