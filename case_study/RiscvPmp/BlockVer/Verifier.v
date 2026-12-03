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

(* The RISC-V PMP instance of the generic block verifier
   (theories/MicroSail/BlockVerifier.v).

   One step runs the body of the fetch-decode-execute loop. Its prologue gives
   it the pc, the instruction in memory at the pc, and the nextpc register; the
   epilogue takes them back, with pc and nextpc both at the new pc value. The
   next instruction of a block lives [bv_instrsize] bytes further.

   The relational proofs are generic (MicroSail/BlockVerifierRefine.v), given
   that [snext_pc] refines [cnext_pc_m]. The soundness proofs are in
   PartialVerifier.v and TotalVerifier.v. *)

From Stdlib Require Import
     Classes.Morphisms
     Lists.List
     Relations.Relation_Definitions
     Strings.String.
From Katamaran Require Import
     Notations
     Bitvector
     Refinement.Monads
     Sep.Hoare
     Symbolic.Worlds
     Symbolic.Propositions
     MicroSail.ShallowExecutor
     MicroSail.SymbolicExecutor
     MicroSail.RefineExecutor
     MicroSail.Soundness
     MicroSail.BlockVerifier
     MicroSail.BlockVerifierRefine
     RiscvPmp.BlockVer.Spec
     RiscvPmp.Logic
     RiscvPmp.Machine
     RiscvPmp.Sig.

Set Implicit Arguments.
Import ctx.notations.
Import ctx.resolution.
Import env.notations.
Import ListNotations.
Open Scope string_scope.
Open Scope ctx_scope.

Module RiscvPmpBlockVerifKit <: BlockVerifierKit RiscvPmpBase RiscvPmpSignature
                                  RiscvPmpProgram RiscvPmpProgramLogic.
  Import RiscvPmpProgram.
  Import RiscvPmpProgramLogic.
  Import ModalNotations.
  Import asn.notations.

  Definition Instr : Set := AST.
  Definition ty_pc : Ty := ty_xlenbits.
  Definition a_var : LVar := "a".
  Definition an_var : LVar := "an".

  Definition instr_ctx : PCtx := [ctx].
  Definition instr_ret : Ty := ty.unit.
  Definition instr_stm : Stm instr_ctx instr_ret := FunDef loop_body.
  Definition instr_args (i : Instr) : CStore instr_ctx := [env].

  Definition instr_prologue (i : Instr) : Assertion [a_var∷ty_pc] :=
    pc     ↦ term_var "a" ∗
    asn.chunk (chunk_user ptstoinstr [term_var "a"; term_val ty_ast i]) ∗
    asn.exist "an" ty_xlenbits (nextpc ↦ term_var "an").

  Definition instr_epilogue (i : Instr) : Assertion [a_var∷ty_pc; an_var∷ty_pc] :=
    pc     ↦ term_var "an" ∗
    asn.chunk (chunk_user ptstoinstr [term_var "a"; term_val ty_ast i]) ∗
    nextpc ↦ term_var "an".

  Definition snext_pc {M : TYPE -> TYPE} {sm : SHeapSpecM.SHeapSpecM M} :
    ⊢ STerm ty_pc -> M (STerm ty_pc) :=
    fun w a => SHeapSpecM.pure (A := STerm ty_pc)
                 (term_binop bop.bvadd a (term_val ty_word bv_instrsize)).

  Definition cnext_pc (a : Val ty_pc) : Val ty_pc :=
    bv.add a bv_instrsize.
  Definition cnext_pc_m {M : Type -> Type} {cm : CHeapSpecM.CHeapSpecM M}
    (a : Val ty_pc) : M (Val ty_pc) :=
    CHeapSpecM.pure (cnext_pc a).
  Lemma mon_cnext_pc_m {M : Type -> Type} {cm : CHeapSpecM.CHeapSpecM M}
    {RM : forall {A}, relation A -> relation (M A)}
    {mm : MHeapSpecM.MHeapSpecM M (@RM)} (a : Val ty_pc) :
    Proper (RM eq) (cnext_pc_m a).
  Proof. unfold cnext_pc_m. solve_monotonic. Qed.

  Definition blockver_spec : Specification :=
    RiscvPmpBlockVerifSpec.riscvpmp_blockverif_specification.
  Definition inline_fuel : nat := 10.

End RiscvPmpBlockVerifKit.

Module RiscvPmpBlockVerifier :=
  MakeBlockVerifier RiscvPmpBase RiscvPmpSignature RiscvPmpProgram
    RiscvPmpProgramLogic RiscvPmpShallowExec RiscvPmpExecutor
    RiscvPmpProgram RiscvPmpBlockVerifKit.

Module RiscvPmpBlockVerifRefineKit <: BlockVerifierRefineKit RiscvPmpBase RiscvPmpSignature
                                        RiscvPmpProgram RiscvPmpProgramLogic RiscvPmpBlockVerifKit.
  Import ModalNotations.
  Import RiscvPmpSymbolicSoundness.
  Import logicalrelation logicalrelation.notations.
  Import RiscvPmpBlockVerifKit.

  Lemma rnext_pc {MT : TYPE -> TYPE} {M : Type -> Type}
    {smT : SHeapSpecM.SHeapSpecM MT} {cmM : CHeapSpecM.CHeapSpecM M}
    {RM : forall {AT A} (R : Rel AT A), Rel (MT AT) (M A)}
    {rm : RHeapSpecM.RHeapSpecM (@RM)} {w : World} :
    Related (RVal ty_pc -> RM (RVal ty_pc)) cnext_pc_m w (snext_pc (w := w)).
  Proof. unfold cnext_pc_m, snext_pc, cnext_pc. solve_related. Qed.

End RiscvPmpBlockVerifRefineKit.

Module RiscvPmpBlockVerifierRefine :=
  MakeBlockVerifierRefine RiscvPmpBase RiscvPmpSignature RiscvPmpProgram
    RiscvPmpProgramLogic RiscvPmpShallowExec RiscvPmpExecutor
    RiscvPmpProgram RiscvPmpBlockVerifKit RiscvPmpBlockVerifier
    RiscvPmpBlockVerifRefineKit.
