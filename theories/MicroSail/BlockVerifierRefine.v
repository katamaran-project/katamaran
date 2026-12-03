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

(* The relational part of the generic block verifier
   (theories/MicroSail/BlockVerifier.v): the symbolic verifiers refine the
   shallow ones. A case study provides one fact, in a
   [BlockVerifierRefineKit]: that its symbolic next pc value refines its
   shallow one. *)

From Stdlib Require Import
     Classes.Morphisms
     Lists.List
     Relations.Relation_Definitions
     Strings.String.
From Katamaran Require Import
     Prelude
     Base
     Signature
     Program
     Sep.Hoare
     Symbolic.Worlds
     Symbolic.Propositions
     MicroSail.ShallowExecutor
     MicroSail.SymbolicExecutor
     MicroSail.RefineExecutor
     MicroSail.BlockVerifier.

Import ctx.notations.
Import env.notations.
Import ListNotations.

Set Implicit Arguments.

Module Type BlockVerifierRefineKit
  (Import B    : Base)
  (Import SIG  : Signature B)
  (Import PROG : Program B)
  (Import PLOG : ProgramLogic B SIG PROG)
  (Import KIT  : BlockVerifierKit B SIG PROG PLOG).

  Import ModalNotations.
  Import logicalrelation logicalrelation.notations.

  Parameter rnext_pc :
    forall {MT : TYPE -> TYPE} {M : Type -> Type}
      {smT : SHeapSpecM.SHeapSpecM MT} {cmM : CHeapSpecM.CHeapSpecM M}
      {RM : forall {AT A} (R : Rel AT A), Rel (MT AT) (M A)}
      {rm : RHeapSpecM.RHeapSpecM (@RM)} {w : World},
      Related (RVal ty_pc -> RM (RVal ty_pc)) cnext_pc_m w (snext_pc (w := w)).

End BlockVerifierRefineKit.

Module MakeBlockVerifierRefine
  (Import B    : Base)
  (Import SIG  : Signature B)
  (Import PROG : Program B)
  (Import PLOG : ProgramLogic B SIG PROG)
  (Import SHAL : ShallowExecOn B SIG PROG PLOG)
  (Import SYMB : SymbolicExecOn B SIG PROG PLOG)
  (Import ANN  : BlockVerifierAnnotOn B PROG)
  (Import KIT  : BlockVerifierKit B SIG PROG PLOG)
  (Import BV   : BlockVerifierOn B SIG PROG PLOG SHAL SYMB ANN KIT)
  (Import RKIT : BlockVerifierRefineKit B SIG PROG PLOG KIT).

  (* The refinement of the executors themselves. This is a copy of the one
     a case study makes (e.g. MakeSymbolicSoundness); only its instances are
     used here. *)
  Module Import REF := RefineExecOn B SIG PROG PLOG SHAL SYMB.

  #[local] Existing Instance blockver_spec.
  #[local] Existing Instance rnext_pc.

  Import ModalNotations.
  Import logicalrelation logicalrelation.notations.
  Import iris.proofmode.proofmode.
  Import StoreT.
  Import (hints) HeapSpec.

  Section Generic.

    Context {MT : TYPE -> TYPE} {M : Type -> Type}
      {smT : SHeapSpecM MT} {cmM : CHeapSpecM M}
      {RM : forall {AT A} (R : Rel AT A), Rel (MT AT) (M A)}
      {rm : RHeapSpecM (@RM)}.

    #[export] Instance rexec_instruction (i : Instr) {w} :
      Related (RVal ty_pc -> RM (RVal ty_pc))
        (cexec_instruction i) w (sexec_instruction (w := w) i).
    Proof. unfold cexec_instruction, sexec_instruction. solve_related. Qed.

    #[export] Instance rexec_block_addr (b : list Instr) {w} :
      Related (RVal ty_pc -> RVal ty_pc -> RM (RVal ty_pc))
        (cexec_block_addr b) w (sexec_block_addr b (w := w)).
    Proof.
      revert w; induction b; intros w;
        cbn [cexec_block_addr sexec_block_addr]; solve_related.
    Qed.

    #[export] Instance rexec_triple_addr {Σ : LCtx}
      (req : Assertion (Σ ▻ a_var∷ty_pc)) (b : list Instr)
      (ens : Assertion (Σ ▻ a_var∷ty_pc ▻ an_var∷ty_pc)) {w} :
      Related (RM RUnit) (cexec_triple_addr req b ens) w (sexec_triple_addr req b ens w).
    Proof. unfold cexec_triple_addr, sexec_triple_addr. solve_related. Qed.

    #[export] Instance rexec_annotated_block_addr mode (b : list (AnnotInstr Instr)) {w} :
      Related (RVal ty_pc -> RVal ty_pc -> RM (RVal ty_pc))
        (cexec_annotated_block_addr mode b) w
        (sexec_annotated_block_addr mode b (w := w)).
    Proof.
      destruct mode; revert w; induction b as [|instr b]; intros w;
        cbn [cexec_annotated_block_addr sexec_annotated_block_addr]; solve_related.
    Qed.

    #[export] Instance rexec_annotated_block_triple_addr mode {Σ}
      (req : Assertion (Σ ▻ a_var∷ty_pc)) (b : list (AnnotInstr Instr))
      (ens : Assertion (Σ ▻ a_var∷ty_pc ▻ an_var∷ty_pc)) {w} :
      Related (RM RUnit)
        (cexec_annotated_block_triple_addr mode req b ens) w
        (sexec_annotated_block_triple_addr mode req b ens w).
    Proof.
      unfold cexec_annotated_block_triple_addr, sexec_annotated_block_triple_addr.
      solve_related.
    Qed.

  End Generic.

  Lemma rblock_verification_condition {Σ : LCtx}
    (req : Assertion (Σ ▻ a_var∷ty_pc)) (b : list Instr)
    (ens : Assertion (Σ ▻ a_var∷ty_pc ▻ an_var∷ty_pc)) {w} :
    ⊢ RSat LogicalSoundness.RProp (w := w)
        (cblock_verification_condition req b ens)
        (sblock_verification_condition req b ens w).
  Proof.
    unfold cblock_verification_condition, sblock_verification_condition. solve_related.
  Qed.

  Lemma rannotated_block_verification_condition mode {Σ}
    (req : Assertion (Σ ▻ a_var∷ty_pc)) (b : list (AnnotInstr Instr))
    (ens : Assertion (Σ ▻ a_var∷ty_pc ▻ an_var∷ty_pc)) {w} :
    ⊢ ℛ⟦LogicalSoundness.RProp⟧
        (cannotated_block_verification_condition mode req b ens)
        (sannotated_block_verification_condition mode req b ens w).
  Proof.
    unfold cannotated_block_verification_condition, sannotated_block_verification_condition.
    solve_related.
  Qed.

End MakeBlockVerifierRefine.
