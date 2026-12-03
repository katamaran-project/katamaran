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

(* The MinimalCaps instance of the generic block verifier
   (theories/MicroSail/BlockVerifier.v).

   Design:
   - pc values are whole capabilities, since the pc register holds one. The
     pre- and postcondition of a block refer to the pc capability "a" at the
     start and "an" at the end of the block.
   - One step executes [exec_instr i] for the instruction [i] at hand. It does
     not fetch and decode the instruction, nor check that the pc is a correct
     pc ([step] and [exec] do both). Relating this to the machine's [loop] is
     left to the soundness proof, which is not done yet.
   - The next instruction of a block lives at the pc capability with its
     cursor incremented by one; the check that an instruction didn't jump
     compares whole capabilities (permission and bounds included). *)

From Stdlib Require Import
     Classes.Morphisms
     Lists.List
     Relations.Relation_Definitions
     Strings.String
     ZArith.ZArith.
From Katamaran Require Import
     Notations
     Sep.Hoare
     Symbolic.Worlds
     Symbolic.Propositions
     MicroSail.ShallowExecutor
     MicroSail.SymbolicExecutor
     MicroSail.RefineExecutor
     MicroSail.Soundness
     MicroSail.BlockVerifier
     MicroSail.BlockVerifierRefine
     MinimalCaps.BlockVer.Spec
     MinimalCaps.Logic
     MinimalCaps.Machine
     MinimalCaps.Sig.

Set Implicit Arguments.
Import ctx.notations.
Import ctx.resolution.
Import env.notations.
Import ListNotations.
Open Scope string_scope.
Open Scope ctx_scope.
Open Scope Z_scope.

Module MinCapsBlockVerifAnnot := MakeBlockVerifierAnnot MinCapsBase MinCapsProgram.

Module MinCapsBlockVerifKit <: BlockVerifierKit MinCapsBase MinCapsSignature
                                MinCapsProgram MinCapsProgramLogic.
  Import MinCapsSignature.
  Import MinCapsProgramLogic.
  Import ModalNotations.
  Import asn.notations.

  Definition Instr : Set := Instruction.
  Definition ty_pc : Ty := ty.cap.
  Definition a_var : LVar := "a".
  Definition an_var : LVar := "an".

  Definition instr_ctx : PCtx := ["i" :: ty.instr].
  Definition instr_ret : Ty := ty.bool.
  Definition instr_stm : Stm instr_ctx instr_ret := FunDef exec_instr.
  Definition instr_args (i : Instr) : CStore instr_ctx :=
    [env].["i"∷ty.instr ↦ i].

  Definition instr_prologue (i : Instr) : Assertion [a_var∷ty_pc] :=
    pc ↦ term_var "a".
  Definition instr_epilogue (i : Instr) : Assertion [a_var∷ty_pc; an_var∷ty_pc] :=
    pc ↦ term_var "an".

  (* A pattern that binds the fields of a capability. *)
  Definition cap_fields : LCtx :=
    ["p"∷ty.perm; "b"∷ty.addr; "e"∷ty.addr; "c"∷ty.addr].
  Definition pat_cap : Pattern (N := LVar) ty.cap :=
    pat_record capability cap_fields
      (recordpat_snoc (recordpat_snoc (recordpat_snoc (recordpat_snoc recordpat_nil
         "cap_permission" "p")
         "cap_begin" "b")
         "cap_end" "e")
         "cap_cursor" "c").

  (* The fields of a capability whose cursor is the one of the fields [vs],
     incremented by [incr]. Used symbolically and shallowly. *)
  Definition next_cap_fields {V : Ty -> Set} (incr : V ty.int -> V ty.int)
    (vs : NamedEnv V cap_fields) : NamedEnv V (recordf_ty capability) :=
    [env].["cap_permission"∷ty.perm ↦ vs.[??"p"]]
         .["cap_begin"∷ty.addr      ↦ vs.[??"b"]]
         .["cap_end"∷ty.addr        ↦ vs.[??"e"]]
         .["cap_cursor"∷ty.addr     ↦ incr vs.[??"c"]].

  (* The capability with the cursor of [c] incremented by one. If [c] is not
     syntactically a record, this introduces variables for its fields. *)
  Definition snext_pc {M : TYPE -> TYPE} {sm : SHeapSpecM.SHeapSpecM M} :
    ⊢ STerm ty_pc -> M (STerm ty_pc) :=
    fun w c =>
      SHeapSpecM.bind (SHeapSpecM.demonic_pattern_match id pat_cap c)
        (fun w1 _ '(existT _ ts) =>
           SHeapSpecM.pure (A := STerm ty_pc)
             (term_record capability
                (next_cap_fields (V := Term w1)
                   (fun t => term_binop bop.plus t (term_val ty.int 1)) ts))).

  (* The shallow counterpart of [snext_pc], with the same pattern match. On a
     value it computes [cnext_pc]. *)
  Definition cnext_pc_m {M : Type -> Type} {cm : CHeapSpecM.CHeapSpecM M} :
    Val ty_pc -> M (Val ty_pc) :=
    fun c =>
      CHeapSpecM.bind (CHeapSpecM.demonic_pattern_match pat_cap c)
        (fun '(existT _ vs) =>
           CHeapSpecM.pure
             (recordv_fold capability
                (next_cap_fields (V := Val) (fun z => z + 1)%Z vs))).

  Lemma mon_cnext_pc_m {M : Type -> Type} {cm : CHeapSpecM.CHeapSpecM M}
    {RM : forall {A}, relation A -> relation (M A)}
    {mm : MHeapSpecM.MHeapSpecM M (@RM)} (a : Val ty_pc) :
    Proper (RM eq) (cnext_pc_m a).
  Proof. unfold cnext_pc_m. solve_monotonic. Qed.

  Definition cnext_pc (c : Val ty_pc) : Val ty_pc :=
    match c with
    | MkCap p b e a => MkCap p b e (a + 1)
    end.

  Definition blockver_spec : Specification :=
    MinCapsBlockVerifSpec.mincaps_blockverif_specification.
  Definition inline_fuel : nat := 10.

End MinCapsBlockVerifKit.

Module MinCapsBlockVerifier :=
  MakeBlockVerifier MinCapsBase MinCapsSignature MinCapsProgram
    MinCapsProgramLogic MinCapsShallowExec MinCapsExecutor
    MinCapsBlockVerifAnnot MinCapsBlockVerifKit.

Module MinCapsBlockVerifRefineKit <: BlockVerifierRefineKit MinCapsBase MinCapsSignature
                                      MinCapsProgram MinCapsProgramLogic MinCapsBlockVerifKit.
  Import MinCapsSignature MinCapsProgramLogic ModalNotations.
  Import MinCapsSymbolicSoundness.
  Import logicalrelation logicalrelation.notations.
  Import MinCapsBlockVerifKit.

  Lemma rnext_pc {MT : TYPE -> TYPE} {M : Type -> Type}
    {smT : SHeapSpecM.SHeapSpecM MT} {cmM : CHeapSpecM.CHeapSpecM M}
    {RM : forall {AT A} (R : Rel AT A), Rel (MT AT) (M A)}
    {rm : RHeapSpecM.RHeapSpecM (@RM)} {w : World} :
    Related (RVal ty_pc -> RM (RVal ty_pc)) cnext_pc_m w (snext_pc (w := w)).
  Proof.
    unfold cnext_pc_m, snext_pc. solve_related.
    destruct pc0. rewrite Ha1. unfold RVal, RNEnv, RInst; cbn.
    apply (repₚ_cong (T1 := fun w => NamedEnv (Term w) cap_fields)
             (fun vs => recordv_fold capability
                          (next_cap_fields (V := Val) (fun z => z + 1)%Z vs))
             (fun ts => term_record capability
                          (next_cap_fields (V := Term w0)
                             (fun t => term_binop bop.plus t (term_val ty.int 1)) ts))).
    intros ι ts. unfold cap_fields in ts. env.destroy ts. reflexivity.
  Qed.

End MinCapsBlockVerifRefineKit.

Module MinCapsBlockVerifierRefine :=
  MakeBlockVerifierRefine MinCapsBase MinCapsSignature MinCapsProgram
    MinCapsProgramLogic MinCapsShallowExec MinCapsExecutor
    MinCapsBlockVerifAnnot MinCapsBlockVerifKit MinCapsBlockVerifier
    MinCapsBlockVerifRefineKit.
