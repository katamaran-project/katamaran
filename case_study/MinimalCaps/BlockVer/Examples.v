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

(* Small blocks verified with the symbolic MinimalCaps block verifier, and
   one of them carried over to the Iris model with the soundness theorem. *)

From Stdlib Require Import
     Lists.List
     micromega.Lia
     Strings.String
     ZArith.ZArith.
From Katamaran Require Import
     Notations
     Iris.Instance
     Iris.Base
     Sep.Hoare
     Symbolic.Propositions
     MicroSail.BlockVerifier
     MinimalCaps.BlockVer.Verifier
     MinimalCaps.BlockVer.Soundness
     MinimalCaps.Logic
     MinimalCaps.Machine
     MinimalCaps.Model
     MinimalCaps.Sig.
From iris.proofmode Require Import string_ident proofmode.

Set Implicit Arguments.
Import ctx.notations.
Import ctx.resolution.
Import env.notations.
Import ListNotations.
Open Scope string_scope.
Open Scope ctx_scope.
Open Scope Z_scope.

Module Examples.
  Import MinCapsSignature.
  Import MinCapsBlockVerifAnnot.
  Import MinCapsBlockVerifier.
  Import asn.notations.

  Local Notation "a '↦ₘ' v" := (asn.chunk (chunk_user ptsto [a; v])) (at level 70).

  Definition term_cap {Σ} (p : Term Σ ty.perm) (b e a : Term Σ ty.addr) : Term Σ ty.cap :=
    term_record capability
      [env].["cap_permission"∷ty.perm ↦ p]
           .["cap_begin"∷ty.addr      ↦ b]
           .["cap_end"∷ty.addr        ↦ e]
           .["cap_cursor"∷ty.addr     ↦ a].

  (* "an" is the pc capability "a" with its cursor moved by [off]. *)
  Definition asn_pc_moved {Σ} (off : Term (Σ ▻ "a"∷ty.cap ▻ "an"∷ty.cap ▻
                                            "p_"∷ty.perm ▻ "b_"∷ty.addr ▻
                                            "e_"∷ty.addr ▻ "c_"∷ty.addr) ty.int) :
    Assertion (Σ ▻ "a"∷ty.cap ▻ "an"∷ty.cap) :=
    asn.match_record capability (term_var "a")
      (recordpat_snoc (recordpat_snoc (recordpat_snoc (recordpat_snoc recordpat_nil
         "cap_permission" "p_") "cap_begin" "b_") "cap_end" "e_") "cap_cursor" "c_")
      (term_var "an" = term_cap (term_var "p_") (term_var "b_") (term_var "e_")
                                (term_var "c_" + off))%asn.

  Definition Valid_VC {Σ} (pre : Assertion (Σ ▻ "a"∷ty.cap)) (b : list Instruction)
    (post : Assertion (Σ ▻ "a"∷ty.cap ▻ "an"∷ty.cap)) : Prop :=
    safeE (postprocess2 (sblock_verification_condition pre b post wnil)).

  Definition Valid_Annotated_VC {Σ} (pre : Assertion (Σ ▻ "a"∷ty.cap))
    (b : list (AnnotInstr Instruction)) (post : Assertion (Σ ▻ "a"∷ty.cap ▻ "an"∷ty.cap)) : Prop :=
    safeE (postprocess2 (sannotated_block_verification_condition BreakEndsBlock pre b post wnil)).

  Local Ltac solve_vc :=
    vm_compute; constructor; cbn; intros; repeat split; auto; try lia.

  (* Increment R1 twice. The pc moves by two instructions. *)
  Lemma valid_addi_twice :
    Valid_VC (Σ := ["x"∷ty.int])
      (reg1 ↦ term_inl (term_var "x"))%asn
      [addi R1 R1 1; addi R1 R1 1]
      (reg1 ↦ term_inl (term_var "x" + term_val ty.int 2) ∗
       asn_pc_moved (term_val ty.int 2))%asn.
  Proof. solve_vc. Qed.

  (* Reading R0 gives 0 and writing it is a no-op; no register chunk needed. *)
  Lemma valid_r0 :
    Valid_VC (Σ := ["x"∷ty.int])
      (reg1 ↦ term_inl (term_var "x"))%asn
      [add R1 R0 R0; addi R0 R1 5]
      (reg1 ↦ term_inl (term_val ty.int 0) ∗ asn_pc_moved (term_val ty.int 2))%asn.
  Proof. solve_vc. Qed.

  (* A conditional branch ends a block: the pc either moves to the next
     instruction or by the offset. *)
  Lemma valid_bne :
    Valid_VC (Σ := ["x"∷ty.int; "y"∷ty.int])
      (reg1 ↦ term_inl (term_var "x") ∗ reg2 ↦ term_inl (term_var "y"))%asn
      [addi R1 R1 0; bne R1 R2 5]
      (reg1 ↦ term_inl (term_var "x") ∗ reg2 ↦ term_inl (term_var "y") ∗
       (asn_pc_moved (term_val ty.int 2) ∨ asn_pc_moved (term_val ty.int 6)))%asn.
  Proof. solve_vc. Qed.

  (* Load through a readable capability in R2 into R1. *)
  Lemma valid_ld :
    Valid_VC (Σ := ["b"∷ty.addr; "e"∷ty.addr; "c"∷ty.addr; "v"∷ty.memval; "w"∷ty.word])
      (reg1 ↦ term_var "w" ∗
       reg2 ↦ term_inr (term_cap (term_val ty.perm R) (term_var "b") (term_var "e") (term_var "c")) ∗
       term_var "c" ↦ₘ term_var "v" ∗
       term_var "b" <= term_var "c" ∗ term_var "c" <= term_var "e")%asn
      [ld R1 R2 0]
      (reg1 ↦ term_var "v" ∗
       reg2 ↦ term_inr (term_cap (term_val ty.perm R) (term_var "b") (term_var "e") (term_var "c")) ∗
       term_var "c" ↦ₘ term_var "v" ∗
       asn_pc_moved (term_val ty.int 1))%asn.
  Proof. solve_vc. Qed.

  (* Ghost code in a block: a lemma invocation between two instructions. *)
  Lemma valid_annotated :
    Valid_Annotated_VC (Σ := ["x"∷ty.int])
      (reg1 ↦ term_inl (term_var "x"))%asn
      [AnnotInstruction (addi R1 R1 1);
       AnnotLemmaInvocation open_gprs [env];
       AnnotInstruction (addi R1 R1 1)]
      (reg1 ↦ term_inl (term_var "x" + term_val ty.int 2) ∗
       asn_pc_moved (term_val ty.int 2))%asn.
  Proof. solve_vc. Qed.

  (* [valid_addi_twice] in the Iris model: if the two instructions are in
     memory at the pc, the block increments R1 by two and moves the cursor of
     the pc by two, or the machine fails. *)
  Section Sound.
    Import MinCapsIrisPrelims MinCapsIrisBase MinCapsBlockVerifSound.
    Context `{sg : sailGS Σ}.

    Lemma sound_addi_twice (x : Z) :
      ⊢ semTripleBlock (fun _ => reg_pointsTo reg1 (inl x))
          [addi R1 R1 1; addi R1 R1 1]%list
          (fun a an => reg_pointsTo reg1 (inl (x + 2)%Z) ∗
                       match a with
                       | MkCap p b e c => ⌜an = MkCap p b e (c + 2)%Z⌝
                       end)%I.
    Proof.
      iIntros (a) "(Hpre & Hpc & Hinstrs) Hk".
      iApply (sound_sblock_verification_condition valid_addi_twice [env].["x"∷ty.int ↦ x]
                with "[$Hpre $Hpc $Hinstrs]").
      iIntros (an) "(Hpc & Hinstrs & Hpost)".
      iApply ("Hk" with "[$Hpc $Hinstrs Hpost]").
      destruct a. cbn. by iDestruct "Hpost" as "($ & $ & _)".
    Qed.
  End Sound.

End Examples.
