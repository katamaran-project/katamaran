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

(* Annotated instructions for the block verifier
   (theories/MicroSail/BlockVerifier.v): instructions mixed with ghost code.

   This is separate from the block verifier, and only needs the function
   declarations of a program, so that a case study can include it in its
   program module (Include BlockVerifierAnnotOn B.) and share one
   [AnnotInstr] between all instantiations of the block verifier. *)

From Katamaran Require Import
     Program.

Import ctx.notations.

Set Implicit Arguments.

(* What a debug break in an annotated block does. Both report the path
   condition and heap at the break.
   - [BreakEndsBlock]: the block ends at the break, so the postcondition is
     checked there. This shows how far a block verifies, and is sound for
     partial correctness.
   - [BreakFails]: verification fails at the break. For total correctness the
     remaining instructions must still be executed, so a block cannot end
     early. *)
Inductive DebugBreakMode : Set :=
| BreakEndsBlock
| BreakFails.

Module Type BlockVerifierAnnotOn (Import B : Base) (Import FD : FunDecl B).

  (* In [Set], like the instruction types of the case studies. A [Type]
     parameter would put it above [Set]: Katamaran turns off automatic
     template polymorphism. *)
  Inductive AnnotInstr {Instr : Set} : Set :=
  | AnnotInstruction (i : Instr)
  | AnnotDebugBreak
  | AnnotLemmaInvocation {Δ} (l : 𝑳 Δ) (es : NamedEnv (Exp [ctx]) Δ).
  #[global] Arguments AnnotInstr Instr : clear implicits.

  Definition extract_instr {Instr : Set} (i : AnnotInstr Instr) : option Instr :=
    match i with
    | AnnotInstruction a => Some a
    | _                  => None
    end.

End BlockVerifierAnnotOn.

Module MakeBlockVerifierAnnot (B : Base) (FD : FunDecl B) <:
  BlockVerifierAnnotOn B FD.
  Include BlockVerifierAnnotOn B FD.
End MakeBlockVerifierAnnot.
