(* ========================================================================= *)
(* Example/BlkHelpers.v — typed-annotation helpers shared by the HEAVY       *)
(* block-validity files (PLAN-cleanup Phase 6 step 2).  They were copied     *)
(* per file: liftV (4 files), map_snd_combine_seq (4), withBlksV / noBlk /   *)
(* blkAt (RsaMontymulValid.v, used by 4 more).  Heavy because blkValid lives *)
(* in Adequacy.  Import it after Example.HeavyPrelude.                       *)
(* ========================================================================= *)

From Coq Require Import Lists.List.
From Katamaran Require Import
     RiscvPmp.CFGVer.Verifier
     RiscvPmp.CFGVer.Adequacy.

(* A block-free annotation as a typed list; erases back by conversion. *)
Definition liftV (ai : AnnotInstr) : AnnotInstrV blkValid :=
  MkAnnotInstrV (ai_ghost_before ai) (ai_instr ai) (ai_ghost_after ai) None.

Lemma map_snd_combine_seq {A} (l : list A) k :
  List.map snd (List.combine (List.seq k (length l)) l) = l.
Proof. revert k; induction l as [|x l IH]; intros k; cbn; [reflexivity | f_equal; apply IH]. Qed.

(* An annotation list typed: the instruction at index i gets the block f i
   (with its validity); ghosts and instructions are l's own.  It erases back
   to l by conversion when f i's block is l's block at i. *)
Definition withBlksV (f : nat -> option (BlkAnnotV blkValid)) (l : list AnnotInstr)
    : list (AnnotInstrV blkValid) :=
  List.map (fun '(i, ai) =>
              MkAnnotInstrV (ai_ghost_before ai) (ai_instr ai) (ai_ghost_after ai) (f i))
    (List.combine (List.seq 0 (length l)) l).

Definition noBlk : nat -> option (BlkAnnotV blkValid) := fun _ => None.

Definition blkAt (j : nat) (b : BlkAnnot) (Hb : blkValid b)
    (g : nat -> option (BlkAnnotV blkValid)) (i : nat) : option (BlkAnnotV blkValid) :=
  if Nat.eqb i j then Some (MkBlkAnnotV b Hb) else g i.
