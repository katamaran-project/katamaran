(* ========================================================================= *)
(* Example/Rsa/RsaMontymulValid.v -- PLAN-rsa.md Phase 3c.  HEAVY half of   *)
(* br_i31_montymul: every block is VALID (blkValid), innermost first.        *)
(*                                                                           *)
(*   mmt (tail inner loop), mmq (4-unrolled inner loop)    RsaMontymul.v     *)
(*   mmb (outer body; mmq at 16, mmt at 122)               RsaMontymulOuter  *)
(*   mmo (outer loop; mmb at 5)                            RsaMontymulOuter  *)
(*   msl (memset's byte loop), mfs (memset; msl at 2)      RsaMemset.v       *)
(*   sub (br_i31_sub; its word loop at 11)                 RsaSpikeSub.v     *)
(*   fn  (montymul; mmo 48, mmb 53, mfs 230, sub 237)      RsaMontymulFn.v   *)
(*                                                                           *)
(* The callee VCs at montymul's tags ("dd", ("dd","mv")) are in the light    *)
(* RsaMontymulCallees.v.  Each step is blkValid_of_spec: a typed annotation *)
(* list (inner blocks carry their validity), its erasure and its code by    *)
(* conversion, and the block's loop VC.  No end theorem (GATE 3 / Phase 4). *)
(* Kept out of the light files because GenCompose is heavy (Iris).          *)
(* ========================================================================= *)
From Coq Require Import
     ZArith.ZArith Lists.List micromega.Lia Strings.String.
From Katamaran Require Import
     Notations Bitvector Semantics
     RiscvPmp.CFGVer.Spec RiscvPmp.Machine RiscvPmp.Sig.
From stdpp Require Import gmap.
From Katamaran Require Import
     RiscvPmp.CFGVer.Verifier
     RiscvPmp.CFGVer.VerifierRel
     RiscvPmp.CFGVer.SpecIris
     RiscvPmp.CFGVer.TablesRel
     RiscvPmp.CFGVer.Noninterference
     RiscvPmp.CFGVer.Contracts
     RiscvPmp.CFGVer.GenContract
     RiscvPmp.CFGVer.GenSegment
     RiscvPmp.CFGVer.Adequacy
     RiscvPmp.CFGVer.GenCompose
     RiscvPmp.CFGVer.Example.Muladd.MuladdParamClose
     RiscvPmp.CFGVer.Example.Muladd.MuladdParamLoopN
     RiscvPmp.CFGVer.Example.Rsa.RsaMemset
     RiscvPmp.CFGVer.Example.Rsa.RsaSpikeSub
     RiscvPmp.CFGVer.Example.Rsa.RsaSpikeSubResult
     RiscvPmp.CFGVer.Example.Rsa.RsaMontymul
     RiscvPmp.CFGVer.Example.Rsa.RsaMontymulOuter
     RiscvPmp.CFGVer.Example.Rsa.RsaMontymulFn
     RiscvPmp.CFGVer.Example.Rsa.RsaMontymulCallees.
From iris.base_logic Require Import lib.gen_heap lib.iprop invariants.
From iris.bi Require interface big_op.
From iris.algebra Require dfrac big_op.
From iris.program_logic Require weakestpre adequacy.
From iris.proofmode Require string_ident tactics.
From stdpp Require namespaces.
From Equations Require Import Equations.

Import RiscvPmpProgram.

Import ctx.resolution.
Import ctx.notations.
Import bv.notations.
Import env.notations.
Import ListNotations.

Import RiscvPmpCFGVerifExecutor.
Import Assembly.
Import RiscvPmp.Sig.
Import iris.proofmode.tactics.
Import IrisInstanceBinary.
Import RiscvPmpIrisInstance2.
Import RiscvPmpSemantics.
Import RiscvPmpIrisAdeqParams2.
Import SmallStepNotations.
Import IrisModelBinary.RiscvPmpIrisBase2.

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

(* ---- 1. THE INNER LOOPS --------------------------------------------------- *)

Lemma mmt_valid : blkValid mmtBlk.
Proof.
  exact (blkValid_of_spec mmtSpec (withBlksV noBlk mmt_annot) _
           eq_refl eq_refl valid_mmt_loop).
Qed.

Lemma mmq_valid : blkValid mmqBlk.
Proof.
  exact (blkValid_of_spec mmqSpec (withBlksV noBlk mmq_annot) _
           eq_refl eq_refl valid_mmq_loop).
Qed.

(* ---- 2. THE OUTER BODY, mmq AT 16 AND mmt AT 122 -------------------------- *)

Definition mmb_annotV : list (AnnotInstrV blkValid) :=
  withBlksV (blkAt 16 mmqBlk mmq_valid (blkAt 122 mmtBlk mmt_valid noBlk)) mmb_annot.

Lemma mmb_erase : List.map eraseV mmb_annotV = mmb_annot.
Proof. reflexivity. Qed.

Lemma mmb_code : List.map aiv_instr mmb_annotV = mmb_instrs.
Proof. reflexivity. Qed.

Lemma mmb_valid : blkValid mmbBlk.
Proof. exact (blkValid_of_spec mmbSpec mmb_annotV _ mmb_code mmb_erase valid_mmb). Qed.

(* ---- 3. THE OUTER LOOP, mmb AT 5 ------------------------------------------ *)

Definition mmo_annotV : list (AnnotInstrV blkValid) :=
  withBlksV (blkAt 5 mmbBlk mmb_valid noBlk) mmo_annot.

Lemma mmo_erase : List.map eraseV mmo_annotV = mmo_annot.
Proof. reflexivity. Qed.

Lemma mmo_code : List.map aiv_instr mmo_annotV = mmo_instrs.
Proof. reflexivity. Qed.

Lemma mmo_valid : blkValid mmoBlk.
Proof. exact (blkValid_of_spec mmoSpec mmo_annotV _ mmo_code mmo_erase valid_mmo). Qed.

(* ---- 4. memset ON d's LIMBS, ITS BYTE LOOP AT 2 --------------------------- *)

Lemma msl_valid_dd : blkValid (mslBlk "dd").
Proof.
  exact (blkValid_of_spec (mslSpec "dd") (withBlksV noBlk msl_annot) _
           eq_refl eq_refl valid_msl_loop_dd).
Qed.

Definition mfs_annotV_dd : list (AnnotInstrV blkValid) :=
  withBlksV (blkAt 2 (mslBlk "dd") msl_valid_dd noBlk) (mfs_annot "dd").

Lemma mfs_erase_dd : List.map eraseV mfs_annotV_dd = mfs_annot "dd".
Proof. reflexivity. Qed.

Lemma mfs_code_dd : List.map aiv_instr mfs_annotV_dd = memset_instrs.
Proof. reflexivity. Qed.

(* the exit r is public: memset's precondition *)
Lemma mfs_valid_dd : blkValid (mfsBlk "dd").
Proof.
  exact (blkValid_of_spec (mfsSpec "dd") mfs_annotV_dd _
           mfs_code_dd mfs_erase_dd valid_mfs_dd).
Qed.

(* ---- 5. br_i31_sub ON (d, m) ---------------------------------------------- *)

Lemma sub_valid_dd : blkValid (subBlk "dd" "mv").
Proof. exact (sub_valid_g "dd" "mv" valid_sub_loop_dd valid_sub_dd). Qed.

(* ---- 6. THE FUNCTION: mmo 48, mmb 53, memset 230, sub 237 ----------------- *)

Definition fn_annotV : list (AnnotInstrV blkValid) :=
  withBlksV (blkAt 48 mmoBlk mmo_valid
            (blkAt 53 mmbBlk mmb_valid
            (blkAt 230 (mfsBlk "dd") mfs_valid_dd
            (blkAt 237 (subBlk "dd" "mv") sub_valid_dd noBlk)))) fn_annot.

Lemma fn_erase : List.map eraseV fn_annotV = fn_annot.
Proof. reflexivity. Qed.

Lemma fn_code : List.map aiv_instr fn_annotV = fn_instrs.
Proof. reflexivity. Qed.

(* the exit r is public: fn_pre's secLeak r *)
Lemma fn_valid : blkValid fnBlk.
Proof. exact (blkValid_of_spec fnSpec fn_annotV _ fn_code fn_erase valid_fn). Qed.
