(* ========================================================================= *)
(* Example/Rsa/RsaSpikeNestValid.v -- PLAN-rsa.md Phase 3a, spike S3.        *)
(* HEAVY half of RsaSpikeNest.v: the blocks are VALID (blkValid), innermost *)
(* first.  No end theorem (that belongs to GATE 3).                          *)
(*                                                                           *)
(*  1. the inner loop is a valid block, from its loop VC;                    *)
(*  2. the OUTER loop is a valid block, from its loop VC, with the inner     *)
(*     loop's validity (1) carried in its annotation list LV -- the question *)
(*     of the spike: a loop block inside a loop body is sound by the same    *)
(*     blkValid_of_loop_seg_blk as any split loop block;                     *)
(*  3. the function is a valid block, the outer loop (2) inside, its exit    *)
(*     the return address r, public by its precondition.                    *)
(* Kept out of RsaSpikeNest.v because GenCompose is heavy (Iris) and the    *)
(* light Example files must not require it (CFGVer/CLAUDE.md).              *)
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
     RiscvPmp.CFGVer.Example.Rsa.RsaSpikeNest.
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

(* A block-free annotation as a typed list; erases back by conversion. *)
Definition liftV (ai : AnnotInstr) : AnnotInstrV blkValid :=
  MkAnnotInstrV (ai_ghost_before ai) (ai_instr ai) (ai_ghost_after ai) None.

(* an annotation list with ONE block, at index j, carried with its validity *)
Definition withBlkV (j : nat) (vb : BlkAnnotV blkValid) (l : list AnnotInstr)
    : list (AnnotInstrV blkValid) :=
  List.map (fun '(i, ai) =>
              MkAnnotInstrV (ai_ghost_before ai) (ai_instr ai) (ai_ghost_after ai)
                (if Nat.eqb i j then Some vb else None))
    (List.combine (List.seq 0 (length l)) l).

(* ---- 1. THE INNER LOOP IS A VALID BLOCK ----------------------------------- *)

Lemma in_loop_valid : blkValid inBlk.
Proof.
  apply (blkValid_of_loop_seg_blk (term_var "q") (term_var "q")
           inner_instrs 28 12 [] in_pre in_post
           (List.map liftV in_annot)); [ | | reflexivity | exact valid_in_loop].
  - intros v iota. env.destroy iota. reflexivity.
  - intros fx e1 e2. unfold inF, inE in *. env.destroy e1. env.destroy e2. reflexivity.
Qed.

(* ---- 2. THE OUTER LOOP, THE INNER ONE INSIDE, IS A VALID BLOCK ----------- *)

Definition out_annotV : list (AnnotInstrV blkValid) :=
  withBlkV 4 (MkBlkAnnotV _ in_loop_valid) out_annot.

Lemma out_erase : List.map eraseV out_annotV = out_annot.
Proof. reflexivity. Qed.

Lemma out_code : List.map aiv_instr out_annotV = outer_instrs.
Proof. reflexivity. Qed.

Lemma out_loop_valid : blkValid outBlk.
Proof.
  apply (blkValid_of_loop_seg_blk (term_var "q") (term_var "q")
           outer_instrs 56 20 [] out_pre out_post out_annotV);
    [ | | exact out_code
    | exact (eq_ind_r (fun l => cfg_vc_loop outBlk l) valid_out_loop out_erase)].
  - intros v iota. env.destroy iota. reflexivity.
  - intros fx e1 e2. unfold outF, outE in *. env.destroy e1. env.destroy e2. reflexivity.
Qed.

(* ---- 3. THE FUNCTION, THE OUTER LOOP INSIDE, IS A VALID BLOCK ------------ *)

Definition fn_annotV : list (AnnotInstrV blkValid) :=
  withBlkV 1 (MkBlkAnnotV _ out_loop_valid) fn_annot.

Lemma fn_erase : List.map eraseV fn_annotV = fn_annot.
Proof. reflexivity. Qed.

Lemma fn_code : List.map aiv_instr fn_annotV = nest_instrs.
Proof. reflexivity. Qed.

(* the exit r is public: the leading secLeak r of the precondition *)
Lemma fn_valid : blkValid fnBlk.
Proof.
  exact (blkValid_of_seg_at (term_var "q") (term_var "q") (term_var "r") nest_instrs 10 fn_regs
           _ fn_post fn_annotV (fun v iota => eq_refl)
           (fun Σ GS v iota =>
              seg_exit_sync_pub (term_var "q") (term_var "q") (term_var "r") (term_var "r")
                nest_instrs 10 fn_regs fn_pre fn_post iota v eq_refl)
           fn_code
           (eq_ind_r (fun l => cfg_vc_loop (selfBlk fnRec) l) valid_fn fn_erase)).
Qed.
