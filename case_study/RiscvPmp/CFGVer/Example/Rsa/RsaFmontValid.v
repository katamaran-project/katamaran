(* ========================================================================= *)
(* Example/Rsa/RsaFmontValid.v -- PLAN-rsa.md Phase 4f.  HEAVY half of     *)
(* br_i31_from_monty: every block is VALID (blkValid).                       *)
(*                                                                           *)
(*   the inner loop (40..59)                              RsaFmont.v         *)
(*   the body (the inner loop at its index 16)            RsaFmont.v         *)
(*   the outer loop (the body at its index 3)             RsaFmont.v         *)
(*   br_i31_sub on (x, m) (sub_valid_dd)                  RsaMontymulValid.v *)
(*   fn (the loop at 21, the body at 24, br_i31_sub at 75) RsaFmont.v        *)
(*                                                                           *)
(* Each step is blkValid_of_spec, as in RsaMontymulValid.v.  No end theorem *)
(* (GATE 4).                                                                 *)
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
     RiscvPmp.CFGVer.Example.Rsa.RsaSpikeSub
     RiscvPmp.CFGVer.Example.Rsa.RsaSpikeSubResult
     RiscvPmp.CFGVer.Example.Rsa.RsaMontymulValid
     RiscvPmp.CFGVer.Example.Rsa.RsaFmont.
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

(* ---- 1. THE INNER LOOP ---------------------------------------------------- *)

Lemma fm_inner_valid : blkValid fmiBlk.
Proof.
  exact (blkValid_of_spec fmiSpec (withBlksV noBlk fmi_annot) _
           eq_refl eq_refl valid_fmi_loop).
Qed.

(* ---- 2. THE BODY, THE INNER LOOP AT 16 ------------------------------------ *)

Definition fmb_annotV : list (AnnotInstrV blkValid) :=
  withBlksV (blkAt 16 fmiBlk fm_inner_valid noBlk) fmb_annot.

Lemma fm_body_valid : blkValid fmbBlk.
Proof. exact (blkValid_of_spec fmbSpec fmb_annotV _ eq_refl eq_refl valid_fmb). Qed.

(* ---- 3. THE OUTER LOOP, THE BODY AT 3 ------------------------------------- *)

Definition fmo_annotV : list (AnnotInstrV blkValid) :=
  withBlksV (blkAt 3 fmbBlk fm_body_valid noBlk) fmo_annot.

Lemma fm_loop_valid : blkValid fmoBlk.
Proof. exact (blkValid_of_spec fmoSpec fmo_annotV _ eq_refl eq_refl valid_fmo). Qed.

(* ---- 4. THE FUNCTION: the loop 21, the body 24, br_i31_sub 75 ------------- *)

Definition fm_annotV : list (AnnotInstrV blkValid) :=
  withBlksV (blkAt 21 fmoBlk fm_loop_valid
            (blkAt 24 fmbBlk fm_body_valid
            (blkAt 75 (subBlk "dd" "mv") sub_valid_dd noBlk))) fm_annot.

(* the exit r is public: ss_contract adds secLeak r for ExitRet *)
Lemma fm_fn_valid : blkValid fmBlk.
Proof. exact (blkValid_of_spec fmSpec fm_annotV _ eq_refl eq_refl valid_fm). Qed.
