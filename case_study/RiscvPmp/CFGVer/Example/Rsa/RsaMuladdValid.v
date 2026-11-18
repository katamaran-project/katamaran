(* ========================================================================= *)
(* Example/Rsa/RsaMuladdValid.v -- PLAN-rsa.md Phase 4c.  HEAVY half of     *)
(* br_i31_muladd_small: every block is VALID (blkValid), innermost first.    *)
(*                                                                           *)
(*   drl (divrem's loop), divrem (drl at 8)                RsaDivrem.v       *)
(*   mwl (memmove's backward loop), mwf (mwl at 7)         RsaMemmove.v      *)
(*   add (its word loop at 12)                             RsaAdd.v          *)
(*   sub                                                   RsaSpikeSubResult *)
(*   the q-loop                                            RsaMuladd.v       *)
(*   S (divrem at 151), T (add at 101, sub at 130)         RsaMuladd.v       *)
(*   M (memmove at 191)                                    RsaMuladdM.v      *)
(*   fn (S 20, M 30, q-loop 105, T 134, divrem 171)        RsaMuladdFn.v     *)
(*                                                                           *)
(* Each step is blkValid_of_spec, as in RsaMontymulValid.v (whose           *)
(* withBlksV/blkAt/noBlk are used here).  No end theorem (GATE 4).          *)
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
     RiscvPmp.CFGVer.Example.Rsa.RsaDivrem
     RiscvPmp.CFGVer.Example.Rsa.RsaMemmove
     RiscvPmp.CFGVer.Example.Rsa.RsaAdd
     RiscvPmp.CFGVer.Example.Rsa.RsaMuladd
     RiscvPmp.CFGVer.Example.Rsa.RsaMuladdM
     RiscvPmp.CFGVer.Example.Rsa.RsaMuladdFn.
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

(* ---- 1. br_divrem, ITS LOOP AT 8 ------------------------------------------ *)

Lemma drl_valid : blkValid drlBlk.
Proof.
  exact (blkValid_of_spec drlSpec (withBlksV noBlk drl_annot) _
           eq_refl eq_refl valid_drl_loop).
Qed.

Definition drfn_annotV : list (AnnotInstrV blkValid) :=
  withBlksV (blkAt 8 drlBlk drl_valid noBlk) drfn_annot.

Lemma divrem_valid : blkValid divremBlk.
Proof.
  exact (blkValid_of_spec drfnSpec drfn_annotV _ eq_refl eq_refl valid_divrem).
Qed.

(* ---- 2. memmove, CONTRACT (b), ITS BACKWARD LOOP AT 7 --------------------- *)

Lemma mwl_valid : blkValid (mwlBlk "vs" "vg" "vd").
Proof.
  exact (blkValid_of_spec (mwlSpec "vs" "vg" "vd")
           (withBlksV noBlk (mwl_annot "vs" "vg" "vd")) _
           eq_refl eq_refl valid_mwl_loop).
Qed.

Definition mwf_annotV : list (AnnotInstrV blkValid) :=
  withBlksV (blkAt 7 (mwlBlk "vs" "vg" "vd") mwl_valid noBlk) (mwf_annot "vs" "vg" "vd").

Lemma mwf_valid : blkValid (mwfBlk "vs" "vg" "vd").
Proof.
  exact (blkValid_of_spec (mwfSpec "vs" "vg" "vd") mwf_annotV _
           eq_refl eq_refl valid_mwf).
Qed.

(* ---- 3. br_i31_add, ITS WORD LOOP AT 12 ----------------------------------- *)

Lemma add_loop_valid : blkValid (lnBlk (lnAdd "va" "vb") (@add_scratch)).
Proof.
  exact (blkValid_of_spec (lnSpec (lnAdd "va" "vb") (@add_scratch))
           (withBlksV noBlk (ln_annot (lnAdd "va" "vb"))) _
           eq_refl eq_refl valid_add_loop).
Qed.

Definition add_annotV : list (AnnotInstrV blkValid) :=
  withBlksV (blkAt 12 (lnBlk (lnAdd "va" "vb") (@add_scratch)) add_loop_valid noBlk)
    (add_annot "va" "vb").

Lemma add_valid : blkValid (addBlk "va" "vb").
Proof.
  exact (blkValid_of_spec (addSpec "va" "vb") add_annotV _ eq_refl eq_refl valid_add).
Qed.

(* ---- 4. THE Q-LOOP -------------------------------------------------------- *)

Lemma q_loop_valid : blkValid (lnBlk (lnQ "va" "vb") (@q_scratch)).
Proof.
  exact (blkValid_of_spec (lnSpec (lnQ "va" "vb") (@q_scratch))
           (withBlksV noBlk (ln_annot (lnQ "va" "vb"))) _
           eq_refl eq_refl valid_q_loop).
Qed.

(* ---- 5. THE SEGMENTS ------------------------------------------------------ *)

Definition msS_annotV : list (AnnotInstrV blkValid) :=
  withBlksV (blkAt 151 divremBlk divrem_valid noBlk) msS_annot.

Lemma msS_valid : blkValid msSBlk.
Proof. exact (blkValid_of_spec msSSpec msS_annotV _ eq_refl eq_refl valid_msS). Qed.

Definition msM_annotV : list (AnnotInstrV blkValid) :=
  withBlksV (blkAt 191 (mwfBlk "vs" "vg" "vd") mwf_valid noBlk) msM_annot.

Lemma msM_valid : blkValid msMBlk.
Proof. exact (blkValid_of_spec msMSpec msM_annotV _ eq_refl eq_refl valid_msM). Qed.

Definition msT_annotV : list (AnnotInstrV blkValid) :=
  withBlksV (blkAt 101 (addBlk "va" "vb") add_valid
            (blkAt 130 (subBlk "va" "vb") sub_valid noBlk)) msT_annot.

Lemma msT_valid : blkValid msTBlk.
Proof. exact (blkValid_of_spec msTSpec msT_annotV _ eq_refl eq_refl valid_msT). Qed.

(* ---- 6. THE FUNCTION: S 20, M 30, q-loop 105, T 134, divrem 171 ----------- *)

Definition ms_fn_annotV : list (AnnotInstrV blkValid) :=
  withBlksV (blkAt 20 msSBlk msS_valid
            (blkAt 30 msMBlk msM_valid
            (blkAt 105 (lnBlk (lnQ "va" "vb") (@q_scratch)) q_loop_valid
            (blkAt 134 msTBlk msT_valid
            (blkAt 171 divremBlk divrem_valid noBlk))))) RsaMuladdFn.fn_annot.

(* the exit r is public: fn_pre's secLeak r *)
Lemma ms_fn_valid : blkValid RsaMuladdFn.fnBlk.
Proof.
  exact (blkValid_of_spec RsaMuladdFn.fnSpec ms_fn_annotV _ eq_refl eq_refl
           RsaMuladdFn.valid_fn).
Qed.
