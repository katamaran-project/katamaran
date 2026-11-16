(* ========================================================================= *)
(* Example/Rsa/RsaTmontValid.v -- PLAN-rsa.md Phase 4e.  HEAVY half of      *)
(* br_i31_to_monty: every block is VALID (blkValid).                         *)
(*                                                                           *)
(*   muladd_small (ms_fn_valid)                           RsaMuladdValid.v   *)
(*   the loop (muladd_small at its index 12)              RsaTmont.v         *)
(*   fn (the loop at 11)                                  RsaTmont.v         *)
(*                                                                           *)
(* Each step is blkValid_of_spec, as in RsaMuladdValid.v.  No end theorem   *)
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
     RiscvPmp.CFGVer.Example.Rsa.RsaDivrem
     RiscvPmp.CFGVer.Example.Rsa.RsaMemmove
     RiscvPmp.CFGVer.Example.Rsa.RsaAdd
     RiscvPmp.CFGVer.Example.Rsa.RsaMuladd
     RiscvPmp.CFGVer.Example.Rsa.RsaMuladdM
     RiscvPmp.CFGVer.Example.Rsa.RsaMuladdFn
     RiscvPmp.CFGVer.Example.Rsa.RsaMuladdValid
     RiscvPmp.CFGVer.Example.Rsa.RsaTmont.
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

(* ---- 1. THE LOOP, muladd_small AT ITS INDEX 12 ---------------------------- *)

Definition tml_annotV : list (AnnotInstrV blkValid) :=
  withBlksV (blkAt 12 RsaMuladdFn.fnBlk ms_fn_valid noBlk) tml_annot.

Lemma tm_loop_valid : blkValid tmlBlk.
Proof. exact (blkValid_of_spec tmlSpec tml_annotV _ eq_refl eq_refl valid_tm_loop). Qed.

(* ---- 2. THE FUNCTION, THE LOOP AT 11 -------------------------------------- *)

Definition tm_annotV : list (AnnotInstrV blkValid) :=
  withBlksV (blkAt 11 tmlBlk tm_loop_valid noBlk) tm_annot.

(* the exit r is public: tm_pre's secLeak r *)
Lemma tm_fn_valid : blkValid tmBlk.
Proof. exact (blkValid_of_spec tmSpec tm_annotV _ eq_refl eq_refl valid_tm). Qed.
