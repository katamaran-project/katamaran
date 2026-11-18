(* ========================================================================= *)
(* Example/Rsa/RsaMontymulSqValid.v -- PLAN-rsa.md Phase 5b (D12, D15).    *)
(* HEAVY half of the SQUARE montymul, montymul(d, x, x, m, m0i): every       *)
(* block is VALID (blkValid), innermost first.                               *)
(*                                                                           *)
(*   msb (square outer body; mmq at 16, mmt at 122)       RsaMontymulSq.v   *)
(*   mso (square outer loop; msb at 5)                    RsaMontymulSq.v   *)
(*   fns (square montymul; mso 48, msb 53, mfs 230, sub 237)                *)
(*                                                                           *)
(* The inner loops (mmt, mmq) and the callees (memset, br_i31_sub at        *)
(* ("dd","mv")) are the stock ones, with their validity from                *)
(* RsaMontymulValid.v, as are withBlksV / blkAt / noBlk.                    *)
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
     RiscvPmp.CFGVer.Example.Rsa.RsaMontymul
     RiscvPmp.CFGVer.Example.Rsa.RsaMontymulOuter
     RiscvPmp.CFGVer.Example.Rsa.RsaMontymulFn
     RiscvPmp.CFGVer.Example.Rsa.RsaMontymulValid
     RiscvPmp.CFGVer.Example.Rsa.RsaMontymulSq.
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

(* ---- 1. THE SQUARE OUTER BODY, mmq AT 16 AND mmt AT 122 ------------------- *)

Definition msb_annotV : list (AnnotInstrV blkValid) :=
  withBlksV (blkAt 16 mmqBlk mmq_valid (blkAt 122 mmtBlk mmt_valid noBlk)) msb_annot.

Lemma msb_erase : List.map eraseV msb_annotV = msb_annot.
Proof. reflexivity. Qed.

Lemma msb_code : List.map aiv_instr msb_annotV = mmb_instrs.
Proof. reflexivity. Qed.

Lemma msb_valid : blkValid msbBlk.
Proof. exact (blkValid_of_spec msbSpec msb_annotV _ msb_code msb_erase valid_msb). Qed.

(* ---- 2. THE SQUARE OUTER LOOP, msb AT 5 ----------------------------------- *)

Definition mso_annotV : list (AnnotInstrV blkValid) :=
  withBlksV (blkAt 5 msbBlk msb_valid noBlk) mso_annot.

Lemma mso_erase : List.map eraseV mso_annotV = mso_annot.
Proof. reflexivity. Qed.

Lemma mso_code : List.map aiv_instr mso_annotV = mmo_instrs.
Proof. reflexivity. Qed.

Lemma mso_valid : blkValid msoBlk.
Proof. exact (blkValid_of_spec msoSpec mso_annotV _ mso_code mso_erase valid_mso). Qed.

(* ---- 3. THE SQUARE FUNCTION: mso 48, msb 53, memset 230, sub 237 ---------- *)

Definition fns_annotV : list (AnnotInstrV blkValid) :=
  withBlksV (blkAt 48 msoBlk mso_valid
            (blkAt 53 msbBlk msb_valid
            (blkAt 230 (mfsBlk "dd") mfs_valid_dd
            (blkAt 237 (subBlk "dd" "mv") sub_valid_dd noBlk)))) fns_annot.

Lemma fns_erase : List.map eraseV fns_annotV = fns_annot.
Proof. reflexivity. Qed.

Lemma fns_code : List.map aiv_instr fns_annotV = fn_instrs.
Proof. reflexivity. Qed.

(* the exit r is public, as in fn_valid *)
Lemma fns_valid : blkValid fnsBlk.
Proof. exact (blkValid_of_spec fnsSpec fns_annotV _ fns_code fns_erase valid_fns). Qed.
