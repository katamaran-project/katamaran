(* ========================================================================= *)
(* Example/Rsa/RsaMontymulCallees.v -- PLAN-rsa.md Phase 3c.  LIGHT, VCs    *)
(* only.                                                                     *)
(*                                                                           *)
(* br_i31_montymul (RsaMontymulFn.v) calls memset on d's limbs, tag "dd",    *)
(* and br_i31_sub on (d, m), tags ("dd", "mv").  The callee contracts are    *)
(* tag-parametric, but their VCs were proven only at the spikes' own tags    *)
(* ("dv" in RsaMemset.v, ("va", "vb") in RsaSpikeSub.v).  This file reruns   *)
(* the same four VCs at montymul's tags, so the heavy validity chain         *)
(* (RsaMontymulValid.v) can use them.  Same proofs, unchanged.               *)
(* ========================================================================= *)
From Katamaran Require Import RiscvPmp.CFGVer.Example.Prelude.
From Katamaran Require Import RiscvPmp.CFGVer.GenSegment.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamClose.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamLoopN.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaMemset.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaSpikeSub.

(* memset's byte loop and memset itself, on d's limbs *)
Lemma valid_msl_loop_dd : cfg_vc_loop (mslBlk "dd") msl_annot.
Proof. Time solve_mb_vc. Qed.

Lemma valid_mfs_dd : cfg_vc_loop (selfBlk (mfsRec "dd")) (mfs_annot "dd").
Proof. Time solve_mb_vc. Qed.

(* br_i31_sub's word loop and br_i31_sub itself, a = d, b = m *)
Lemma valid_sub_loop_dd :
  cfg_vc_loop (lnBlk (lnSub "dd" "mv") (@sub_scratch)) (ln_annot (lnSub "dd" "mv")).
Proof. Time solve_mb_vc. Qed.

Lemma valid_sub_dd : cfg_vc_loop (selfBlk (subRec "dd" "mv")) (sub_annot "dd" "mv").
Proof. Time solve_mb_vc. Qed.
