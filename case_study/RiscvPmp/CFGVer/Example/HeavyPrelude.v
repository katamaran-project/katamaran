(* ========================================================================= *)
(* Example/HeavyPrelude.v — the shared Iris import block of the HEAVY        *)
(* example files (the Result files and the *Valid files that use Adequacy /  *)
(* GenCompose).  PLAN-cleanup Phase 6 step 1: the same 26-line block was     *)
(* repeated in 15 files.                                                     *)
(*                                                                           *)
(* A heavy file puts                                                         *)
(*   From Katamaran Require Import RiscvPmp.CFGVer.Example.HeavyPrelude.     *)
(* AFTER its own Require list (it needs SpecIris / Adequacy loaded; this     *)
(* file requires only what the Import lines below name).  It is a separate   *)
(* file from Example/Prelude.v so that Prelude stays free of Iris / EndToEnd *)
(* (CFGVer/CLAUDE.md).  The libraries the old block only `Require`d (no      *)
(* Import) are only Required here too.                                       *)
(* ========================================================================= *)

From Coq Require Import
     ZArith.ZArith Lists.List micromega.Lia Strings.String.
From Katamaran Require Import
     Notations Bitvector Semantics
     RiscvPmp.CFGVer.Spec RiscvPmp.Machine RiscvPmp.Sig
     RiscvPmp.IrisModelBinary RiscvPmp.IrisInstanceBinary.
From stdpp Require Import gmap.

From iris.base_logic Require Export lib.gen_heap lib.iprop invariants.
From iris.bi Require interface big_op.
From iris.algebra Require dfrac big_op.
From iris.program_logic Require weakestpre adequacy.
From iris.proofmode Require string_ident tactics.
From stdpp Require namespaces.
From Equations Require Export Equations.

Export RiscvPmpProgram.

Export ctx.resolution.
Export ctx.notations.
Export bv.notations.
Export env.notations.
Export ListNotations.

Export RiscvPmpCFGVerifExecutor.
Export Assembly.
Export RiscvPmp.Sig.
Export iris.proofmode.tactics.
Export IrisInstanceBinary.
Export RiscvPmpIrisInstance2.
Export RiscvPmpSemantics.
Export RiscvPmpIrisAdeqParams2.
Export SmallStepNotations.
Export IrisModelBinary.RiscvPmpIrisBase2.
