(* ========================================================================= *)
(* Example/Rsa/RsaSquare.v -- PLAN-rsa.md Phase 5d: br_i31_modpow_opt's     *)
(* SQUARING LOOP (src/int/i31_modpow2.c)                                    *)
(*                                                                           *)
(*     for (i = 0; i < k; i ++) {                                           *)
(*       br_i31_montymul(t1, x, x, m, m0i);                                 *)
(*       memcpy(x, t1, mlen);                                               *)
(*     }                                                                     *)
(*                                                                           *)
(* LIGHT, VCs only.  Indices into RsaModpowLink.mp_instrs (modpow at 0):    *)
(*   150..155  .LBB0_18: a0..a4 := t1, x, x, m, m0i; jal br_i31_montymul    *)
(*   156..159  a0, a1, a2 := x, t1, s4 (the byte count); jal memcpy         *)
(*   160..161  s10 -= 1; bnez s10 -> 150                                     *)
(*   162       mv s10,s6 (the exit)                                          *)
(* The callees are BLOCKS at their own first instruction: montymul (5b's    *)
(* square variant, RsaMontymulSq.fnsBlk) at 569, memcpy (RsaMemcpy.mfBlk)   *)
(* at 939; the segment is contiguous, so its code is mp 150..947 (798).     *)
(*                                                                           *)
(* The VIEW CHANGE: montymul works on words (header ↦ₘ + limbs), memcpy on  *)
(* bytes.  After montymul (before 156) each operand's header joins its      *)
(* limbs (add_first) and goes to bytes (to_bytes: count 4·t_mw h, the s4 of *)
(* the prologue's `srli s4,…,5; slli s4,s4,2`); after memcpy (before 160)   *)
(* back to words (of_bytes; its t_mw h <u 2^30 the solver derives from the  *)
(* shift, so D19's invariant fact was dropped) and the header taken         *)
(* off again (take_first; t_mw h ≠ 0 likewise derived, from 0 <u h).        *)
(* x's header is an ENTRY parameter hx (D18): the caller's x arrives with   *)
(* any header, every trip leaves it h (memcpy copies t1's, which montymul   *)
(* wrote).  t1's header hd likewise.  No `c ≠ 0`: the loop is partial-      *)
(* correctness, c = 0 wraps and still calls itself.                         *)
(* ========================================================================= *)
From Katamaran Require Import RiscvPmp.CFGVer.Example.Prelude.
From Katamaran Require Import RiscvPmp.CFGVer.GenSegment.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamClose.
From Katamaran Require Import RiscvPmp.CFGVer.Example.InvLint.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaMemcpy.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaModpowLink.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaMontymulOuter.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaMontymulFn.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaMontymulSq.
(* last: its t_end shadows RsaMemcpy's *)
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaSpikeSub.

(* ------------------------------------------------------------------------ *)
(* THE LOOP: mp indices 150..161, exit 162 (offset 48)                      *)
(* ------------------------------------------------------------------------ *)
(* FIXED: q the code base; sp; m, m0i, x, t1 (s0, s1, s3, s5); h m's header *)
(* (the announced bit length); v2, v6..v9, v11 the s-registers the loop     *)
(* only carries; VM m's limbs.  ENTRY: c the trips to go (s10), hx and hd   *)
(* x's and t1's header words.  The limb values are ∃.                       *)
Definition sqF : LCtx :=
  ["q"∷ty_xlenbits; "sp"∷ty_xlenbits; "m"∷ty_xlenbits; "m0i"∷ty_xlenbits;
   "x"∷ty_xlenbits; "t1"∷ty_xlenbits; "h"∷ty_xlenbits;
   "v2"∷ty_xlenbits; "v6"∷ty_xlenbits; "v7"∷ty_xlenbits; "v8"∷ty_xlenbits;
   "v9"∷ty_xlenbits; "v11"∷ty_xlenbits; "VM"∷clemv_ty 4].
Definition sqE : LCtx := ["c"∷ty_xlenbits; "hx"∷ty_xlenbits; "hd"∷ty_xlenbits].
Definition sqCtx : LCtx := sqF ▻▻ sqE.
Definition sqP : LCtx := sqCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits.

(* the s-registers bar s10, pinned (a notation: elaborated in pre and post) *)
Local Notation sq_saved :=
  ( X2 ↦ᵣ term_var "sp"
    ∗ S0 ↦ᵣ term_var "m" ∗ S1 ↦ᵣ term_var "m0i" ∗ S2 ↦ᵣ term_var "v2"
    ∗ S3 ↦ᵣ term_var "x" ∗ S4 ↦ᵣ clem_x4 (t_mw (term_var "h"))
    ∗ S5 ↦ᵣ term_var "t1" ∗ S6 ↦ᵣ term_var "v6" ∗ S7 ↦ᵣ term_var "v7"
    ∗ S8 ↦ᵣ term_var "v8" ∗ S9 ↦ᵣ term_var "v9" ∗ S11 ↦ᵣ term_var "v11" )%asn.

(* ra, the a- and t-registers: any value *)
Local Notation sq_scratch :=
  ( asn.exist "w1" ty_xlenbits (X1 ↦ᵣ term_var "w1")
    ∗ asn.exist "w10" ty_xlenbits (A0 ↦ᵣ term_var "w10")
    ∗ asn.exist "w11" ty_xlenbits (A1 ↦ᵣ term_var "w11")
    ∗ asn.exist "w12" ty_xlenbits (A2 ↦ᵣ term_var "w12")
    ∗ asn.exist "w13" ty_xlenbits (A3 ↦ᵣ term_var "w13")
    ∗ asn.exist "w14" ty_xlenbits (A4 ↦ᵣ term_var "w14")
    ∗ asn.exist "w15" ty_xlenbits (A5 ↦ᵣ term_var "w15")
    ∗ asn.exist "w16" ty_xlenbits (A6 ↦ᵣ term_var "w16")
    ∗ asn.exist "w17" ty_xlenbits (A7 ↦ᵣ term_var "w17")
    ∗ asn.exist "w5" ty_xlenbits (T0 ↦ᵣ term_var "w5")
    ∗ asn.exist "w6" ty_xlenbits (T1 ↦ᵣ term_var "w6")
    ∗ asn.exist "w7" ty_xlenbits (T2 ↦ᵣ term_var "w7")
    ∗ asn.exist "w28" ty_xlenbits (T3 ↦ᵣ term_var "w28")
    ∗ asn.exist "w29" ty_xlenbits (T4 ↦ᵣ term_var "w29")
    ∗ asn.exist "w30" ty_xlenbits (T5 ↦ᵣ term_var "w30")
    ∗ asn.exist "w31" ty_xlenbits (T6 ↦ᵣ term_var "w31") )%asn.

(* `_g`: montymul's `h <u 65536` as a parameter (negative control (c2)).
   No `t_mw h <u 2^30` (of_bytes) and no `t_mw h ≠ 0` (take_first): the
   solver derives both from the shift (63 + h) >> 5 and 0 <u h (D19
   superseded) *)
Definition sq_pre_g (hb : Assertion (sqCtx ▻ "a"∷ty_xlenbits))
    : Assertion (sqCtx ▻ "a"∷ty_xlenbits) :=
  ( sq_saved ∗ S10 ↦ᵣ term_var "c"
    ∗ secLeakvar "sp" ∗ fn_frame (term_var "sp")
    ∗ term_var "x" ↦ₘ term_var "hx" ∗ asn_in_range_at (term_var "x")
    ∗ asn.exist "VX" (clemv_ty 4) (fn_limbs "yv" (term_var "x") (term_var "h") (term_var "VX"))
    ∗ term_var "t1" ↦ₘ term_var "hd" ∗ asn_in_range_at (term_var "t1")
    ∗ asn.exist "dv" (clemv_ty 4) (fn_limbs "dd" (term_var "t1") (term_var "h") (term_var "dv"))
    ∗ term_var "m" ↦ₘ term_var "h" ∗ asn_in_range_at (term_var "m")
    ∗ fn_limbs "mv" (term_var "m") (term_var "h") (term_var "VM")
    ∗ secLeakvar "x" ∗ secLeakvar "t1" ∗ secLeakvar "m" ∗ secLeakvar "h" ∗ secLeakvar "c"
    ∗ asn.formula (formula_relop bop.bvult (term_val ty_xlenbits bv.zero) (term_var "h"))
    ∗ hb
    ∗ sq_scratch )%asn.
Definition sq_pre : Assertion (sqCtx ▻ "a"∷ty_xlenbits) :=
  sq_pre_g (asn.formula (formula_relop bop.bvult (term_var "h") (term_val ty_xlenbits (bv.of_N 65536)))).

(* at the exit: s10 = 0, x and t1 each with header h and any limbs, m
   unchanged.  `_g`: x's header as a parameter (negative control (c3)) *)
Definition sq_post_g (xh : Term sqP ty_xlenbits) : Assertion sqP :=
  ( sq_saved ∗ S10 ↦ᵣ term_val ty_xlenbits bv.zero
    ∗ fn_frame (term_var "sp")
    ∗ term_var "x" ↦ₘ xh
    ∗ asn.exist "VX" (clemv_ty 4) (fn_limbs "yv" (term_var "x") (term_var "h") (term_var "VX"))
    ∗ term_var "t1" ↦ₘ term_var "h"
    ∗ asn.exist "dv" (clemv_ty 4) (fn_limbs "dd" (term_var "t1") (term_var "h") (term_var "dv"))
    ∗ term_var "m" ↦ₘ term_var "h"
    ∗ fn_limbs "mv" (term_var "m") (term_var "h") (term_var "VM")
    ∗ sq_scratch )%asn.
Definition sq_post : Assertion sqP := sq_post_g (term_var "h").

Definition sq_instrs : list AST := List.firstn 798 (List.skipn 150 mp_instrs).

Definition sqSpec : SegSpec sqF sqE :=
  MkSegSpec "q" (ExitOff 48) sq_instrs 30 [] sq_pre sq_post.
Definition sqRec : @CFGVerifierContract sqCtx := ss_contract sqSpec.
Definition sqBlk : BlkAnnot := ss_blk sqSpec.

(* 6 (mv a0,s3, montymul's return): both operands to bytes; 10 (addi s10,
   memcpy's return): both back to words; 419 montymul and 789 memcpy (t1
   "dd" the source, x "yv" the destination): BLOCKS.  `_g`: the two ghost
   lists as parameters (negative control (c1)) *)
Definition sq_annot_g (tb fb : list Annot) : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before :=
                   if Nat.eqb i 6 then tb else if Nat.eqb i 10 then fb else nil
               ; ai_instr := ins
               ; ai_ghost_after := nil
               ; ai_block := if Nat.eqb i 419 then Some fnsBlk
                             else if Nat.eqb i 789 then Some (mfBlk "dd" "yv") else None |})
    (List.combine (List.seq 0 (length sq_instrs)) sq_instrs).
Definition sq_to_bytes : list Annot :=
  [ cl (clem_arrv_add_first 4 4 "dd"); cl (clem_arrv_to_bytes "dd")
  ; cl (clem_arrv_add_first 4 4 "yv"); cl (clem_arrv_to_bytes "yv") ].
Definition sq_of_bytes : list Annot :=
  [ cl (clem_arrv_of_bytes "dd"); cl (clem_arrv_take_first 4 4 "dd")
  ; cl (clem_arrv_of_bytes "yv"); cl (clem_arrv_take_first 4 4 "yv") ].
Definition sq_annot : list AnnotInstr := sq_annot_g sq_to_bytes sq_of_bytes.

Example sq_lint : (unbare_exists sq_pre, unbare_exists sq_post) = ([], []) := eq_refl.

(* THE LOCAL CLOSER ARM.  Two leaves `vh = SyncVal h`: x's and t1's header
   after the round trip.  The header reaches them through a chain of RelVal
   equations (the cons, regroup, memcpy's source = destination, the takes)
   with no variable side to substitute; rv_leaf's congruence arm sees the
   pairs whole.  Split every equation into its two projections, then
   congruence (5b's debug arm `ms_chain`, ZZMontymulSqDbg.v). *)
Ltac sq_chain :=
  cbn -[Erasure.inst_symprop] in *;
  repeat match goal with v : RelVal _ |- _ =>
    is_var v; let l := fresh "l" in let r := fresh "r" in destruct v as [l r] end;
  cbn -[Erasure.inst_symprop bv.add bv.mul bv.shiftl bv.shiftr bv.land bv.sext bv.unsigned
        bv.of_N bv.ult bv.ule] in *;
  repeat match goal with H : @eq (RelVal _) _ _ |- _ =>
    pose proof (f_equal ty.projLeftRV H); pose proof (f_equal ty.projRightRV H); clear H end;
  cbn -[Erasure.inst_symprop bv.add bv.mul bv.shiftl bv.shiftr bv.land bv.sext bv.unsigned
        bv.of_N bv.ult bv.ule] in *;
  apply ty.RV_ext; cbn -[Erasure.inst_symprop]; congruence.

(* MuladdParamClose.mb_search / solve_mb_vc with the arm after rv_leaf *)
Ltac mb_search_sq :=
  lazymatch goal with
  | |- exists _, _ =>
      (repeat eexists; repeat split;
       try (lazymatch goal with
            | |- Erasure.inst_eformula' _ _ => cbn -[Erasure.inst_symprop ty.SyncVal]
            | |- Erasure.inst_eq _ _ => cbn -[Erasure.inst_symprop ty.SyncVal] end);
       try mb_eq_evar); mb_search_sq
  | |- _ /\ _ => split; mb_search_sq
  | |- True => exact I
  | |- forall _, _ => intro; mb_search_sq
  | |- _ \/ _ => first [ left; mb_search_sq | right; mb_search_sq ]
  | |- _ => first [ solve [ rv_leaf ] | solve [ sq_chain ] ]
  end.
Ltac solve_sq_vc :=
  intros; vm_compute; solve_vc;
  try solve_symbase_fetch;
  cbn [Erasure.inst_symprop];
  cbn -[Erasure.inst_symprop] in * |- ;
  erasure_norm; cbn -[Erasure.inst_symprop ty.SyncVal];
  mb_search_sq.

Lemma valid_sq : cfg_vc_loop sqBlk sq_annot.
Proof. Time solve_sq_vc. Qed.

(* NEGATIVE CONTROLS (each must FAIL) *)
(* (c1) no view change after montymul: memcpy's block finds no byte arrays *)
Goal cfg_vc_loop sqBlk (sq_annot_g [] sq_of_bytes).
Proof. Time Fail solve [solve_sq_vc]. Abort.
(* (c2) no `h <u 65536`: montymul's block cannot be consumed *)
Goal cfg_vc_loop (ss_blk (MkSegSpec (F := sqF) (E := sqE) "q" (ExitOff 48) sq_instrs 30 []
                    (sq_pre_g ⊤%asn) sq_post)) sq_annot.
Proof. Time Fail solve [solve_sq_vc]. Abort.
(* (c3) x's header claimed unchanged (memcpy overwrites it with t1's h) *)
Goal cfg_vc_loop (ss_blk (MkSegSpec (F := sqF) (E := sqE) "q" (ExitOff 48) sq_instrs 30 []
                    sq_pre (sq_post_g (term_var "hx")))) sq_annot.
Proof. Time Fail solve [solve_sq_vc]. Abort.
