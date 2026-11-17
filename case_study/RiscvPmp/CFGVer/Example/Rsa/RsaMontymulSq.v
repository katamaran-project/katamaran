(* ========================================================================= *)
(* Example/Rsa/RsaMontymulSq.v -- PLAN-rsa.md Phase 5b (D12, D15): the      *)
(* SQUARE variant of br_i31_montymul, montymul(d, x, x, m, m0i), the call   *)
(* br_i31_modpow_opt makes with x = y.  LIGHT: VCs only; validity in        *)
(* RsaMontymulSqValid.v.                                                     *)
(*                                                                           *)
(* Same code as RsaMontymulOuter.v / RsaMontymulFn.v; only the statements   *)
(* change.  x = y is ONE array, tag "yv", value VX, through the body, the   *)
(* outer loop and the function (D15): `A0 ↦ u` and u's bounds replace       *)
(* x_state's done/rest arrays.  x's single read (body index 3, lw x[u+1])   *)
(* is cut LOCALLY:                                                           *)
(*   0 (before)  split "yv" "ya" "yb" A0  (a0 = u: x[1..u] | x[u+1..n])     *)
(*   3 (before)  take_first "yb"          (x[u+1])                          *)
(*   3 (after)   add_first "yb"; join "ya" "yb" "yv"  (whole again)         *)
(* index 4 (y[1]), the cut at 9 and the latch's joins are the stock ones.  *)
(* The inner loops (mmqBlk, mmtBlk), the latch code and the callees are     *)
(* reused as they are.                                                       *)
(*                                                                           *)
(* Sections: 1 the body (msb), 2 the outer loop (mso), 3 the function (fns, *)
(* the stock function's ghosts minus x's seed at 29 and join at 203).       *)
(* The split at 0 substitutes VX := ya ++ yb, so the take at 4 and the split *)
(* at 9 meet in a value CHAIN (no variable side to substitute); rv_leaf's   *)
(* congruence fallback (MuladdParamClose.v) closes those two leaves.        *)
(* Cost (2026-11-17, -vok): msb 70 s, mso 6.6 s, fns 431 s (stock fn 422 s);*)
(* the file 719 s user, 11.5 GB peak.                                        *)
(* ========================================================================= *)
From Katamaran Require Import RiscvPmp.CFGVer.Example.Prelude.
From Katamaran Require Import RiscvPmp.CFGVer.GenSegment.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamClose.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamLoopN.
From Katamaran Require Import RiscvPmp.CFGVer.Example.InvLint.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaMemset.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaMontymul.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaMontymulOuter.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaMontymulFn.
(* last: its t_end (p + (t_mw h << 2)) shadows RsaMemset's *)
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaSpikeSub.

(* ------------------------------------------------------------------------ *)
(* 1. THE BODY (.LBB0_3), square: one limb x[u+1]; entered with u <u n.     *)
(* ------------------------------------------------------------------------ *)
Definition msbCtx : LCtx :=
  ["q"∷ty_xlenbits; "x"∷ty_xlenbits; "m"∷ty_xlenbits; "d"∷ty_xlenbits;
   "n"∷ty_xlenbits; "L4"∷ty_xlenbits; "R"∷ty_xlenbits; "sp"∷ty_xlenbits; "m0i"∷ty_xlenbits;
   "VX"∷clemv_ty 4; "VM"∷clemv_ty 4].

(* mmb_facts without y *)
Definition ms_facts : Assertion (msbCtx ▻ "a"∷ty_xlenbits) :=
  ( asn.formula (formula_propeq (term_var "n")
        (term_binop bop.bvadd (term_var "L4") (term_var "R")))
    ∗ asn.formula (formula_relop bop.bvult (term_var "R") (term_val ty_xlenbits (bv.of_N 4)))
    ∗ unroll_cong 4 (term_var "n") (term_var "R")
    ∗ asn.formula (formula_relop bop.neq (term_var "n") (term_val ty_xlenbits bv.zero))
    ∗ lt30 (term_var "n") ∗ lt30 (term_var "L4")
    ∗ secLeakvar "x" ∗ secLeakvar "m" ∗ secLeakvar "d"
    ∗ secLeakvar "n" ∗ secLeakvar "L4" ∗ secLeakvar "R" ∗ secLeakvar "sp" )%asn.

Definition msb_pre : Assertion (msbCtx ▻ "a"∷ty_xlenbits) :=
  ( asn.exist "u" ty_xlenbits
      ( A0 ↦ᵣ term_var "u"
        ∗ asn.formula (formula_relop bop.bvult (term_var "u") (term_var "n"))
        ∗ secLeakvar "u" )
    ∗ clem_arrv 4 4 "yv" (t_add (term_var "x") 4) (term_var "n")
        (t_off (term_var "x") (term_var "n") 4) (term_var "VX")
    ∗ clem_arrv 4 4 "mv" (t_add (term_var "m") 4) (term_var "n")
        (t_off (term_var "m") (term_var "n") 4) (term_var "VM")
    ∗ asn.exist "dv" (clemv_ty 4)
        (clem_arrv 4 4 "dd" (term_var "d") (t_add (term_var "n") 1)
           (t_off (term_var "d") (term_var "n") 4) (term_var "dv"))
    ∗ mmb_regs (term_var "x") (term_var "x") (term_var "m") (term_var "d")
        (term_var "n") (term_var "L4") (term_var "sp") (term_var "m0i")
    ∗ ms_facts
    ∗ mmb_scratch )%asn.

(* the latch's entry: a0 = u + 1 <=u n; x (as y) and m cut at L4, d in the
   inner loops' end shape, all as mmb_post *)
Definition msb_post : Assertion (msbCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( asn.exist "u" ty_xlenbits
      ( A0 ↦ᵣ term_var "u"
        ∗ asn.formula (formula_relop bop.bvule (term_var "u") (term_var "n"))
        ∗ secLeakvar "u" )
    ∗ asn.exist "y1" (clemv_ty 4) (asn.exist "y2" (clemv_ty 4)
      ( clem_arrv 4 4 "yq" (t_add (term_var "x") 4) (term_var "L4")
          (t_off (term_var "x") (term_var "L4") 4) (term_var "y1")
        ∗ clem_arrv 4 4 "yt" (t_off (term_var "x") (term_var "L4") 4) (term_var "R")
          (t_off (term_var "x") (term_var "n") 4) (term_var "y2")
        ∗ asn.formula (formula_propeq (term_var "VX")
            (term_binop bop.append (term_var "y1") (term_var "y2"))) ))
    ∗ asn.exist "m1" (clemv_ty 4) (asn.exist "m2" (clemv_ty 4)
      ( clem_arrv 4 4 "mq" (t_add (term_var "m") 4) (term_var "L4")
          (t_off (term_var "m") (term_var "L4") 4) (term_var "m1")
        ∗ clem_arrv 4 4 "mt" (t_off (term_var "m") (term_var "L4") 4) (term_var "R")
          (t_off (term_var "m") (term_var "n") 4) (term_var "m2")
        ∗ asn.formula (formula_propeq (term_var "VM")
            (term_binop bop.append (term_var "m1") (term_var "m2"))) ))
    ∗ asn.exist "dd" (clemv_ty 4) (asn.exist "dw" (clemv_ty 4)
      (asn.exist "dq" (clemv_ty 4) (asn.exist "dt" (clemv_ty 4)
      ( clem_arrv 4 4 "dd" (term_var "d") (term_var "n")
          (t_off (term_var "d") (term_var "n") 0) (term_var "dd")
        ∗ clem_arrv 4 4 "dw" (t_off (term_var "d") (term_var "n") 0) (tv 1)
          (t_off (term_var "d") (term_var "n") 4) (term_var "dw")
        ∗ clem_arrv 4 4 "dq" (t_off (term_var "d") (term_var "L4") 4) (tv 0)
          (t_off (term_var "d") (term_var "L4") 4) (term_var "dq")
        ∗ clem_arrv 4 4 "dt" (t_off (term_var "d") (term_var "n") 4) (tv 0)
          (t_off (term_var "d") (term_var "n") 4) (term_var "dt") ))))
    ∗ mmb_regs (term_var "x") (term_var "x") (term_var "m") (term_var "d")
        (term_var "n") (term_var "L4") (term_var "sp") (term_var "m0i")
    ∗ mmb_scratch )%asn.

Definition msbSpec : SegSpec msbCtx [ctx] :=
  MkSegSpec "q" (ExitOff 4294967276) mmb_instrs 40 [] msb_pre msb_post.
Definition msbRec : @CFGVerifierContract msbCtx := ss_contract msbSpec.
Definition msbBlk : BlkAnnot := ss_blk msbSpec.

(* mmb_annot with x's read cut locally (D15): `_g` the cut's ghosts as
   parameters (negative control) *)
Definition msb_annot_g (cut join : list Annot) : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before :=
                   if Nat.eqb i 0 then cut
                   else if Nat.eqb i 3 then [ cl (clem_arrv_take_first 4 4 "yb") ]
                   else if Nat.eqb i 4 then [ cl (clem_arrv_take_first 4 4 "yv") ]
                   else if Nat.eqb i 5 then List.app d_split [ cl (clem_arrv_take_first 4 4 "dr") ]
                   else nil
               ; ai_instr := ins
               ; ai_ghost_after :=
                   if Nat.eqb i 3 then join
                   else if Nat.eqb i 4 then [ cl (clem_arrv_add_first 4 4 "yv") ]
                   else if Nat.eqb i 5 then [ cl (clem_arrv_add_first 4 4 "dr") ]
                   else if Nat.eqb i 9 then
                     [ cl (clem_arrv_split 4 4 "yv" "yq" "yt" A1)
                     ; cl (clem_arrv_split 4 4 "mv" "mq" "mt" A1)
                     ; cl (clem_arrv_split 4 4 "dr" "dq" "dt" A1) ]
                   else nil
               ; ai_block := if Nat.eqb i 16 then Some mmqBlk
                             else if Nat.eqb i 122 then Some mmtBlk else None |})
    (List.combine (List.seq 0 (length mmb_instrs)) mmb_instrs).
Definition msb_cut : list Annot := [ cl (clem_arrv_split 4 4 "yv" "ya" "yb" A0) ].
Definition msb_join : list Annot :=
  [ cl (clem_arrv_add_first 4 4 "yb"); cl (clem_arrv_join 4 4 "ya" "yb" "yv") ].
Definition msb_annot : list AnnotInstr := msb_annot_g msb_cut msb_join.

Example msb_lint : (unbare_exists msb_pre, unbare_exists msb_post) = ([], []) := eq_refl.

Lemma valid_msb : cfg_vc_loop msbBlk msb_annot.
Proof. Time solve_mb_vc. Qed.

(* ------------------------------------------------------------------------ *)
(* 2. THE OUTER LOOP, square: the stock latch + the square body at 5         *)
(* ------------------------------------------------------------------------ *)
#[local] Existing Instance asn.sub_assertion.
Definition mso_pre : Assertion (msbCtx ▻ "a"∷ty_xlenbits) :=
  asn.sep
    (subst msb_post (sub_snoc (sub_id _) ("an"∷ty_xlenbits) (term_var "a")))
    ms_facts.

(* at the exit (a0 = n): x, m and d whole *)
Definition mso_post : Assertion (msbCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( A0 ↦ᵣ term_var "n"
    ∗ clem_arrv 4 4 "yv" (t_add (term_var "x") 4) (term_var "n")
        (t_off (term_var "x") (term_var "n") 4) (term_var "VX")
    ∗ clem_arrv 4 4 "mv" (t_add (term_var "m") 4) (term_var "n")
        (t_off (term_var "m") (term_var "n") 4) (term_var "VM")
    ∗ asn.exist "dv" (clemv_ty 4)
        (clem_arrv 4 4 "dd" (term_var "d") (t_add (term_var "n") 1)
           (t_off (term_var "d") (term_var "n") 4) (term_var "dv"))
    ∗ mmb_regs (term_var "x") (term_var "x") (term_var "m") (term_var "d")
        (term_var "n") (term_var "L4") (term_var "sp") (term_var "m0i")
    ∗ mmb_scratch )%asn.

Definition msoSpec : SegSpec msbCtx [ctx] :=
  MkSegSpec "q" (ExitOff 620) mmo_instrs 20 [] mso_pre mso_post.
Definition msoRec : @CFGVerifierContract msbCtx := ss_contract msoSpec.
Definition msoBlk : BlkAnnot := ss_blk msoSpec.

(* the stock latch merge (mmo_merge) after the `sw` at 2; the body at 5 *)
Definition mso_annot : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before := nil
               ; ai_instr := ins
               ; ai_ghost_after := if Nat.eqb i 2 then mmo_merge else nil
               ; ai_block := if Nat.eqb i 5 then Some msbBlk else None |})
    (List.combine (List.seq 0 (length mmo_instrs)) mmo_instrs).

Example mso_lint : (unbare_exists mso_pre, unbare_exists mso_post) = ([], []) := eq_refl.

Lemma valid_mso : cfg_vc_loop msoBlk mso_annot.
Proof. Time solve_mb_vc. Qed.

(* ------------------------------------------------------------------------ *)
(* 3. THE FUNCTION, square: montymul(d, x, x, m, m0i)                        *)
(*    RsaMontymulFn.v's contract with y := x (a1 = a2 = x, one array "yv",   *)
(*    value VX); the stock ghosts minus x's (29's seed, 203's join).         *)
(* ------------------------------------------------------------------------ *)
Definition fnsCtx : LCtx :=
  ["q"∷ty_xlenbits; "r"∷ty_xlenbits; "sp"∷ty_xlenbits;
   "v0"∷ty_xlenbits; "v1"∷ty_xlenbits; "v2"∷ty_xlenbits; "v3"∷ty_xlenbits;
   "v4"∷ty_xlenbits; "v5"∷ty_xlenbits; "v6"∷ty_xlenbits; "v7"∷ty_xlenbits;
   "v8"∷ty_xlenbits; "v9"∷ty_xlenbits; "v10"∷ty_xlenbits; "v11"∷ty_xlenbits;
   "d"∷ty_xlenbits; "x"∷ty_xlenbits; "m"∷ty_xlenbits;
   "m0i"∷ty_xlenbits; "h"∷ty_xlenbits; "d0"∷ty_xlenbits;
   "dv"∷clemv_ty 4; "VX"∷clemv_ty 4; "VM"∷clemv_ty 4].

(* RsaMontymulFn.v's fn_saved (a Local Notation there) *)
Local Notation fns_saved :=
  ( X2 ↦ᵣ term_var "sp" ∗ S0 ↦ᵣ term_var "v0" ∗ S1 ↦ᵣ term_var "v1" ∗ S2 ↦ᵣ term_var "v2"
    ∗ S3 ↦ᵣ term_var "v3" ∗ S4 ↦ᵣ term_var "v4" ∗ S5 ↦ᵣ term_var "v5" ∗ S6 ↦ᵣ term_var "v6"
    ∗ S7 ↦ᵣ term_var "v7" ∗ S8 ↦ᵣ term_var "v8" ∗ S9 ↦ᵣ term_var "v9"
    ∗ S10 ↦ᵣ term_var "v10" ∗ S11 ↦ᵣ term_var "v11" )%asn.

Definition fns_pre : Assertion (fnsCtx ▻ "a"∷ty_xlenbits) :=
  ( X1 ↦ᵣ term_var "r"
    ∗ fns_saved ∗ secLeakvar "sp" ∗ fn_frame (term_var "sp")
    ∗ A0 ↦ᵣ term_var "d" ∗ secLeakvar "d"
    ∗ A1 ↦ᵣ term_var "x" ∗ A2 ↦ᵣ term_var "x" ∗ secLeakvar "x"
    ∗ A3 ↦ᵣ term_var "m" ∗ secLeakvar "m"
    ∗ A4 ↦ᵣ term_var "m0i"
    ∗ term_var "d" ↦ₘ term_var "d0" ∗ asn_in_range_at (term_var "d")
    ∗ fn_limbs "dd" (term_var "d") (term_var "h") (term_var "dv")
    ∗ fn_limbs "yv" (term_var "x") (term_var "h") (term_var "VX")
    ∗ term_var "m" ↦ₘ term_var "h" ∗ asn_in_range_at (term_var "m")
    ∗ fn_limbs "mv" (term_var "m") (term_var "h") (term_var "VM")
    ∗ secLeakvar "h"
    ∗ asn.formula (formula_relop bop.bvult (term_val ty_xlenbits bv.zero) (term_var "h"))
    ∗ asn.formula (formula_relop bop.bvult (term_var "h") (term_val ty_xlenbits (bv.of_N 65536))) )%asn.

Definition fns_post : Assertion (fnsCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( X1 ↦ᵣ term_var "r"
    ∗ fns_saved ∗ fn_frame (term_var "sp")
    ∗ sub_mem_out "dd" "mv" (term_var "d") (term_var "m") (term_var "h") (term_var "VM")
    ∗ fn_limbs "yv" (term_var "x") (term_var "h") (term_var "VX")
    ∗ term_var "m" ↦ₘ term_var "h"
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

Definition fnsSpec : SegSpec fnsCtx [ctx] :=
  MkSegSpec "q" (ExitRet "r") fn_instrs 120 fn_regs fns_pre fns_post.
Definition fnsRec : @CFGVerifierContract fnsCtx := ss_contract fnsSpec.
Definition fnsBlk : BlkAnnot := ss_blk fnsSpec.

Example fns_lint : (unbare_exists fns_pre, unbare_exists fns_post) = ([], []) := eq_refl.

Definition fns_ghosts (i : nat) : list Annot :=
  if Nat.eqb i 28 then [ cl (clem_arrv_to_bytes "dd") ]
  else if Nat.eqb i 29 then
    [ cl (clem_arrv_of_bytes_al "dd"); cl (clem_arrv_add_first 4 4 "dd") ]
  else if Nat.eqb i 206 then [ cl (clem_arrv_take_first 4 4 "dd") ]
  else nil.

Definition fns_block (i : nat) : option BlkAnnot :=
  if Nat.eqb i 48 then Some msoBlk
  else if Nat.eqb i 53 then Some msbBlk
  else if Nat.eqb i 230 then Some (mfsBlk "dd")
  else if Nat.eqb i 237 then Some (subBlk "dd" "mv")
  else None.

Definition fns_annot : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before := fns_ghosts i ; ai_instr := ins ; ai_ghost_after := nil
               ; ai_block := fns_block i |})
    (List.combine (List.seq 0 (length fn_instrs)) fn_instrs).

Lemma valid_fns : cfg_vc_loop (selfBlk fnsRec) fns_annot.
Proof. Time solve_mb_vc. Qed.
