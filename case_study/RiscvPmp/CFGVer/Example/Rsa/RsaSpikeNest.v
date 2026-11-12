(* ========================================================================= *)
(* Example/Rsa/RsaSpikeNest.v -- PLAN-rsa.md Phase 3a, spike S3: a LOOP      *)
(* BLOCK INSIDE A LOOP BODY.  LIGHT half (VCs only; the blocks' validity,   *)
(* which needs GenCompose, is in RsaSpikeNestValid.v).                      *)
(*                                                                           *)
(* A hand-authored toy with montymul's nesting (PLAN-rsa HANDOFF 3a): an     *)
(* inner loop over the whole of d, an outer cursor over x, and a secret     *)
(* value x[u] read in the outer body and used in the inner loop.            *)
(*                                                                           *)
(*   a0 = d (len words, secret), a1 = x (len words, secret), a2 = len        *)
(*   (public), ra = return address.  Register choice (free in the plan):     *)
(*   u = t0, xu = t1, inner cursor = a3, v = a4, temporary = a5.             *)
(*                                                                           *)
(*    0          li   t0, 0                                                  *)
(*    4  outer:  beq  t0, a2, done      OUTER loop head                      *)
(*    8          lw   t1, 0(a1)         xu = x[u]                            *)
(*   12          mv   a3, a0                                                 *)
(*   16          li   a4, 0                                                  *)
(*   20  inner:  beq  a4, a2, idone     INNER loop head                      *)
(*   24          lw   a5, 0(a3)                                              *)
(*   28          add  a5, a5, t1                                             *)
(*   32          sw   a5, 0(a3)                                              *)
(*   36          addi a3, a3, 4                                              *)
(*   40          addi a4, a4, 1                                              *)
(*   44          j    inner                                                  *)
(*   48  idone:  addi a1, a1, 4                                              *)
(*   52          addi t0, t0, 1                                              *)
(*   56          j    outer                                                  *)
(*   60  done:   ret                                                         *)
(*                                                                           *)
(* Three VCs, innermost first: the inner loop (a loop VC), the outer loop   *)
(* (a loop VC whose body carries the inner loop as a BLOCK at `inner`), the *)
(* function (entry -> the outer loop as a block -> ret, exit the return     *)
(* address).  Framing rule (PLAN-arrv D13): x is only read, so its value xv *)
(* is NAMED and comes back unchanged; d is overwritten with secret data, so *)
(* its new values are existential; t1 keeps its named value xu across the   *)
(* inner block.  Both loops are in the SUFFIX form (PLAN-arrv-auto P3,      *)
(* 2026-11-12): non-tail self-calls with no ghosts anywhere.  Was: done     *)
(* arrays, xv = rev xd ++ xr, and seeds / hand-backs around each block.     *)
(* ========================================================================= *)
From Katamaran Require Import RiscvPmp.CFGVer.Example.Prelude.
From Katamaran Require Import RiscvPmp.CFGVer.GenSegment.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamClose.

Definition nest_instrs : list AST :=
  [ ITYPE (bv.of_Z 0) X0 T0 RISCV_ADDI          (*  0: li   t0, 0 *)
  ; BTYPE (bv.of_Z 56) A2 T0 RISCV_BEQ          (*  4: beq  t0, a2, done (60) *)
  ; LOAD (bv.of_Z 0) A1 T1 false WORD           (*  8: lw   t1, 0(a1) *)
  ; ITYPE (bv.of_Z 0) A0 A3 RISCV_ADDI          (* 12: mv   a3, a0 *)
  ; ITYPE (bv.of_Z 0) X0 A4 RISCV_ADDI          (* 16: li   a4, 0 *)
  ; BTYPE (bv.of_Z 28) A2 A4 RISCV_BEQ          (* 20: beq  a4, a2, idone (48) *)
  ; LOAD (bv.of_Z 0) A3 A5 false WORD           (* 24: lw   a5, 0(a3) *)
  ; RTYPE T1 A5 A5 RISCV_ADD                    (* 28: add  a5, a5, t1 *)
  ; STORE (bv.of_Z 0) A5 A3 WORD                (* 32: sw   a5, 0(a3) *)
  ; ITYPE (bv.of_Z 4) A3 A3 RISCV_ADDI          (* 36: addi a3, a3, 4 *)
  ; ITYPE (bv.of_Z 1) A4 A4 RISCV_ADDI          (* 40: addi a4, a4, 1 *)
  ; RISCV_JAL (bv.of_Z (-24)) X0                (* 44: j    inner (20) *)
  ; ITYPE (bv.of_Z 4) A1 A1 RISCV_ADDI          (* 48: addi a1, a1, 4 *)
  ; ITYPE (bv.of_Z 1) T0 T0 RISCV_ADDI          (* 52: addi t0, t0, 1 *)
  ; RISCV_JAL (bv.of_Z (-52)) X0                (* 56: j    outer (4) *)
  ; RISCV_JALR (bv.of_Z 0) X1 X0                (* 60: ret *)
  ].

(* the outer loop: instructions 1..14 (+4..+56), exit +56 (done) *)
Definition outer_instrs : list AST := List.firstn 14 (List.skipn 1 nest_instrs).
(* the inner loop: instructions 5..11 (+20..+44), exit +28 (idone) *)
Definition inner_instrs : list AST := List.firstn 7 (List.skipn 5 nest_instrs).

(* a + 4 * n: one past the last word *)
Definition t_end4 {Σ} (a n : Term Σ ty_xlenbits) : Term Σ ty_xlenbits :=
  term_binop bop.bvadd a (term_binop bop.bvmul (term_val ty_xlenbits (bv.of_N 4)) n).

(* ------------------------------------------------------------------------ *)
(* 1. THE INNER LOOP (PLAN-arrv-auto P3: a non-tail self-call)               *)
(* ------------------------------------------------------------------------ *)
(* The contract states only d's unprocessed SUFFIX.  FIXED: the code base   *)
(* q, d's end f, the length n (A2) and xu, the value t1 holds (secret,      *)
(* named, unchanged).  ENTRY: the cursor r (A3), the count done k (A4), the *)
(* count to go c (n = k + c) and the suffix's value.  No ghosts: auto-open  *)
(* takes the cell at r, the back edge calls the loop on the rest, auto-     *)
(* close folds the stored cell onto the suffix the call returned.  While    *)
(* shape: the head tests k = n, so c may be 0.                              *)
Definition inF : LCtx :=
  ["q"∷ty_xlenbits; "f"∷ty_xlenbits; "n"∷ty_xlenbits; "xu"∷ty_xlenbits].
Definition inE : LCtx :=
  ["r"∷ty_xlenbits; "k"∷ty_xlenbits; "c"∷ty_xlenbits; "rest"∷clemv_ty 4].
Definition inCtx : LCtx := inF ▻▻ inE.

Definition in_pre : Assertion (inCtx ▻ "a"∷ty_xlenbits) :=
  ( clem_arrv_angelic 4 4 "dv" (term_var "r") (term_var "c") (term_var "f") (term_var "rest")
    ∗ A3 ↦ᵣ term_var "r" ∗ A4 ↦ᵣ term_var "k" ∗ A2 ↦ᵣ term_var "n" ∗ T1 ↦ᵣ term_var "xu"
    ∗ asn.formula (formula_propeq (term_var "n")
        (term_binop bop.bvadd (term_var "k") (term_var "c")))
    ∗ secLeakvar "r" ∗ secLeakvar "k" ∗ secLeakvar "c" ∗ secLeakvar "n"
    ∗ asn.exist "t" ty_xlenbits (A5 ↦ᵣ term_var "t") )%asn.

(* what the inner loop leaves with any value *)
Definition in_scratch {Σ} : Assertion Σ :=
  ( asn.exist "w3" ty_xlenbits (A3 ↦ᵣ term_var "w3")
    ∗ asn.exist "w4" ty_xlenbits (A4 ↦ᵣ term_var "w4")
    ∗ asn.exist "t" ty_xlenbits (A5 ↦ᵣ term_var "t") )%asn.

(* at the exit: the suffix with SOME values, A2 still n, t1 still xu *)
Definition in_post : Assertion (inCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( asn.exist "ds" (clemv_ty 4)
      (clem_arrv_angelic 4 4 "dv" (term_var "r") (term_var "c") (term_var "f") (term_var "ds"))
    ∗ A2 ↦ᵣ term_var "n" ∗ T1 ↦ᵣ term_var "xu"
    ∗ in_scratch )%asn.

Definition inRec : @CFGVerifierContract inCtx :=
  gen_seg_contract (term_var "q") (term_var "q") inner_instrs 28 12 [] in_pre in_post.
Definition inBlk : BlkAnnot :=
  {| blk_fixed := inF; blk_entry := inE; blk_contract := inRec |}.

(* for negative controls: the inner loop over other code / pre / post *)
Definition in_blk_with (l : list AST) (pre : Assertion (inCtx ▻ "a"∷ty_xlenbits))
    (post : Assertion (inCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits)) : BlkAnnot :=
  {| blk_fixed := inF; blk_entry := inE;
     blk_contract := gen_seg_contract (term_var "q") (term_var "q") l 28 12 [] pre post |}.

Definition in_annot : list AnnotInstr := List.map AST_AnnotInstr inner_instrs.

Lemma valid_in_loop : cfg_vc_loop inBlk in_annot.
Proof. Time solve_mb_vc. Qed.

(* ------------------------------------------------------------------------ *)
(* 2. THE OUTER LOOP, the inner loop a BLOCK in its body                     *)
(* ------------------------------------------------------------------------ *)
(* FIXED: the code base q, d's start and end d, f, x's end g, the length n. *)
(* ENTRY: u done (T0), c to go (n = u + c), the cursor p (A1), d's value    *)
(* (d is WHOLE every trip: the inner loop takes all of it) and x's suffix's *)
(* value.  x is only read, so its suffix comes back with its own value xr;  *)
(* d's values are new.  No ghosts: auto-open takes x's cell at p, the inner *)
(* block takes d as it is.                                                  *)
Definition outF : LCtx :=
  ["q"∷ty_xlenbits; "d"∷ty_xlenbits; "f"∷ty_xlenbits; "g"∷ty_xlenbits; "n"∷ty_xlenbits].
Definition outE : LCtx :=
  ["u"∷ty_xlenbits; "c"∷ty_xlenbits; "p"∷ty_xlenbits; "dvs"∷clemv_ty 4; "xr"∷clemv_ty 4].
Definition outCtx : LCtx := outF ▻▻ outE.

(* what the body overwrites: xu, the inner cursor and counter, the temporary *)
Definition out_scratch {Σ} : Assertion Σ :=
  ( asn.exist "w1" ty_xlenbits (T1 ↦ᵣ term_var "w1")
    ∗ asn.exist "w3" ty_xlenbits (A3 ↦ᵣ term_var "w3")
    ∗ asn.exist "w4" ty_xlenbits (A4 ↦ᵣ term_var "w4")
    ∗ asn.exist "w5" ty_xlenbits (A5 ↦ᵣ term_var "w5") )%asn.

Definition out_pre : Assertion (outCtx ▻ "a"∷ty_xlenbits) :=
  ( clem_arrv_angelic 4 4 "dv" (term_var "d") (term_var "n") (term_var "f") (term_var "dvs")
    ∗ clem_arrv_angelic 4 4 "xv" (term_var "p") (term_var "c") (term_var "g") (term_var "xr")
    ∗ T0 ↦ᵣ term_var "u" ∗ A1 ↦ᵣ term_var "p" ∗ A0 ↦ᵣ term_var "d" ∗ A2 ↦ᵣ term_var "n"
    ∗ asn.formula (formula_propeq (term_var "n")
        (term_binop bop.bvadd (term_var "u") (term_var "c")))
    ∗ secLeakvar "u" ∗ secLeakvar "c" ∗ secLeakvar "p" ∗ secLeakvar "n" ∗ secLeakvar "d"
    ∗ out_scratch )%asn.

(* at the exit: d with SOME values, x's suffix with its own value *)
Definition out_post : Assertion (outCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( asn.exist "ds" (clemv_ty 4)
      (clem_arrv_angelic 4 4 "dv" (term_var "d") (term_var "n") (term_var "f") (term_var "ds"))
    ∗ clem_arrv_angelic 4 4 "xv" (term_var "p") (term_var "c") (term_var "g") (term_var "xr")
    ∗ A0 ↦ᵣ term_var "d" ∗ A2 ↦ᵣ term_var "n"
    ∗ asn.exist "w0" ty_xlenbits (T0 ↦ᵣ term_var "w0")
    ∗ asn.exist "w8" ty_xlenbits (A1 ↦ᵣ term_var "w8")
    ∗ out_scratch )%asn.

Definition outRec : @CFGVerifierContract outCtx :=
  gen_seg_contract (term_var "q") (term_var "q") outer_instrs 56 20 [] out_pre out_post.
Definition outBlk : BlkAnnot :=
  {| blk_fixed := outF; blk_entry := outE; blk_contract := outRec |}.

(* 4 (inner): the inner loop, a BLOCK -- the run resumes at its exit, 11 *)
Definition out_annot_with (ib : option BlkAnnot) : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before := nil
               ; ai_instr := ins
               ; ai_ghost_after := nil
               ; ai_block := if Nat.eqb i 4 then ib else None |})
    (List.combine (List.seq 0 (length outer_instrs)) outer_instrs).
Definition out_annot : list AnnotInstr := out_annot_with (Some inBlk).

Lemma valid_out_loop : cfg_vc_loop outBlk out_annot.
Proof. Time solve_mb_vc. Qed.

(* ------------------------------------------------------------------------ *)
(* 3. THE FUNCTION, ITS EXIT THE RETURN ADDRESS                             *)
(* ------------------------------------------------------------------------ *)
(* q: the code base; r: the return address (X1); d, x: the two arrays (A0,  *)
(* A1); n: the length (A2); dv, xv: their values.                           *)
Definition fnCtx : LCtx :=
  ["q"∷ty_xlenbits; "r"∷ty_xlenbits; "d"∷ty_xlenbits; "x"∷ty_xlenbits;
   "n"∷ty_xlenbits; "dv"∷clemv_ty 4; "xv"∷clemv_ty 4].

Definition fn_pre : Assertion (fnCtx ▻ "a"∷ty_xlenbits) :=
  ( X1 ↦ᵣ term_var "r"
    ∗ A0 ↦ᵣ term_var "d" ∗ secLeakvar "d"
    ∗ A1 ↦ᵣ term_var "x" ∗ secLeakvar "x"
    ∗ A2 ↦ᵣ term_var "n" ∗ secLeakvar "n"
    ∗ clem_arrv 4 4 "dv" (term_var "d") (term_var "n") (t_end4 (term_var "d") (term_var "n")) (term_var "dv")
    ∗ clem_arrv 4 4 "xv" (term_var "x") (term_var "n") (t_end4 (term_var "x") (term_var "n")) (term_var "xv") )%asn.

(* x back with its OWN value xv (it is only read), d with SOME value, X1,
   A0, A2 unchanged; A1 and the scratch with any value *)
Definition fn_post : Assertion (fnCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( X1 ↦ᵣ term_var "r" ∗ A0 ↦ᵣ term_var "d" ∗ A2 ↦ᵣ term_var "n"
    ∗ asn.exist "vs" (clemv_ty 4)
        (clem_arrv 4 4 "dv" (term_var "d") (term_var "n") (t_end4 (term_var "d") (term_var "n"))
           (term_var "vs"))
    ∗ clem_arrv 4 4 "xv" (term_var "x") (term_var "n") (t_end4 (term_var "x") (term_var "n")) (term_var "xv")
    ∗ asn.exist "w8" ty_xlenbits (A1 ↦ᵣ term_var "w8")
    ∗ asn.exist "w0" ty_xlenbits (T0 ↦ᵣ term_var "w0")
    ∗ out_scratch )%asn.

Definition fn_regs : list reg_spec_rel :=
  [ (T0, Secret); (T1, Secret); (A3, Secret); (A4, Secret); (A5, Secret) ].

Definition fnRec : @CFGVerifierContract fnCtx :=
  gen_seg_contract_at (term_var "q") (term_var "q") (term_var "r")
    nest_instrs 10 fn_regs (secLeakvar "r" ∗ fn_pre)%asn fn_post.
Definition fnBlk : BlkAnnot := selfBlk (Σ := fnCtx) (fnRec).

(* 1 (outer): the outer loop, a BLOCK; no ghosts -- it takes both arrays
   whole and hands x back with its own value *)
Definition fn_annot_with (ob : option BlkAnnot) : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before := nil
               ; ai_instr := ins
               ; ai_ghost_after := nil
               ; ai_block := if Nat.eqb i 1 then ob else None |})
    (List.combine (List.seq 0 (length nest_instrs)) nest_instrs).
Definition fn_annot : list AnnotInstr := fn_annot_with (Some outBlk).

Lemma valid_fn : cfg_vc_loop (selfBlk fnRec) fn_annot.
Proof. Time solve_mb_vc. Qed.

(* ------------------------------------------------------------------------ *)
(* NEGATIVE CONTROLS                                                        *)
(* ------------------------------------------------------------------------ *)

(* (1) The inner loop's bound taken from a SECRET register: `beq a4, t1`
   (xu) instead of `beq a4, a2` -- a branch on secret data. *)
Definition inner_instrs_secbound : list AST :=
  BTYPE (bv.of_Z 28) T1 A4 RISCV_BEQ :: List.tl inner_instrs.

Goal cfg_vc_loop (in_blk_with inner_instrs_secbound in_pre in_post)
       (List.map AST_AnnotInstr inner_instrs_secbound).
Proof. Fail solve_mb_vc. Abort.

(* (2) xu stored to a PUBLIC array: the inner loop with d's suffix public on
   entry and required public at the exit (so at every back edge's return
   too).  Rejected while xu is secret; the twin with xu public (xupub =
   true) is accepted, so the rejection is the store of xu, not the
   contract's shape. *)
Definition in_pre_dpub (xupub : bool) : Assertion (inCtx ▻ "a"∷ty_xlenbits) :=
  ( clem_arrv_angelic 4 4 "dv" (term_var "r") (term_var "c") (term_var "f") (term_var "rest")
    ∗ A3 ↦ᵣ term_var "r" ∗ A4 ↦ᵣ term_var "k" ∗ A2 ↦ᵣ term_var "n" ∗ T1 ↦ᵣ term_var "xu"
    ∗ asn.formula (formula_propeq (term_var "n")
        (term_binop bop.bvadd (term_var "k") (term_var "c")))
    ∗ secLeakvar "r" ∗ secLeakvar "k" ∗ secLeakvar "c" ∗ secLeakvar "n"
    ∗ secLeakvar "rest"
    ∗ (if xupub then secLeakvar "xu" else asn.formula formula_true)
    ∗ asn.exist "t" ty_xlenbits (A5 ↦ᵣ term_var "t") )%asn.

Definition in_post_dpub : Assertion (inCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( asn.exist "ds" (clemv_ty 4)
      (clem_arrv_angelic 4 4 "dv" (term_var "r") (term_var "c") (term_var "f") (term_var "ds")
       ∗ secLeakvar "ds")
    ∗ A2 ↦ᵣ term_var "n" ∗ T1 ↦ᵣ term_var "xu"
    ∗ in_scratch )%asn.

Goal cfg_vc_loop (in_blk_with inner_instrs (in_pre_dpub false) in_post_dpub) in_annot.
Proof. Fail solve_mb_vc. Abort.

Lemma valid_in_loop_xupub :
  cfg_vc_loop (in_blk_with inner_instrs (in_pre_dpub true) in_post_dpub) in_annot.
Proof. Time solve_mb_vc. Qed.

(* (3) The function's post claiming d UNCHANGED (its pre value dv): the
   value tracking is not vacuous -- only x, which is only read, comes back
   with its own value. *)
Goal cfg_vc_loop (selfBlk (gen_seg_contract_at (term_var "q") (term_var "q") (term_var "r")
    nest_instrs 10 fn_regs (secLeakvar "r" ∗ fn_pre)%asn
    ( X1 ↦ᵣ term_var "r" ∗ A0 ↦ᵣ term_var "d" ∗ A2 ↦ᵣ term_var "n"
      ∗ clem_arrv 4 4 "dv" (term_var "d") (term_var "n") (t_end4 (term_var "d") (term_var "n"))
          (term_var "dv")
      ∗ clem_arrv 4 4 "xv" (term_var "x") (term_var "n") (t_end4 (term_var "x") (term_var "n")) (term_var "xv")
      ∗ asn.exist "w8" ty_xlenbits (A1 ↦ᵣ term_var "w8")
      ∗ asn.exist "w0" ty_xlenbits (T0 ↦ᵣ term_var "w0")
      ∗ out_scratch )%asn)) fn_annot.
Proof. Fail solve_mb_vc. Abort.

(* (4) The outer loop WITHOUT the inner block: the inner loop runs inline,
   with a symbolic trip count the executor cannot unroll. *)
Goal cfg_vc_loop outBlk (out_annot_with None).
Proof. Fail solve_mb_vc. Abort.
