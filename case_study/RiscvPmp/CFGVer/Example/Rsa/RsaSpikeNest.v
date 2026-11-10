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
(* inner block.                                                             *)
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
Definition t_addz {Σ} (a : Term Σ ty_xlenbits) (z : Z) : Term Σ ty_xlenbits :=
  term_binop bop.bvadd a (term_val ty_xlenbits (bv.of_Z z)).
(* x's value, as done and rest: rev xd ++ xr (MuladdParamLoopN's ln_mval) *)
Definition t_xval {Σ} (xd xr : Term Σ (clemv_ty 4)) : Term Σ (clemv_ty 4) :=
  term_binop bop.append (term_unop uop.rev xd) xr.

Definition cl (k : CLem) : Annot := AnnotCLemma k.

(* ------------------------------------------------------------------------ *)
(* 1. THE INNER LOOP                                                        *)
(* ------------------------------------------------------------------------ *)
(* q: its code base; d, f: d's start and end; n: the length; xu: the value  *)
(* t1 holds (secret, named, unchanged).  d as DONE ++ REST at the cursor r *)
(* (both tag "dv", RsaMemset's shape), k done, c to go, n = k + c.          *)
Definition inCtx : LCtx :=
  ["q"∷ty_xlenbits; "d"∷ty_xlenbits; "f"∷ty_xlenbits; "n"∷ty_xlenbits; "xu"∷ty_xlenbits].

Definition inner_state {Σ} (d f n xu k c r : Term Σ ty_xlenbits)
    (done rest : Term Σ (clemv_ty 4)) : Assertion Σ :=
  ( clem_arrv_angelic 4 4 "dv" d k r done ∗ clem_arrv_angelic 4 4 "dv" r c f rest
    ∗ A3 ↦ᵣ r ∗ A4 ↦ᵣ k ∗ A2 ↦ᵣ n ∗ T1 ↦ᵣ xu )%asn.

Definition inner_inv : Assertion (inCtx ▻ "a"∷ty_xlenbits) :=
  ( asn.exist "k" ty_xlenbits (asn.exist "c" ty_xlenbits (asn.exist "r" ty_xlenbits
    (asn.exist "done" (clemv_ty 4) (asn.exist "rest" (clemv_ty 4)
      ( inner_state (term_var "d") (term_var "f") (term_var "n") (term_var "xu")
          (term_var "k") (term_var "c") (term_var "r") (term_var "done") (term_var "rest")
        ∗ asn.formula (formula_propeq (term_var "n")
            (term_binop bop.bvadd (term_var "k") (term_var "c")))
        ∗ secLeakvar "k" ∗ secLeakvar "c" ∗ secLeakvar "r")))))
    ∗ secLeakvar "n"
    ∗ asn.exist "t" ty_xlenbits (A5 ↦ᵣ term_var "t") )%asn.

(* at the exit: all n done, nothing to go, t1 still xu *)
Definition inner_post : Assertion (inCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( asn.exist "r" ty_xlenbits (asn.exist "done" (clemv_ty 4) (asn.exist "rest" (clemv_ty 4)
      (inner_state (term_var "d") (term_var "f") (term_var "n") (term_var "xu")
         (term_var "n") (term_val ty_xlenbits bv.zero) (term_var "r")
         (term_var "done") (term_var "rest"))))
    ∗ asn.exist "t" ty_xlenbits (A5 ↦ᵣ term_var "t") )%asn.

Definition inRec : @CFGVerifierContract inCtx :=
  gen_seg_contract (term_var "q") (term_var "q") inner_instrs 28 12 [] inner_inv inner_post.
Definition inBlk : BlkAnnot := selfBlk (Σ := inCtx) (inRec).

(* the load takes d's next cell from REST, the store's cell goes to DONE *)
Definition in_annot_of (l : list AST) : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before := if Nat.eqb i 1 then [ cl (clem_arrv_take_first 4 4 "dv") ] else nil
               ; ai_instr := ins
               ; ai_ghost_after := if Nat.eqb i 3 then [ cl (clem_arrv_add_last 4 4 "dv") ] else nil
               ; ai_block := None |})
    (List.combine (List.seq 0 (length l)) l).
Definition in_annot : list AnnotInstr := in_annot_of inner_instrs.

Lemma valid_in_loop : cfg_vc_loop (selfBlk inRec) in_annot.
Proof. Time solve_mb_vc. Qed.

(* ------------------------------------------------------------------------ *)
(* 2. THE OUTER LOOP, the inner loop a BLOCK in its body                     *)
(* ------------------------------------------------------------------------ *)
(* q: its code base; d, f: d's start and end; g: x's end; xe: the end of    *)
(* x's DONE array (x - 4, it walks down); n: the length; xv: x's value,     *)
(* NAMED.  x as rest (p .. g, c to go) and done (p - 4 down to xe, u done, *)
(* most recent first), with xv = rev xd ++ xr as in MuladdParamLoopN; d     *)
(* whole, its values existential.                                          *)
Definition outCtx : LCtx :=
  ["q"∷ty_xlenbits; "d"∷ty_xlenbits; "f"∷ty_xlenbits; "g"∷ty_xlenbits;
   "xe"∷ty_xlenbits; "n"∷ty_xlenbits; "xv"∷clemv_ty 4].

Definition out_state {Σ} (d f g xe n u c p : Term Σ ty_xlenbits)
    (dvs xd xr : Term Σ (clemv_ty 4)) : Assertion Σ :=
  ( clem_arrv_angelic 4 4 "dv" d n f dvs
    ∗ clem_arrv_angelic 4 4 "xv" p c g xr
    ∗ clem_arrv_angelic 4 (-4) "xd" (t_addz p (-4)) u xe xd
    ∗ T0 ↦ᵣ u ∗ A1 ↦ᵣ p ∗ A0 ↦ᵣ d ∗ A2 ↦ᵣ n )%asn.

(* what the body overwrites: xu, the inner cursor and counter, the temporary *)
Definition out_scratch {Σ} : Assertion Σ :=
  ( asn.exist "w1" ty_xlenbits (T1 ↦ᵣ term_var "w1")
    ∗ asn.exist "w3" ty_xlenbits (A3 ↦ᵣ term_var "w3")
    ∗ asn.exist "w4" ty_xlenbits (A4 ↦ᵣ term_var "w4")
    ∗ asn.exist "w5" ty_xlenbits (A5 ↦ᵣ term_var "w5") )%asn.

Definition out_inv : Assertion (outCtx ▻ "a"∷ty_xlenbits) :=
  ( asn.exist "u" ty_xlenbits (asn.exist "c" ty_xlenbits (asn.exist "p" ty_xlenbits
    (asn.exist "dvs" (clemv_ty 4) (asn.exist "xd" (clemv_ty 4) (asn.exist "xr" (clemv_ty 4)
      ( out_state (term_var "d") (term_var "f") (term_var "g") (term_var "xe") (term_var "n")
          (term_var "u") (term_var "c") (term_var "p")
          (term_var "dvs") (term_var "xd") (term_var "xr")
        ∗ asn.formula (formula_propeq (term_var "n")
            (term_binop bop.bvadd (term_var "u") (term_var "c")))
        ∗ asn.formula (formula_propeq (term_var "xv") (t_xval (term_var "xd") (term_var "xr")))
        ∗ secLeakvar "u" ∗ secLeakvar "c" ∗ secLeakvar "p"))))))
    ∗ secLeakvar "n" ∗ secLeakvar "d"
    ∗ out_scratch )%asn.

(* at the exit: u = n, nothing of x to go, x's value still xv *)
Definition out_post : Assertion (outCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( asn.exist "p" ty_xlenbits
    (asn.exist "dvs" (clemv_ty 4) (asn.exist "xd" (clemv_ty 4) (asn.exist "xr" (clemv_ty 4)
      ( out_state (term_var "d") (term_var "f") (term_var "g") (term_var "xe") (term_var "n")
          (term_var "n") (term_val ty_xlenbits bv.zero) (term_var "p")
          (term_var "dvs") (term_var "xd") (term_var "xr")
        ∗ asn.formula (formula_propeq (term_var "xv") (t_xval (term_var "xd") (term_var "xr")))))))
    ∗ out_scratch )%asn.

Definition outRec : @CFGVerifierContract outCtx :=
  gen_seg_contract (term_var "q") (term_var "q") outer_instrs 56 20 [] out_inv out_post.
Definition outBlk : BlkAnnot := selfBlk (Σ := outCtx) (outRec).

(* 1 (lw t1): x's next cell from rest, then onto done (it is only read);
   3 (li a4, 0): the inner loop's empty DONE seed at d's start;
   4 (inner): the inner loop, a BLOCK -- the run resumes at its exit, 11;
   11 (idone): the inner loop's emptied rest goes, d is whole again *)
Definition out_annot_with (ib : option BlkAnnot) : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before :=
                   if Nat.eqb i 1 then [ cl (clem_arrv_take_first 4 4 "xv") ]
                   else if Nat.eqb i 11 then [ cl (clem_arrv_empty_elim 4 4 "dv") ]
                   else nil
               ; ai_instr := ins
               ; ai_ghost_after :=
                   if Nat.eqb i 1 then [ cl (clem_arrv_add_first 4 (-4) "xd") ]
                   else if Nat.eqb i 3 then [ cl (clem_arrv_empty_at 4 4 "dv" "dv") ]
                   else nil
               ; ai_block := if Nat.eqb i 4 then ib else None |})
    (List.combine (List.seq 0 (length outer_instrs)) outer_instrs).
Definition out_annot : list AnnotInstr := out_annot_with (Some inBlk).

Lemma valid_out_loop : cfg_vc_loop (selfBlk outRec) out_annot.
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

(* 0 (li t0, 0): seed x's DONE array (empty, address bound by the loop's
   angelic entry); 1 (outer): the outer loop, a BLOCK; 15 (ret): x's done
   array flipped forward (value rev xd) and joined with its emptied rest
   (value rev xd ++ xr = xv) -- RsaSpikeSub's hand-back *)
Definition fn_annot_with (ob : option BlkAnnot) : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before :=
                   if Nat.eqb i 15 then [ cl (clem_arrv_flip 4 (-4) "xd")
                                        ; cl (clem_arrv_join 4 4 "xd" "xv" "xv") ]
                   else nil
               ; ai_instr := ins
               ; ai_ghost_after := if Nat.eqb i 0 then [ cl (clem_arrv_empty 4 (-4) "xd") ] else nil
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

Goal cfg_vc_loop (selfBlk (gen_seg_contract (term_var "q") (term_var "q") inner_instrs_secbound 28 12 []
                    inner_inv inner_post)) (in_annot_of inner_instrs_secbound).
Proof. Fail solve_mb_vc. Abort.

(* (2) xu stored to a PUBLIC array: the inner loop with d public on entry
   and required public at every back edge and at the exit.  Rejected while
   xu is secret; the twin with xu public (xupub = true) is accepted, so the
   rejection is the store of xu, not the contract's shape. *)
Definition inner_inv_dpub (xupub : bool) : Assertion (inCtx ▻ "a"∷ty_xlenbits) :=
  ( asn.exist "k" ty_xlenbits (asn.exist "c" ty_xlenbits (asn.exist "r" ty_xlenbits
    (asn.exist "done" (clemv_ty 4) (asn.exist "rest" (clemv_ty 4)
      ( inner_state (term_var "d") (term_var "f") (term_var "n") (term_var "xu")
          (term_var "k") (term_var "c") (term_var "r") (term_var "done") (term_var "rest")
        ∗ asn.formula (formula_propeq (term_var "n")
            (term_binop bop.bvadd (term_var "k") (term_var "c")))
        ∗ secLeakvar "k" ∗ secLeakvar "c" ∗ secLeakvar "r"
        ∗ secLeakvar "done" ∗ secLeakvar "rest")))))
    ∗ secLeakvar "n"
    ∗ (if xupub then secLeakvar "xu" else asn.formula formula_true)
    ∗ asn.exist "t" ty_xlenbits (A5 ↦ᵣ term_var "t") )%asn.

Definition inner_post_dpub : Assertion (inCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( asn.exist "r" ty_xlenbits (asn.exist "done" (clemv_ty 4) (asn.exist "rest" (clemv_ty 4)
      (inner_state (term_var "d") (term_var "f") (term_var "n") (term_var "xu")
         (term_var "n") (term_val ty_xlenbits bv.zero) (term_var "r")
         (term_var "done") (term_var "rest")
       ∗ secLeakvar "done")))
    ∗ asn.exist "t" ty_xlenbits (A5 ↦ᵣ term_var "t") )%asn.

Goal cfg_vc_loop (selfBlk (gen_seg_contract (term_var "q") (term_var "q") inner_instrs 28 12 []
                    (inner_inv_dpub false) inner_post_dpub)) in_annot.
Proof. Fail solve_mb_vc. Abort.

Lemma valid_in_loop_xupub : cfg_vc_loop (selfBlk (gen_seg_contract (term_var "q") (term_var "q")
    inner_instrs 28 12 [] (inner_inv_dpub true) inner_post_dpub)) in_annot.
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
Goal cfg_vc_loop (selfBlk outRec) (out_annot_with None).
Proof. Fail solve_mb_vc. Abort.
