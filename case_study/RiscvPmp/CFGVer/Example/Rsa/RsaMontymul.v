(* ========================================================================= *)
(* Example/Rsa/RsaMontymul.v -- PLAN-rsa.md Phase 3b: br_i31_montymul's two *)
(* inner loops as loop contracts (LIGHT: VCs only).                         *)
(*                                                                           *)
(* Source: tools/bearssl/listings/{hardened,unmodified}/i31_montmul.s        *)
(* (byte-identical).  The two loops are call-free, so each is translated     *)
(* from exactly its own lines of the .s with                                 *)
(*   asm_to_ast.py --tables-aliases --name mmq|mmt                           *)
(* (.LBB0_5 .. `bltu t5, a1, .LBB0_5`, and .LBB0_9 .. `bne t5, t2, .LBB0_9`).*)
(* Regenerate, do not edit.                                                  *)
(*                                                                           *)
(* What a step does (C: i31_montmul.c), v the limb index, xu = x[u+1] (t3), *)
(* f (t4) the Montgomery factor, carry r in s10:                            *)
(*   z = d[v+1] + xu*y[v+1] + f*m[v+1] + r;  r = z >> 31;                  *)
(*   d[v] = z & 0x7FFFFFFF                                                   *)
(* so d is SHIFTED DOWN one word in place (d[0], the header, is overwritten *)
(* and restored by the function after the loops; Phase 3c).                 *)
(*                                                                           *)
(* State (Emiel, 2026-11-04: memmove (b)'s pattern with a ONE-word window): *)
(*   d = DONE d[0..v-1] ("dd", values existential: overwritten)             *)
(*     ++ WINDOW d[v] ("dw", one cell, about to be overwritten)             *)
(*     ++ REST d[v+1..len] ("dr")                                            *)
(* each load of d[v+1]: take_first "dr", add_last "dw" (window 2 cells);    *)
(* each store to d[v]:  take_first "dw", add_last "dd" (window 1 cell).     *)
(* y[1..len] and m[1..len] are only READ: their values are NAMED (VY, VM)   *)
(* and kept as rev done ++ rest (MuladdParamLoopN), done arrays flipped.    *)
(* Every array is written backwards from its END with the count to go       *)
(* (ln_back e c 0 = e - 4c, MuladdParamLoopN), so the pointer test          *)
(* `bne t5, t2` is the count test.                                          *)
(* ========================================================================= *)
From Katamaran Require Import RiscvPmp.CFGVer.Example.Prelude.
From Katamaran Require Import RiscvPmp.CFGVer.GenSegment.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamClose.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamLoopN.
From Katamaran Require Import RiscvPmp.CFGVer.Example.InvLint.

(* the 4-unrolled loop .LBB0_5, 96 instructions, exit +384 *)
Definition mmq_instrs : list AST :=
  [ LOAD (bv.of_Z (-4)) S8 S11 false WORD   (* lw	s11, -4(s8) *)
  ; LOAD (bv.of_Z (-4)) S9 X1 false WORD   (* lw	ra, -4(s9) *)
  ; LOAD (bv.of_Z (-4)) T6 S0 false WORD   (* lw	s0, -4(t6) *)
  ; MULHU S1 S11 T3   (* mulhu	s1, s11, t3 *)
  ; MUL S11 S11 T3   (* mul	s11, s11, t3 *)
  ; MULHU T0 X1 T4   (* mulhu	t0, ra, t4 *)
  ; MUL X1 X1 T4   (* mul	ra, ra, t4 *)
  ; RTYPE S10 S0 S10 RISCV_ADD   (* add	s10, s0, s10 *)
  ; RTYPE S0 S10 S0 RISCV_SLTU   (* sltu	s0, s10, s0 *)
  ; RTYPE S11 S10 S11 RISCV_ADD   (* add	s11, s10, s11 *)
  ; RTYPE S10 S11 S10 RISCV_SLTU   (* sltu	s10, s11, s10 *)
  ; RTYPE S1 S0 S0 RISCV_ADD   (* add	s0, s0, s1 *)
  ; RTYPE S10 S0 S0 RISCV_ADD   (* add	s0, s0, s10 *)
  ; RTYPE X1 S11 X1 RISCV_ADD   (* add	ra, s11, ra *)
  ; RTYPE S11 X1 S1 RISCV_SLTU   (* sltu	s1, ra, s11 *)
  ; RTYPE T0 S0 T0 RISCV_ADD   (* add	t0, s0, t0 *)
  ; RTYPE S1 T0 T0 RISCV_ADD   (* add	t0, t0, s1 *)
  ; SHIFTIOP (bv.of_Z 1) T0 T0 RISCV_SLLI   (* slli	t0, t0, 1 *)
  ; RTYPE A3 X1 S0 RISCV_AND   (* and	s0, ra, a3 *)
  ; STORE (bv.of_Z (-8)) S0 T6 WORD   (* sw	s0, -8(t6) *)
  ; LOAD (bv.of_Z 0) S8 S0 false WORD   (* lw	s0, 0(s8) *)
  ; SHIFTIOP (bv.of_Z 31) X1 S1 RISCV_SRLI   (* srli	s1, ra, 31 *)
  ; RTYPE T0 S1 T0 RISCV_OR   (* or	t0, s1, t0 *)
  ; LOAD (bv.of_Z 0) T6 S1 false WORD   (* lw	s1, 0(t6) *)
  ; MULHU S10 S0 T3   (* mulhu	s10, s0, t3 *)
  ; LOAD (bv.of_Z 0) S9 S11 false WORD   (* lw	s11, 0(s9) *)
  ; MUL S0 S0 T3   (* mul	s0, s0, t3 *)
  ; RTYPE S1 S0 S1 RISCV_ADD   (* add	s1, s0, s1 *)
  ; RTYPE S0 S1 S0 RISCV_SLTU   (* sltu	s0, s1, s0 *)
  ; MULHU X1 S11 T4   (* mulhu	ra, s11, t4 *)
  ; MUL S11 S11 T4   (* mul	s11, s11, t4 *)
  ; RTYPE S11 S1 S11 RISCV_ADD   (* add	s11, s1, s11 *)
  ; RTYPE S1 S11 S1 RISCV_SLTU   (* sltu	s1, s11, s1 *)
  ; RTYPE X1 S10 S10 RISCV_ADD   (* add	s10, s10, ra *)
  ; RTYPE S0 S10 S0 RISCV_ADD   (* add	s0, s10, s0 *)
  ; RTYPE S1 S0 S0 RISCV_ADD   (* add	s0, s0, s1 *)
  ; RTYPE A2 T0 T0 RISCV_AND   (* and	t0, t0, a2 *)
  ; RTYPE T0 S11 T0 RISCV_ADD   (* add	t0, s11, t0 *)
  ; RTYPE S11 T0 S1 RISCV_SLTU   (* sltu	s1, t0, s11 *)
  ; RTYPE S1 S0 S0 RISCV_ADD   (* add	s0, s0, s1 *)
  ; SHIFTIOP (bv.of_Z 31) T0 S1 RISCV_SRLI   (* srli	s1, t0, 31 *)
  ; RTYPE A3 T0 T0 RISCV_AND   (* and	t0, t0, a3 *)
  ; STORE (bv.of_Z (-4)) T0 T6 WORD   (* sw	t0, -4(t6) *)
  ; LOAD (bv.of_Z 4) S8 T0 false WORD   (* lw	t0, 4(s8) *)
  ; SHIFTIOP (bv.of_Z 1) S0 S0 RISCV_SLLI   (* slli	s0, s0, 1 *)
  ; RTYPE S0 S1 S0 RISCV_OR   (* or	s0, s1, s0 *)
  ; LOAD (bv.of_Z 4) T6 S1 false WORD   (* lw	s1, 4(t6) *)
  ; MULHU S10 T0 T3   (* mulhu	s10, t0, t3 *)
  ; LOAD (bv.of_Z 4) S9 S11 false WORD   (* lw	s11, 4(s9) *)
  ; MUL T0 T0 T3   (* mul	t0, t0, t3 *)
  ; RTYPE S1 T0 S1 RISCV_ADD   (* add	s1, t0, s1 *)
  ; RTYPE T0 S1 T0 RISCV_SLTU   (* sltu	t0, s1, t0 *)
  ; MULHU X1 S11 T4   (* mulhu	ra, s11, t4 *)
  ; MUL S11 S11 T4   (* mul	s11, s11, t4 *)
  ; RTYPE S11 S1 S11 RISCV_ADD   (* add	s11, s1, s11 *)
  ; RTYPE S1 S11 S1 RISCV_SLTU   (* sltu	s1, s11, s1 *)
  ; RTYPE X1 S10 S10 RISCV_ADD   (* add	s10, s10, ra *)
  ; RTYPE T0 S10 T0 RISCV_ADD   (* add	t0, s10, t0 *)
  ; RTYPE S1 T0 T0 RISCV_ADD   (* add	t0, t0, s1 *)
  ; RTYPE A2 S0 S0 RISCV_AND   (* and	s0, s0, a2 *)
  ; RTYPE S0 S11 S0 RISCV_ADD   (* add	s0, s11, s0 *)
  ; RTYPE S11 S0 S1 RISCV_SLTU   (* sltu	s1, s0, s11 *)
  ; RTYPE S1 T0 T0 RISCV_ADD   (* add	t0, t0, s1 *)
  ; SHIFTIOP (bv.of_Z 31) S0 S1 RISCV_SRLI   (* srli	s1, s0, 31 *)
  ; SHIFTIOP (bv.of_Z 1) T0 T0 RISCV_SLLI   (* slli	t0, t0, 1 *)
  ; RTYPE A3 S0 S0 RISCV_AND   (* and	s0, s0, a3 *)
  ; STORE (bv.of_Z 0) S0 T6 WORD   (* sw	s0, 0(t6) *)
  ; LOAD (bv.of_Z 8) S8 S0 false WORD   (* lw	s0, 8(s8) *)
  ; RTYPE T0 S1 T0 RISCV_OR   (* or	t0, s1, t0 *)
  ; ITYPE (bv.of_Z 4) T5 T5 RISCV_ADDI   (* addi	t5, t5, 4 *)
  ; LOAD (bv.of_Z 8) T6 S1 false WORD   (* lw	s1, 8(t6) *)
  ; MULHU S10 S0 T3   (* mulhu	s10, s0, t3 *)
  ; LOAD (bv.of_Z 8) S9 S11 false WORD   (* lw	s11, 8(s9) *)
  ; MUL S0 S0 T3   (* mul	s0, s0, t3 *)
  ; RTYPE S1 S0 S1 RISCV_ADD   (* add	s1, s0, s1 *)
  ; RTYPE S0 S1 S0 RISCV_SLTU   (* sltu	s0, s1, s0 *)
  ; MULHU X1 S11 T4   (* mulhu	ra, s11, t4 *)
  ; MUL S11 S11 T4   (* mul	s11, s11, t4 *)
  ; RTYPE S11 S1 S11 RISCV_ADD   (* add	s11, s1, s11 *)
  ; RTYPE S1 S11 S1 RISCV_SLTU   (* sltu	s1, s11, s1 *)
  ; RTYPE X1 S10 S10 RISCV_ADD   (* add	s10, s10, ra *)
  ; RTYPE S0 S10 S0 RISCV_ADD   (* add	s0, s10, s0 *)
  ; RTYPE S1 S0 S0 RISCV_ADD   (* add	s0, s0, s1 *)
  ; RTYPE A2 T0 T0 RISCV_AND   (* and	t0, t0, a2 *)
  ; RTYPE T0 S11 T0 RISCV_ADD   (* add	t0, s11, t0 *)
  ; RTYPE S11 T0 S1 RISCV_SLTU   (* sltu	s1, t0, s11 *)
  ; RTYPE S1 S0 S0 RISCV_ADD   (* add	s0, s0, s1 *)
  ; SHIFTIOP (bv.of_Z 31) T0 S1 RISCV_SRLI   (* srli	s1, t0, 31 *)
  ; SHIFTIOP (bv.of_Z 1) S0 S0 RISCV_SLLI   (* slli	s0, s0, 1 *)
  ; RTYPE S0 S1 S10 RISCV_OR   (* or	s10, s1, s0 *)
  ; RTYPE A3 T0 T0 RISCV_AND   (* and	t0, t0, a3 *)
  ; STORE (bv.of_Z 4) T0 T6 WORD   (* sw	t0, 4(t6) *)
  ; ITYPE (bv.of_Z 16) S9 S9 RISCV_ADDI   (* addi	s9, s9, 16 *)
  ; ITYPE (bv.of_Z 16) S8 S8 RISCV_ADDI   (* addi	s8, s8, 16 *)
  ; ITYPE (bv.of_Z 16) T6 T6 RISCV_ADDI   (* addi	t6, t6, 16 *)
  ; BTYPE (bv.of_Z (-380)) A1 T5 RISCV_BLTU   (* bltu	t5, a1, .LBB0_5 *)
  ].

(* the tail loop .LBB0_9, 26 instructions, exit +104 *)
Definition mmt_instrs : list AST :=
  [ LOAD (bv.of_Z 0) S8 T0 false WORD   (* lw	t0, 0(s8) *)
  ; LOAD (bv.of_Z 0) T6 S0 false WORD   (* lw	s0, 0(t6) *)
  ; LOAD (bv.of_Z 0) T5 S1 false WORD   (* lw	s1, 0(t5) *)
  ; MULHU S9 T0 T3   (* mulhu	s9, t0, t3 *)
  ; MUL T0 T0 T3   (* mul	t0, t0, t3 *)
  ; MULHU S11 S0 T4   (* mulhu	s11, s0, t4 *)
  ; MUL S0 S0 T4   (* mul	s0, s0, t4 *)
  ; RTYPE S10 S1 S10 RISCV_ADD   (* add	s10, s1, s10 *)
  ; RTYPE S1 S10 S1 RISCV_SLTU   (* sltu	s1, s10, s1 *)
  ; RTYPE T0 S10 T0 RISCV_ADD   (* add	t0, s10, t0 *)
  ; RTYPE S10 T0 S10 RISCV_SLTU   (* sltu	s10, t0, s10 *)
  ; RTYPE S9 S1 S1 RISCV_ADD   (* add	s1, s1, s9 *)
  ; RTYPE S10 S1 S1 RISCV_ADD   (* add	s1, s1, s10 *)
  ; RTYPE S0 T0 S0 RISCV_ADD   (* add	s0, t0, s0 *)
  ; RTYPE T0 S0 T0 RISCV_SLTU   (* sltu	t0, s0, t0 *)
  ; RTYPE S11 S1 S1 RISCV_ADD   (* add	s1, s1, s11 *)
  ; RTYPE T0 S1 T0 RISCV_ADD   (* add	t0, s1, t0 *)
  ; SHIFTIOP (bv.of_Z 1) T0 T0 RISCV_SLLI   (* slli	t0, t0, 1 *)
  ; SHIFTIOP (bv.of_Z 31) S0 S1 RISCV_SRLI   (* srli	s1, s0, 31 *)
  ; RTYPE T0 S1 S10 RISCV_OR   (* or	s10, s1, t0 *)
  ; RTYPE A3 S0 S0 RISCV_AND   (* and	s0, s0, a3 *)
  ; STORE (bv.of_Z (-4)) S0 T5 WORD   (* sw	s0, -4(t5) *)
  ; ITYPE (bv.of_Z 4) T5 T5 RISCV_ADDI   (* addi	t5, t5, 4 *)
  ; ITYPE (bv.of_Z 4) T6 T6 RISCV_ADDI   (* addi	t6, t6, 4 *)
  ; ITYPE (bv.of_Z 4) S8 S8 RISCV_ADDI   (* addi	s8, s8, 4 *)
  ; BTYPE (bv.of_Z (-100)) T2 T5 RISCV_BNE   (* bne	t5, t2, .LBB0_9 *)
  ].

Definition cl (k : CLem) : Annot := AnnotCLemma k.

Definition mask31 {Σ} : Term Σ ty_xlenbits := term_val ty_xlenbits (bv.of_N 0x7fffffff).
Definition t_val2 {Σ} (d r : Term Σ (clemv_ty 4)) : Term Σ (clemv_ty 4) :=
  term_binop bop.append (term_unop uop.rev d) r.

(* ------------------------------------------------------------------------ *)
(* The shared state, `c` limbs still to go, `k` done.                       *)
(*   eY, eM, eD: the ends of y's, m's and d's rest (one past y[len], m[len], *)
(*               d[len]); yE, mE: the ends of the flipped done arrays;      *)
(*   dS: d's start (d[0]).                                                   *)
(* The cursor registers differ between the two loops: py, pm, pd hold the   *)
(* rest cursor plus an offset (8 in the unrolled loop, 0 in the tail).      *)
(* ------------------------------------------------------------------------ *)
Definition mm_arrays {Σ} (c k eY eM eD yE mE dS : Term Σ ty_xlenbits)
    (yr yd mr md dd dw dr : Term Σ (clemv_ty 4)) : Assertion Σ :=
  ( clem_arrv_angelic 4 4 "yv" (ln_back eY c 0) c eY yr
    ∗ clem_arrv_angelic 4 (-4) "yd" (ln_back eY c (-4)) k yE yd
    ∗ clem_arrv_angelic 4 4 "mv" (ln_back eM c 0) c eM mr
    ∗ clem_arrv_angelic 4 (-4) "md" (ln_back eM c (-4)) k mE md
    ∗ clem_arrv_angelic 4 4 "dr" (ln_back eD c 0) c eD dr
    ∗ clem_arrv_angelic 4 4 "dw" (ln_back eD c (-4)) (term_val ty_xlenbits (bv.of_N 1))
        (ln_back eD c 0) dw
    ∗ clem_arrv_angelic 4 4 "dd" dS k (ln_back eD c (-4)) dd )%asn.

Definition mmCtx : LCtx :=
  ["q"∷ty_xlenbits; "eY"∷ty_xlenbits; "eM"∷ty_xlenbits; "eD"∷ty_xlenbits;
   "yE"∷ty_xlenbits; "mE"∷ty_xlenbits; "dS"∷ty_xlenbits; "T"∷ty_xlenbits;
   "xu"∷ty_xlenbits; "fm"∷ty_xlenbits; "VY"∷clemv_ty 4; "VM"∷clemv_ty 4].

(* ------------------------------------------------------------------------ *)
(* 1. THE TAIL LOOP (.LBB0_9): one limb per trip; t5 = &d[v+1], t6 =        *)
(*    &m[v+1], s8 = &y[v+1], t2 = d's end; do-while, entered with c <> 0.   *)
(* ------------------------------------------------------------------------ *)
Definition mmt_scratch {Σ} : Assertion Σ :=
  ( asn.exist "w0" ty_xlenbits (T0 ↦ᵣ term_var "w0")
    ∗ asn.exist "w8" ty_xlenbits (S0 ↦ᵣ term_var "w8")
    ∗ asn.exist "w9" ty_xlenbits (S1 ↦ᵣ term_var "w9")
    ∗ asn.exist "w25" ty_xlenbits (S9 ↦ᵣ term_var "w25")
    ∗ asn.exist "w27" ty_xlenbits (S11 ↦ᵣ term_var "w27")
    ∗ asn.exist "cy" ty_xlenbits (S10 ↦ᵣ term_var "cy") )%asn.

Definition mmt_regs {Σ} (c eY eM eD xu fm : Term Σ ty_xlenbits) : Assertion Σ :=
  ( S8 ↦ᵣ ln_back eY c 0 ∗ T6 ↦ᵣ ln_back eM c 0 ∗ T5 ↦ᵣ ln_back eD c 0
    ∗ T2 ↦ᵣ eD ∗ T3 ↦ᵣ xu ∗ T4 ↦ᵣ fm ∗ A3 ↦ᵣ mask31 )%asn.

Definition mm_bounds {Σ} (c k T : Term Σ ty_xlenbits) : Assertion Σ :=
  ( asn.formula (formula_relop bop.bvult c (term_val ty_xlenbits (bv.of_N 0x40000000)))
    ∗ asn.formula (formula_relop bop.bvult k (term_val ty_xlenbits (bv.of_N 0x40000000)))
    ∗ asn.formula (formula_relop bop.bvult (term_binop bop.bvadd k c)
        (term_val ty_xlenbits (bv.of_N 0x40000000)))
    ∗ asn.formula (formula_propeq T (term_binop bop.bvadd k c)) )%asn.

Definition mmt_inv : Assertion (mmCtx ▻ "a"∷ty_xlenbits) :=
  ( asn.exist "c" ty_xlenbits (asn.exist "k" ty_xlenbits
    (asn.exist "yr" (clemv_ty 4) (asn.exist "yd" (clemv_ty 4)
    (asn.exist "mr" (clemv_ty 4) (asn.exist "md" (clemv_ty 4)
    (asn.exist "dd" (clemv_ty 4) (asn.exist "dw" (clemv_ty 4) (asn.exist "dr" (clemv_ty 4)
      ( mm_arrays (term_var "c") (term_var "k") (term_var "eY") (term_var "eM") (term_var "eD")
          (term_var "yE") (term_var "mE") (term_var "dS")
          (term_var "yr") (term_var "yd") (term_var "mr") (term_var "md")
          (term_var "dd") (term_var "dw") (term_var "dr")
        ∗ mmt_regs (term_var "c") (term_var "eY") (term_var "eM") (term_var "eD")
            (term_var "xu") (term_var "fm")
        ∗ asn.formula (formula_propeq (term_var "VY") (t_val2 (term_var "yd") (term_var "yr")))
        ∗ asn.formula (formula_propeq (term_var "VM") (t_val2 (term_var "md") (term_var "mr")))
        ∗ secLeakvar "c" ∗ secLeakvar "k"
        ∗ asn.formula (formula_relop bop.neq (term_var "c") (term_val ty_xlenbits bv.zero))
        ∗ mm_bounds (term_var "c") (term_var "k") (term_var "T") )))))))))
    ∗ secLeakvar "eY" ∗ secLeakvar "eM" ∗ secLeakvar "eD"
    ∗ mmt_scratch )%asn.

(* at the exit: nothing to go, all T done, y and m still their own values *)
Definition mmt_post : Assertion (mmCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( asn.exist "c" ty_xlenbits
    (asn.exist "yr" (clemv_ty 4) (asn.exist "yd" (clemv_ty 4)
    (asn.exist "mr" (clemv_ty 4) (asn.exist "md" (clemv_ty 4)
    (asn.exist "dd" (clemv_ty 4) (asn.exist "dw" (clemv_ty 4) (asn.exist "dr" (clemv_ty 4)
      ( mm_arrays (term_var "c") (term_var "T") (term_var "eY") (term_var "eM") (term_var "eD")
          (term_var "yE") (term_var "mE") (term_var "dS")
          (term_var "yr") (term_var "yd") (term_var "mr") (term_var "md")
          (term_var "dd") (term_var "dw") (term_var "dr")
        ∗ mmt_regs (term_var "c") (term_var "eY") (term_var "eM") (term_var "eD")
            (term_var "xu") (term_var "fm")
        ∗ asn.formula (formula_propeq (term_var "VY") (t_val2 (term_var "yd") (term_var "yr")))
        ∗ asn.formula (formula_propeq (term_var "VM") (t_val2 (term_var "md") (term_var "mr")))
        ∗ asn.formula (formula_propeq (term_var "c") (term_val ty_xlenbits bv.zero)) ))))))))
    ∗ mmt_scratch )%asn.

Definition mmtRec : @CFGVerifierContract mmCtx :=
  gen_seg_contract (term_var "q") (term_var "q") mmt_instrs 104 34 [] mmt_inv mmt_post.
Definition mmtBlk : BlkAnnot := {| blk_ctx := mmCtx ; blk_contract := mmtRec |}.

(* 0 lw y[v+1], 1 lw m[v+1]: from rest, onto the flipped done array;
   2 lw d[v+1]: from rest into the window; 21 sw d[v]: the window's first
   cell, then onto done *)
Definition mmt_annot : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before :=
                   if Nat.eqb i 0 then [ cl (clem_arrv_take_first 4 4 "yv") ]
                   else if Nat.eqb i 1 then [ cl (clem_arrv_take_first 4 4 "mv") ]
                   else if Nat.eqb i 2 then [ cl (clem_arrv_take_first 4 4 "dr") ]
                   else if Nat.eqb i 21 then [ cl (clem_arrv_take_first 4 4 "dw") ]
                   else nil
               ; ai_instr := ins
               ; ai_ghost_after :=
                   if Nat.eqb i 0 then [ cl (clem_arrv_add_first 4 (-4) "yd") ]
                   else if Nat.eqb i 1 then [ cl (clem_arrv_add_first 4 (-4) "md") ]
                   else if Nat.eqb i 2 then [ cl (clem_arrv_add_last 4 4 "dw") ]
                   else if Nat.eqb i 21 then [ cl (clem_arrv_add_last 4 4 "dd") ]
                   else nil
               ; ai_block := None |})
    (List.combine (List.seq 0 (length mmt_instrs)) mmt_instrs).

Lemma valid_mmt_loop : cfg_vc_loop mmtRec mmt_annot.
Proof. Time solve_mb_vc. Qed.

(* ------------------------------------------------------------------------ *)
(* 2. THE 4-UNROLLED LOOP (.LBB0_5): four limbs per trip, while v < len4.   *)
(*    t5 = v = k (limbs done; the counter), a1 = len4 = L4; s8, s9, t6 =    *)
(*    &y/&m/&d[v+1] + 4.  c limbs to go, R = len - len4 (public) the tail   *)
(*    loop's share: T = L4 + R.  Like the tail loop, the invariant's        *)
(*    unknowns are the BARE counts c (rest arrays) and k (done arrays,      *)
(*    t5), so the back edge's matching solves c' = c - 4, k' = k + 4; what  *)
(*    a trip count would have carried is stated directly: R <u c (a trip    *)
(*    is left) and unroll_cong 4 c R ((c - R) & 3 = 0), which together give *)
(*    the 4 reads room.  (A first version counted trips j with c = 4j + R:  *)
(*    j occurred only under *4, nothing instantiated the next j, and the VC *)
(*    failed -- killed at 11 GB, 2026-11-05; see Example/InvLint.v.)       *)
(*    Do-while, entered with R <u c.                                        *)
(* ------------------------------------------------------------------------ *)
Definition mmqCtx : LCtx := mmCtx ▻ "L4"∷ty_xlenbits ▻ "R"∷ty_xlenbits.

Definition mmq_scratch {Σ} : Assertion Σ :=
  ( asn.exist "w0" ty_xlenbits (T0 ↦ᵣ term_var "w0")
    ∗ asn.exist "w8" ty_xlenbits (S0 ↦ᵣ term_var "w8")
    ∗ asn.exist "w9" ty_xlenbits (S1 ↦ᵣ term_var "w9")
    ∗ asn.exist "w27" ty_xlenbits (S11 ↦ᵣ term_var "w27")
    ∗ asn.exist "w1" ty_xlenbits (X1 ↦ᵣ term_var "w1")
    ∗ asn.exist "cy" ty_xlenbits (S10 ↦ᵣ term_var "cy") )%asn.

Definition mmq_regs {Σ} (c k L4 eY eM eD xu fm : Term Σ ty_xlenbits) : Assertion Σ :=
  ( S8 ↦ᵣ ln_back eY c 4 ∗ S9 ↦ᵣ ln_back eM c 4
    ∗ T6 ↦ᵣ ln_back eD c 4 ∗ T5 ↦ᵣ k ∗ A1 ↦ᵣ L4
    ∗ T3 ↦ᵣ xu ∗ T4 ↦ᵣ fm ∗ A3 ↦ᵣ mask31
    ∗ A2 ↦ᵣ term_val ty_xlenbits (bv.of_Z (-1)) )%asn.

(* mm_bounds is NOT part of the state: mmq_inv states it after `secLeakvar c, k`,
   so its `T = k + c` is assumed with c, k already public and the solver's S2
   eliminates T, not k (PLAN-rsa O5; mmt_inv has the same order).  Likewise
   `secLeakvar "R"` comes AFTER `T = L4 + R`: R is then the one non-public
   candidate, so S2 eliminates R := k + c - L4 rather than (by the all-public
   fallback) k -- valid_mmq_loop 271 s with R public first and no fallback,
   359 s with the fallback eliminating k (PLAN-bv-arith-solver O6). *)
Definition mmq_state {Σ} (c k : Term Σ ty_xlenbits) (eY eM eD yE mE dS xu fm VY VM L4 : Term Σ _)
    (yr yd mr md dd dw dr : Term Σ (clemv_ty 4)) : Assertion Σ :=
  ( mm_arrays c k eY eM eD yE mE dS yr yd mr md dd dw dr
    ∗ mmq_regs c k L4 eY eM eD xu fm
    ∗ asn.formula (formula_propeq VY (t_val2 yd yr))
    ∗ asn.formula (formula_propeq VM (t_val2 md mr)) )%asn.

Definition mmq_inv : Assertion (mmqCtx ▻ "a"∷ty_xlenbits) :=
  ( asn.exist "c" ty_xlenbits (asn.exist "k" ty_xlenbits
    (asn.exist "yr" (clemv_ty 4) (asn.exist "yd" (clemv_ty 4)
    (asn.exist "mr" (clemv_ty 4) (asn.exist "md" (clemv_ty 4)
    (asn.exist "dd" (clemv_ty 4) (asn.exist "dw" (clemv_ty 4) (asn.exist "dr" (clemv_ty 4)
      ( mmq_state (term_var "c") (term_var "k") (term_var "eY") (term_var "eM") (term_var "eD")
          (term_var "yE") (term_var "mE") (term_var "dS")
          (term_var "xu") (term_var "fm") (term_var "VY") (term_var "VM")
          (term_var "L4")
          (term_var "yr") (term_var "yd") (term_var "mr") (term_var "md")
          (term_var "dd") (term_var "dw") (term_var "dr")
        ∗ secLeakvar "c" ∗ secLeakvar "k"
        ∗ mm_bounds (term_var "c") (term_var "k") (term_var "T")
        ∗ asn.formula (formula_relop bop.bvult (term_var "R") (term_var "c"))
        ∗ unroll_cong 4 (term_var "c") (term_var "R") )))))))))
    ∗ secLeakvar "eY" ∗ secLeakvar "eM" ∗ secLeakvar "eD"
    ∗ secLeakvar "L4"
    ∗ asn.formula (formula_relop bop.bvult (term_var "R") (term_val ty_xlenbits (bv.of_N 4)))
    ∗ asn.formula (formula_propeq (term_var "T")
        (term_binop bop.bvadd (term_var "L4") (term_var "R")))
    ∗ secLeakvar "R"
    ∗ mmq_scratch )%asn.

(* at the exit: the tail loop's share is left, c = R (so k = L4) *)
Definition mmq_post : Assertion (mmqCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( asn.exist "c" ty_xlenbits (asn.exist "k" ty_xlenbits
    (asn.exist "yr" (clemv_ty 4) (asn.exist "yd" (clemv_ty 4)
    (asn.exist "mr" (clemv_ty 4) (asn.exist "md" (clemv_ty 4)
    (asn.exist "dd" (clemv_ty 4) (asn.exist "dw" (clemv_ty 4) (asn.exist "dr" (clemv_ty 4)
      ( mmq_state (term_var "c") (term_var "k") (term_var "eY") (term_var "eM") (term_var "eD")
          (term_var "yE") (term_var "mE") (term_var "dS")
          (term_var "xu") (term_var "fm") (term_var "VY") (term_var "VM")
          (term_var "L4")
          (term_var "yr") (term_var "yd") (term_var "mr") (term_var "md")
          (term_var "dd") (term_var "dw") (term_var "dr")
        ∗ mm_bounds (term_var "c") (term_var "k") (term_var "T")
        ∗ asn.formula (formula_propeq (term_var "c") (term_var "R")) )))))))))
    ∗ mmq_scratch )%asn.

Definition mmqRec : @CFGVerifierContract mmqCtx :=
  gen_seg_contract (term_var "q") (term_var "q") mmq_instrs 384 104 [] mmq_inv mmq_post.
Definition mmqBlk : BlkAnnot := {| blk_ctx := mmqCtx ; blk_contract := mmqRec |}.

(* the four steps of a trip: y loads 0 20 43 67, m loads 1 25 48 72,
   d loads 2 23 46 70 (rest -> window), stores 19 42 66 91 (window -> done) *)
Definition mmq_annot : list AnnotInstr :=
  let isin i l := existsb (Nat.eqb i) l in
  List.map (fun '(i, ins) =>
              {| ai_ghost_before :=
                   if isin i [0;20;43;67] then [ cl (clem_arrv_take_first 4 4 "yv") ]
                   else if isin i [1;25;48;72] then [ cl (clem_arrv_take_first 4 4 "mv") ]
                   else if isin i [2;23;46;70] then [ cl (clem_arrv_take_first 4 4 "dr") ]
                   else if isin i [19;42;66;91] then [ cl (clem_arrv_take_first 4 4 "dw") ]
                   else nil
               ; ai_instr := ins
               ; ai_ghost_after :=
                   if isin i [0;20;43;67] then [ cl (clem_arrv_add_first 4 (-4) "yd") ]
                   else if isin i [1;25;48;72] then [ cl (clem_arrv_add_first 4 (-4) "md") ]
                   else if isin i [2;23;46;70] then [ cl (clem_arrv_add_last 4 4 "dw") ]
                   else if isin i [19;42;66;91] then [ cl (clem_arrv_add_last 4 4 "dd") ]
                   else nil
               ; ai_block := None |})
    (List.combine (List.seq 0 (length mmq_instrs)) mmq_instrs).

(* every unknown of both loops' invariants and posts can be found by matching *)
Example mm_lint :
  (unbare_exists mmt_inv, unbare_exists mmt_post,
   unbare_exists mmq_inv, unbare_exists mmq_post) = ([], [], [], []) := eq_refl.

Lemma valid_mmq_loop : cfg_vc_loop mmqRec mmq_annot.
Proof. Time solve_mb_vc. Qed.
