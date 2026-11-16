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
  ( clem_arrv 4 4 "yv" (ln_back eY c 0) c eY yr
    ∗ clem_arrv 4 (-4) "yd" (ln_back eY c (-4)) k yE yd
    ∗ clem_arrv 4 4 "mv" (ln_back eM c 0) c eM mr
    ∗ clem_arrv 4 (-4) "md" (ln_back eM c (-4)) k mE md
    ∗ clem_arrv 4 4 "dr" (ln_back eD c 0) c eD dr
    ∗ clem_arrv 4 4 "dw" (ln_back eD c (-4)) (term_val ty_xlenbits (bv.of_N 1))
        (ln_back eD c 0) dw
    ∗ clem_arrv 4 4 "dd" dS k (ln_back eD c (-4)) dd )%asn.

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

(* SUFFIX form (PLAN-arrv-auto P3, a non-tail self-call).  The tail loop
   owns the LAST c limbs of y and m (tags "yt", "mt": the caller split them
   off with clem_arrv_split) and of d's rest ("dt").  FIXED: the code base,
   the three ends, d's start, the total T and the two factors.  ENTRY: the
   count c still to go, the done count k, and the arrays' values.  y and m
   are read-only: auto-open takes the cell at each cursor, auto-close folds
   it back, and the suffix comes back with its own value.  d is shifted
   down in place, so it keeps its window ghosts: the done array dd (count
   k) and the one-cell window dw travel with the suffix.  Do-while: c <> 0
   in the pre. *)
Definition mmtF : LCtx :=
  ["q"∷ty_xlenbits; "eY"∷ty_xlenbits; "eM"∷ty_xlenbits; "eD"∷ty_xlenbits;
   "dS"∷ty_xlenbits; "T"∷ty_xlenbits; "xu"∷ty_xlenbits; "fm"∷ty_xlenbits].
Definition mmtE : LCtx :=
  ["c"∷ty_xlenbits; "k"∷ty_xlenbits; "yr"∷clemv_ty 4; "mr"∷clemv_ty 4;
   "dd"∷clemv_ty 4; "dw"∷clemv_ty 4; "dr"∷clemv_ty 4].
Definition mmtCtx : LCtx := mmtF ▻▻ mmtE.

(* d's three parts, c limbs to go: done d[0..v-1] at dS (count kd), the
   window d[v], the rest d[v+1..eD) (tag td: "dt" here, "dq" in the
   unrolled loop, whose eD is the end of its share) *)
Definition mm_d {Σ} (td : string) (c kd eD dS : Term Σ ty_xlenbits) (dd dw dr : Term Σ (clemv_ty 4))
    : Assertion Σ :=
  ( clem_arrv 4 4 td (ln_back eD c 0) c eD dr
    ∗ clem_arrv 4 4 "dw" (ln_back eD c (-4)) (term_val ty_xlenbits (bv.of_N 1))
        (ln_back eD c 0) dw
    ∗ clem_arrv 4 4 "dd" dS kd (ln_back eD c (-4)) dd )%asn.

Definition mm_ym {Σ} (ty tm : string) (c eY eM : Term Σ ty_xlenbits) (yr mr : Term Σ (clemv_ty 4))
    : Assertion Σ :=
  ( clem_arrv 4 4 ty (ln_back eY c 0) c eY yr
    ∗ clem_arrv 4 4 tm (ln_back eM c 0) c eM mr )%asn.

Definition mmt_pre : Assertion (mmtCtx ▻ "a"∷ty_xlenbits) :=
  ( mm_ym "yt" "mt" (term_var "c") (term_var "eY") (term_var "eM") (term_var "yr") (term_var "mr")
    ∗ mm_d "dt" (term_var "c") (term_var "k") (term_var "eD") (term_var "dS")
        (term_var "dd") (term_var "dw") (term_var "dr")
    ∗ mmt_regs (term_var "c") (term_var "eY") (term_var "eM") (term_var "eD")
        (term_var "xu") (term_var "fm")
    ∗ secLeakvar "c" ∗ secLeakvar "k"
    ∗ asn.formula (formula_relop bop.neq (term_var "c") (term_val ty_xlenbits bv.zero))
    ∗ mm_bounds (term_var "c") (term_var "k") (term_var "T")
    ∗ secLeakvar "eY" ∗ secLeakvar "eM" ∗ secLeakvar "eD"
    ∗ mmt_scratch )%asn.

(* at the exit: y and m's suffixes unchanged; d in its end shape (c0 = 0
   limbs to go, all T done, the window on d[len]); the cursors at the ends *)
Definition mmt_post : Assertion (mmtCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( mm_ym "yt" "mt" (term_var "c") (term_var "eY") (term_var "eM") (term_var "yr") (term_var "mr")
    ∗ asn.exist "c0" ty_xlenbits
      (asn.exist "dd0" (clemv_ty 4) (asn.exist "dw0" (clemv_ty 4) (asn.exist "dr0" (clemv_ty 4)
      ( mm_d "dt" (term_var "c0") (term_var "T") (term_var "eD") (term_var "dS")
          (term_var "dd0") (term_var "dw0") (term_var "dr0")
        ∗ mmt_regs (term_var "c0") (term_var "eY") (term_var "eM") (term_var "eD")
            (term_var "xu") (term_var "fm")
        ∗ asn.formula (formula_propeq (term_var "c0") (term_val ty_xlenbits bv.zero)) ))))
    ∗ mmt_scratch )%asn.

Definition mmtSpec : SegSpec mmtF mmtE :=
  MkSegSpec "q" (ExitOff 104) mmt_instrs 34 [] mmt_pre mmt_post.
Definition mmtRec : @CFGVerifierContract mmtCtx := ss_contract mmtSpec.
Definition mmtBlk : BlkAnnot := ss_blk mmtSpec.

(* y and m: no ghosts (auto-open/close).  2 lw d[v+1]: from the rest into
   the window; 21 sw d[v]: the window's first cell, then onto done *)
Definition mmt_annot : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before :=
                   if Nat.eqb i 2 then [ cl (clem_arrv_take_first 4 4 "dt") ]
                   else if Nat.eqb i 21 then [ cl (clem_arrv_take_first 4 4 "dw") ]
                   else nil
               ; ai_instr := ins
               ; ai_ghost_after :=
                   if Nat.eqb i 2 then [ cl (clem_arrv_add_last 4 4 "dw") ]
                   else if Nat.eqb i 21 then [ cl (clem_arrv_add_last 4 4 "dd") ]
                   else nil
               ; ai_block := None |})
    (List.combine (List.seq 0 (length mmt_instrs)) mmt_instrs).

Example mmt_lint : unbare_exists mmt_post = [] := eq_refl.

Lemma valid_mmt_loop : cfg_vc_loop mmtBlk mmt_annot.
Proof. Time solve_mb_vc. Qed.

(* NEGATIVE CONTROLS for the suffix-form tail loop (each must FAIL) *)
Definition mmt_blk_with (pre : Assertion (mmtCtx ▻ "a"∷ty_xlenbits))
    (post : Assertion (mmtCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits)) : BlkAnnot :=
  {| blk_fixed := mmtF; blk_entry := mmtE;
     blk_contract := gen_seg_contract (term_var "q") (term_var "q") mmt_instrs 104 34 [] pre post |}.
Definition mmtP : LCtx := mmtCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits.
Definition mmtQ : LCtx :=
  mmtP ▻ "c0"∷ty_xlenbits ▻ "dd0"∷clemv_ty 4 ▻ "dw0"∷clemv_ty 4 ▻ "dr0"∷clemv_ty 4.
Definition mmt_post_with (yv mv : Term mmtP (clemv_ty 4)) (kd : Term mmtQ ty_xlenbits)
    : Assertion mmtP :=
  ( mm_ym "yt" "mt" (term_var "c") (term_var "eY") (term_var "eM") yv mv
    ∗ asn.exist "c0" ty_xlenbits
      (asn.exist "dd0" (clemv_ty 4) (asn.exist "dw0" (clemv_ty 4) (asn.exist "dr0" (clemv_ty 4)
      ( mm_d "dt" (term_var "c0") kd (term_var "eD") (term_var "dS")
          (term_var "dd0") (term_var "dw0") (term_var "dr0")
        ∗ mmt_regs (term_var "c0") (term_var "eY") (term_var "eM") (term_var "eD")
            (term_var "xu") (term_var "fm")
        ∗ asn.formula (formula_propeq (term_var "c0") (term_val ty_xlenbits bv.zero)) ))))
    ∗ mmt_scratch )%asn.

(* (c1) y's suffix claimed to come back holding m's *)
Goal cfg_vc_loop (mmt_blk_with mmt_pre
  (mmt_post_with (term_var "mr") (term_var "mr") (term_var "T"))) mmt_annot.
Proof. Fail solve [solve_mb_vc]. Abort.
(* (c2) d's done count claimed to stay k (it must reach T = k + c) *)
Goal cfg_vc_loop (mmt_blk_with mmt_pre
  (mmt_post_with (term_var "yr") (term_var "mr") (term_var "k"))) mmt_annot.
Proof. Fail solve [solve_mb_vc]. Abort.
(* (c3) no `c <> 0`: auto-open's take_first on y cannot fire *)
Goal cfg_vc_loop (mmt_blk_with
  ( mm_ym "yt" "mt" (term_var "c") (term_var "eY") (term_var "eM") (term_var "yr") (term_var "mr")
    ∗ mm_d "dt" (term_var "c") (term_var "k") (term_var "eD") (term_var "dS")
        (term_var "dd") (term_var "dw") (term_var "dr")
    ∗ mmt_regs (term_var "c") (term_var "eY") (term_var "eM") (term_var "eD")
        (term_var "xu") (term_var "fm")
    ∗ secLeakvar "c" ∗ secLeakvar "k"
    ∗ mm_bounds (term_var "c") (term_var "k") (term_var "T")
    ∗ secLeakvar "eY" ∗ secLeakvar "eM" ∗ secLeakvar "eD"
    ∗ mmt_scratch )%asn mmt_post) mmt_annot.
Proof. Fail solve [solve_mb_vc]. Abort.

(* ------------------------------------------------------------------------ *)
(* 2. THE 4-UNROLLED LOOP (.LBB0_5): four limbs per trip, while v < len4.   *)
(*    t5 = v = k (limbs done; the counter), a1 = len4 = L4; s8, s9, t6 =    *)
(*    &y/&m/&d[v+1] + 4.                                                    *)
(* ------------------------------------------------------------------------ *)
(* SUFFIX form (PLAN-arrv-auto P3), the tail loop's twin.  The unrolled loop
   owns the FIRST L4 limbs of y, m and d's rest (tags "yq", "mq", "dq": the
   caller cut them off with clem_arrv_split at a1 = L4); eY, eM, eD are the
   ends of THAT share, and L4 is its total.  c limbs of the share to go, k
   done, L4 = k + c; what a trip count would have carried is unroll_cong 4 c
   0 (c is a multiple of 4), which with c <> 0 gives the 4 reads room.  (A
   first version counted trips j with c = 4j + R: j occurred only under *4,
   nothing instantiated the next j, and the VC failed -- killed at 11 GB,
   2026-11-05; see Example/InvLint.v.)  Do-while: c <> 0 in the pre.

   `secLeakvar c, k` run BEFORE mm_bounds (asn_canon puts every secLeak
   ahead of the equations, PLAN-order-free-consume T2; the written order no
   longer matters), so `L4 = k + c` is assumed with
   c, k already public and the solver's S2 eliminates L4, not k (PLAN-rsa O5,
   PLAN-bv-arith-solver O6); L4 is therefore not stated public (mmt's T
   likewise). *)
Definition mmqF : LCtx :=
  ["q"∷ty_xlenbits; "eY"∷ty_xlenbits; "eM"∷ty_xlenbits; "eD"∷ty_xlenbits;
   "dS"∷ty_xlenbits; "L4"∷ty_xlenbits; "xu"∷ty_xlenbits; "fm"∷ty_xlenbits].
Definition mmqE : LCtx := mmtE.
Definition mmqCtx : LCtx := mmqF ▻▻ mmqE.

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

Definition mmq_pre : Assertion (mmqCtx ▻ "a"∷ty_xlenbits) :=
  ( mm_ym "yq" "mq" (term_var "c") (term_var "eY") (term_var "eM") (term_var "yr") (term_var "mr")
    ∗ mm_d "dq" (term_var "c") (term_var "k") (term_var "eD") (term_var "dS")
        (term_var "dd") (term_var "dw") (term_var "dr")
    ∗ mmq_regs (term_var "c") (term_var "k") (term_var "L4") (term_var "eY") (term_var "eM")
        (term_var "eD") (term_var "xu") (term_var "fm")
    ∗ secLeakvar "c" ∗ secLeakvar "k"
    ∗ asn.formula (formula_relop bop.neq (term_var "c") (term_val ty_xlenbits bv.zero))
    ∗ mm_bounds (term_var "c") (term_var "k") (term_var "L4")
    ∗ unroll_cong 4 (term_var "c") (term_val ty_xlenbits bv.zero)
    ∗ secLeakvar "eY" ∗ secLeakvar "eM" ∗ secLeakvar "eD"
    ∗ mmq_scratch )%asn.

(* at the exit: y and m's shares unchanged; d's share done (c0 = 0, all L4
   done, the window on the share's end); t5 = L4 *)
Definition mmq_post : Assertion (mmqCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( mm_ym "yq" "mq" (term_var "c") (term_var "eY") (term_var "eM") (term_var "yr") (term_var "mr")
    ∗ asn.exist "c0" ty_xlenbits
      (asn.exist "dd0" (clemv_ty 4) (asn.exist "dw0" (clemv_ty 4) (asn.exist "dr0" (clemv_ty 4)
      ( mm_d "dq" (term_var "c0") (term_var "L4") (term_var "eD") (term_var "dS")
          (term_var "dd0") (term_var "dw0") (term_var "dr0")
        ∗ mmq_regs (term_var "c0") (term_var "L4") (term_var "L4") (term_var "eY")
            (term_var "eM") (term_var "eD") (term_var "xu") (term_var "fm")
        ∗ asn.formula (formula_propeq (term_var "c0") (term_val ty_xlenbits bv.zero)) ))))
    ∗ mmq_scratch )%asn.

Definition mmqSpec : SegSpec mmqF mmqE :=
  MkSegSpec "q" (ExitOff 384) mmq_instrs 104 [] mmq_pre mmq_post.
Definition mmqRec : @CFGVerifierContract mmqCtx := ss_contract mmqSpec.
Definition mmqBlk : BlkAnnot := ss_blk mmqSpec.

(* y and m: no ghosts (auto-open/close).  d's loads 2 23 46 70: from the
   share into the window; stores 19 42 66 91: the window's first cell, then
   onto done *)
Definition mmq_annot : list AnnotInstr :=
  let isin i l := existsb (Nat.eqb i) l in
  List.map (fun '(i, ins) =>
              {| ai_ghost_before :=
                   if isin i [2;23;46;70] then [ cl (clem_arrv_take_first 4 4 "dq") ]
                   else if isin i [19;42;66;91] then [ cl (clem_arrv_take_first 4 4 "dw") ]
                   else nil
               ; ai_instr := ins
               ; ai_ghost_after :=
                   if isin i [2;23;46;70] then [ cl (clem_arrv_add_last 4 4 "dw") ]
                   else if isin i [19;42;66;91] then [ cl (clem_arrv_add_last 4 4 "dd") ]
                   else nil
               ; ai_block := None |})
    (List.combine (List.seq 0 (length mmq_instrs)) mmq_instrs).

Example mmq_lint : unbare_exists mmq_post = [] := eq_refl.

Lemma valid_mmq_loop : cfg_vc_loop mmqBlk mmq_annot.
Proof. Time solve_mb_vc. Qed.
