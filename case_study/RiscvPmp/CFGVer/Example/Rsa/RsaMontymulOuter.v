(* ========================================================================= *)
(* Example/Rsa/RsaMontymulOuter.v -- PLAN-rsa.md Phase 3c: br_i31_montymul's *)
(* OUTER loop (LIGHT: VCs only), with both inner loops of RsaMontymul.v as  *)
(* blocks.                                                                   *)
(*                                                                           *)
(* Source: tools/bearssl/listings/unmodified/i31_montmul.s, lines 59..224   *)
(* (.LBB0_2 .. `j .LBB0_2`) plus a trailing `.LBB0_11:` label so the        *)
(* latch's exit resolves to one past the end, translated with               *)
(*   asm_to_ast.py --tables-aliases --name mmo                               *)
(* Regenerate, do not edit.                                                  *)
(*                                                                           *)
(* The loop is ROTATED (D6): the prologue jumps into the body (.LBB0_3), the *)
(* latch (.LBB0_2) sits in front of it.  So:                                 *)
(*   mmbRec  the BODY, .LBB0_3 .. `j .LBB0_2`, a plain segment whose exit   *)
(*           is its own base - 20 (offset 2^32 - 20): the three branches to *)
(*           .LBB0_2 (after the 4-unrolled loop when no tail is left, the   *)
(*           never-taken `bgeu zero, s6`, and the closing `j`).             *)
(*   mmoRec  the LOOP, latch + body from .LBB0_2, the body a block at 5;    *)
(*           exit .LBB0_11 = one past the end (offset 616).                 *)
(*                                                                           *)
(* d is WHOLE at the body's entry (D7): the body splits it into the inner   *)
(* loops' start shape (done empty, window d[0], rest d[1..n]) and the latch *)
(* merges their end shape back (ZZMmD.v's two CLem sequences).              *)
(*                                                                           *)
(* Names: x, y, m, d the pointer arguments (x[0], y[0], m[0], d[0] are      *)
(* headers; limbs from +4), n = len (s6), L4 = len & -4 (a1), R = len - L4, *)
(* u the outer counter (a0: limbs of x done).  Ends: eX = x + 4n + 4 etc.  *)
(* ========================================================================= *)
From Katamaran Require Import RiscvPmp.CFGVer.Example.Prelude.
From Katamaran Require Import RiscvPmp.CFGVer.GenSegment.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamClose.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamLoopN.
From Katamaran Require Import RiscvPmp.CFGVer.Example.InvLint.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaMontymul.

Definition mmo_latch : list AST :=
  [ RTYPE S7 S10 S7 RISCV_ADD   (* add	s7, s10, s7 *)
  ; RTYPE A3 S7 T0 RISCV_AND   (* and	t0, s7, a3 *)
  ; STORE (bv.of_Z 0) T0 A4 WORD   (* sw	t0, 0(a4) *)
  ; SHIFTIOP (bv.of_Z 31) S7 S7 RISCV_SRLI   (* srli	s7, s7, 31 *)
  ; BTYPE (bv.of_Z 600) S6 A0 RISCV_BEQ   (* beq	a0, s6, .LBB0_11 *)
  ].

Definition mmb_instrs : list AST :=
  [ ITYPE (bv.of_Z 1) A0 A0 RISCV_ADDI   (* addi	a0, a0, 1 *)
  ; SHIFTIOP (bv.of_Z 2) A0 T3 RISCV_SLLI   (* slli	t3, a0, 2 *)
  ; RTYPE T3 S4 T3 RISCV_ADD   (* add	t3, s4, t3 *)
  ; LOAD (bv.of_Z 0) T3 T3 false WORD   (* lw	t3, 0(t3) *)
  ; LOAD (bv.of_Z 4) S3 T4 false WORD   (* lw	t4, 4(s3) *)
  ; LOAD (bv.of_Z 0) S5 T5 false WORD   (* lw	t5, 0(s5) *)
  ; MUL T4 T4 T3   (* mul	t4, t4, t3 *)
  ; RTYPE T5 T4 T4 RISCV_ADD   (* add	t4, t4, t5 *)
  ; MUL T4 T4 S2   (* mul	t4, t4, s2 *)
  ; RTYPE A3 T4 T4 RISCV_AND   (* and	t4, t4, a3 *)
  ; BTYPE (bv.of_Z 416) X0 A1 RISCV_BEQ   (* beqz	a1, .LBB0_7 *)
  ; ITYPE (bv.of_Z 0) X0 T5 RISCV_ADDI   (* li	t5, 0 *)
  ; ITYPE (bv.of_Z 0) X0 S10 RISCV_ADDI   (* li	s10, 0 *)
  ; ITYPE (bv.of_Z 0) A7 T6 RISCV_ADDI   (* mv	t6, a7 *)
  ; ITYPE (bv.of_Z 0) A6 S8 RISCV_ADDI   (* mv	s8, a6 *)
  ; ITYPE (bv.of_Z 0) A5 S9 RISCV_ADDI   (* mv	s9, a5 *)
  ; LOAD (bv.of_Z (-4)) S8 S11 false WORD   (* lw	s11, -4(s8) *)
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
  ; BTYPE (bv.of_Z (-468)) S6 T5 RISCV_BGEU   (* bgeu	t5, s6, .LBB0_2 *)
  ; RISCV_JAL (bv.of_Z 16) X0   (* j	.LBB0_8 *)
  ; ITYPE (bv.of_Z 0) X0 S10 RISCV_ADDI   (* li	s10, 0 *)
  ; ITYPE (bv.of_Z 0) X0 T5 RISCV_ADDI   (* li	t5, 0 *)
  ; BTYPE (bv.of_Z (-484)) S6 X0 RISCV_BGEU   (* bgeu	zero, s6, .LBB0_2 *)
  ; SHIFTIOP (bv.of_Z 2) T5 S8 RISCV_SLLI   (* slli	s8, t5, 2 *)
  ; RTYPE S8 S5 T5 RISCV_ADD   (* add	t5, s5, s8 *)
  ; LOAD (bv.of_Z 8) X2 T6 false WORD   (* lw	t6, 8(sp)                       # 4-byte Folded Reload *)
  ; RTYPE S8 T6 T6 RISCV_ADD   (* add	t6, t6, s8 *)
  ; RTYPE S8 T1 S8 RISCV_ADD   (* add	s8, t1, s8 *)
  ; LOAD (bv.of_Z 0) S8 T0 false WORD   (* lw	t0, 0(s8) *)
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
  ; RISCV_JAL (bv.of_Z (-612)) X0   (* j	.LBB0_2 *)
  ].

Definition mmo_instrs : list AST := mmo_latch ++ mmb_instrs.

(* ------------------------------------------------------------------------ *)
(* Terms                                                                     *)
(* ------------------------------------------------------------------------ *)
Definition tv {Σ} (z : Z) : Term Σ ty_xlenbits := term_val ty_xlenbits (bv.of_Z z).
(* p + 4c + off: the forward twin of ln_back *)
Definition t_off {Σ} (p c : Term Σ ty_xlenbits) (off : Z) : Term Σ ty_xlenbits :=
  term_binop bop.bvadd p
    (term_binop bop.bvadd (term_binop bop.bvmul (tv 4) c) (tv off)).
Definition t_add {Σ} (p : Term Σ ty_xlenbits) (off : Z) : Term Σ ty_xlenbits :=
  term_binop bop.bvadd p (tv off).
Definition lt30 {Σ} (t : Term Σ ty_xlenbits) : Assertion Σ :=
  asn.formula (formula_relop bop.bvult t (term_val ty_xlenbits (bv.of_N 0x40000000))).

Definition mmbCtx : LCtx :=
  ["q"∷ty_xlenbits; "x"∷ty_xlenbits; "y"∷ty_xlenbits; "m"∷ty_xlenbits; "d"∷ty_xlenbits;
   "n"∷ty_xlenbits; "L4"∷ty_xlenbits; "R"∷ty_xlenbits; "sp"∷ty_xlenbits; "m0i"∷ty_xlenbits;
   "VX"∷clemv_ty 4; "VY"∷clemv_ty 4; "VM"∷clemv_ty 4].

(* x: u limbs done (flipped, "xd", from x[u] down to x[1], end x), cx to go
   ("xv", x[u+1..n]); a0 = u *)
Definition x_state {Σ} (x n VX u cx xr xd : Term Σ _) : Assertion Σ :=
  ( clem_arrv_angelic 4 4 "xv" (t_off x u 4) cx (t_off x n 4) xr
    ∗ clem_arrv_angelic 4 (-4) "xd" (t_off x u 0) u x xd
    ∗ A0 ↦ᵣ u
    ∗ asn.formula (formula_propeq VX (t_val2 xd xr))
    (* the natural orientation.  On 2026-11-05 it had to be written
       `cx = n - u`: the solver then substituted the PARAMETER n := u + cx,
       after which a block's `T = L4 + R` read `cx + u = L4 + R'`, no side a
       variable, R' was never solved and the block post's facts did not
       frame.  S2 now isolates only a non-public variable (pick_pref,
       PLAN-bv-arith-solver O5), so the orientation should no longer matter;
       mm_param_lint below reports whether a parameter is eliminated *)
    ∗ asn.formula (formula_propeq n (term_binop bop.bvadd u cx)) )%asn.

(* the registers the body only reads (set by the prologue) *)
Definition mmb_regs {Σ} (x y m d n L4 sp m0i : Term Σ ty_xlenbits) : Assertion Σ :=
  ( A1 ↦ᵣ L4 ∗ A2 ↦ᵣ tv (-1) ∗ A3 ↦ᵣ mask31 ∗ A4 ↦ᵣ t_off d n 0
    ∗ A5 ↦ᵣ t_add m 8 ∗ A6 ↦ᵣ t_add y 8 ∗ A7 ↦ᵣ t_add d 8
    ∗ S2 ↦ᵣ m0i ∗ S3 ↦ᵣ y ∗ S4 ↦ᵣ x ∗ S5 ↦ᵣ t_add d 4 ∗ S6 ↦ᵣ n
    ∗ X2 ↦ᵣ sp ∗ T1 ↦ᵣ t_add y 4 ∗ T2 ↦ᵣ t_off d n 4
    ∗ t_add sp 8 ↦ₘ t_add m 4 ∗ asn_in_range_at (t_add sp 8) )%asn.

(* everything the body (or a block in it) overwrites; s7 (the high word dh)
   is the latch's *)
Definition mmb_scratch {Σ} : Assertion Σ :=
  ( asn.exist "w0" ty_xlenbits (T0 ↦ᵣ term_var "w0")
    ∗ asn.exist "w28" ty_xlenbits (T3 ↦ᵣ term_var "w28")
    ∗ asn.exist "w29" ty_xlenbits (T4 ↦ᵣ term_var "w29")
    ∗ asn.exist "w30" ty_xlenbits (T5 ↦ᵣ term_var "w30")
    ∗ asn.exist "w31" ty_xlenbits (T6 ↦ᵣ term_var "w31")
    ∗ asn.exist "w8" ty_xlenbits (S0 ↦ᵣ term_var "w8")
    ∗ asn.exist "w9" ty_xlenbits (S1 ↦ᵣ term_var "w9")
    ∗ asn.exist "w24" ty_xlenbits (S8 ↦ᵣ term_var "w24")
    ∗ asn.exist "w25" ty_xlenbits (S9 ↦ᵣ term_var "w25")
    ∗ asn.exist "w27" ty_xlenbits (S11 ↦ᵣ term_var "w27")
    ∗ asn.exist "w1" ty_xlenbits (X1 ↦ᵣ term_var "w1")
    ∗ asn.exist "cy" ty_xlenbits (S10 ↦ᵣ term_var "cy")
    ∗ asn.exist "dh" ty_xlenbits (S7 ↦ᵣ term_var "dh") )%asn.

(* facts about the context, needed by every entry *)
Definition mmb_facts : Assertion (mmbCtx ▻ "a"∷ty_xlenbits) :=
  ( asn.formula (formula_propeq (term_var "n")
        (term_binop bop.bvadd (term_var "L4") (term_var "R")))
    ∗ asn.formula (formula_relop bop.bvult (term_var "R") (term_val ty_xlenbits (bv.of_N 4)))
    ∗ unroll_cong 4 (term_var "n") (term_var "R")
    ∗ asn.formula (formula_relop bop.neq (term_var "n") (term_val ty_xlenbits bv.zero))
    ∗ lt30 (term_var "n") ∗ lt30 (term_var "L4")
    ∗ secLeakvar "x" ∗ secLeakvar "y" ∗ secLeakvar "m" ∗ secLeakvar "d"
    ∗ secLeakvar "n" ∗ secLeakvar "L4" ∗ secLeakvar "R" ∗ secLeakvar "sp" )%asn.

(* ------------------------------------------------------------------------ *)
(* 1. THE BODY (.LBB0_3): one limb x[u+1] of x; entered with u <u n.        *)
(*    y, m whole; d whole (len + 1 words, the header d[0] first).           *)
(* ------------------------------------------------------------------------ *)
Definition mmb_pre : Assertion (mmbCtx ▻ "a"∷ty_xlenbits) :=
  ( asn.exist "u" ty_xlenbits (asn.exist "cx" ty_xlenbits
    (asn.exist "xr" (clemv_ty 4) (asn.exist "xd" (clemv_ty 4)
      ( x_state (term_var "x") (term_var "n") (term_var "VX")
          (term_var "u") (term_var "cx") (term_var "xr") (term_var "xd")
        ∗ asn.formula (formula_relop bop.neq (term_var "cx") (term_val ty_xlenbits bv.zero))
        ∗ secLeakvar "u" ∗ secLeakvar "cx" ))))
    ∗ clem_arrv 4 4 "yv" (t_add (term_var "y") 4) (term_var "n")
        (t_off (term_var "y") (term_var "n") 4) (term_var "VY")
    ∗ clem_arrv 4 4 "mv" (t_add (term_var "m") 4) (term_var "n")
        (t_off (term_var "m") (term_var "n") 4) (term_var "VM")
    ∗ asn.exist "dv" (clemv_ty 4)
        (clem_arrv 4 4 "dd" (term_var "d") (t_add (term_var "n") 1)
           (t_off (term_var "d") (term_var "n") 4) (term_var "dv"))
    ∗ mmb_regs (term_var "x") (term_var "y") (term_var "m") (term_var "d")
        (term_var "n") (term_var "L4") (term_var "sp") (term_var "m0i")
    ∗ mmb_facts
    ∗ mmb_scratch )%asn.

(* the latch's entry: x one limb further, y, m, d in the inner loops' END
   shape (mm_arrays at c = 0, k = n; the ends of the flipped done arrays
   are y and m, d's start is d) *)
Definition mmb_post : Assertion (mmbCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( asn.exist "u" ty_xlenbits (asn.exist "cx" ty_xlenbits
    (asn.exist "xr" (clemv_ty 4) (asn.exist "xd" (clemv_ty 4)
      ( x_state (term_var "x") (term_var "n") (term_var "VX")
          (term_var "u") (term_var "cx") (term_var "xr") (term_var "xd")
        ∗ secLeakvar "u" ∗ secLeakvar "cx" ))))
    ∗ asn.exist "c" ty_xlenbits
      (asn.exist "yr" (clemv_ty 4) (asn.exist "yd" (clemv_ty 4)
      (asn.exist "mr" (clemv_ty 4) (asn.exist "md" (clemv_ty 4)
      (asn.exist "dd" (clemv_ty 4) (asn.exist "dw" (clemv_ty 4) (asn.exist "dr" (clemv_ty 4)
        ( mm_arrays (term_var "c") (term_var "n")
            (t_off (term_var "y") (term_var "n") 4) (t_off (term_var "m") (term_var "n") 4)
            (t_off (term_var "d") (term_var "n") 4)
            (term_var "y") (term_var "m") (term_var "d")
            (term_var "yr") (term_var "yd") (term_var "mr") (term_var "md")
            (term_var "dd") (term_var "dw") (term_var "dr")
          ∗ asn.formula (formula_propeq (term_var "VY") (t_val2 (term_var "yd") (term_var "yr")))
          ∗ asn.formula (formula_propeq (term_var "VM") (t_val2 (term_var "md") (term_var "mr")))
          ∗ asn.formula (formula_propeq (term_var "c") (term_val ty_xlenbits bv.zero)) ))))))))
    ∗ mmb_regs (term_var "x") (term_var "y") (term_var "m") (term_var "d")
        (term_var "n") (term_var "L4") (term_var "sp") (term_var "m0i")
    ∗ mmb_scratch )%asn.

Definition mmbRec : @CFGVerifierContract mmbCtx :=
  gen_seg_contract (term_var "q") (term_var "q") mmb_instrs 4294967276 40 [] mmb_pre mmb_post.

(* d's split (ZZMmD.v): d[0] off the front into the window, the rest
   retagged "dr", an empty done array at d *)
Definition d_split : list Annot :=
  [ cl (clem_arrv_take_first 4 4 "dd")
  ; cl (clem_arrv_empty_at 4 4 "dd" "dw")
  ; cl (clem_arrv_add_first 4 4 "dw")
  ; cl (clem_arrv_empty_at 4 4 "dd" "dr")
  ; cl (clem_arrv_join 4 4 "dr" "dd" "dr")
  ; cl (clem_arrv_empty_at 4 4 "dw" "dd") ].

(* 3 lw x[u+1]: from x's rest onto its flipped done array; 4 lw y[1], 5 lw
   d[1]: read in place (d split first); 9: the flipped done arrays of y and m
   seeded empty at y and m (an empty forward array at y[1], flipped); 16 the
   4-unrolled loop, 122 the tail loop: BLOCKS *)
Definition mmb_annot : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before :=
                   if Nat.eqb i 3 then [ cl (clem_arrv_take_first 4 4 "xv") ]
                   else if Nat.eqb i 4 then [ cl (clem_arrv_take_first 4 4 "yv") ]
                   else if Nat.eqb i 5 then List.app d_split [ cl (clem_arrv_take_first 4 4 "dr") ]
                   else nil
               ; ai_instr := ins
               ; ai_ghost_after :=
                   if Nat.eqb i 3 then [ cl (clem_arrv_add_first 4 (-4) "xd") ]
                   else if Nat.eqb i 4 then [ cl (clem_arrv_add_first 4 4 "yv") ]
                   else if Nat.eqb i 5 then [ cl (clem_arrv_add_first 4 4 "dr") ]
                   else if Nat.eqb i 9 then
                     [ cl (clem_arrv_empty_at 4 4 "yv" "yd"); cl (clem_arrv_flip 4 4 "yd")
                     ; cl (clem_arrv_empty_at 4 4 "mv" "md"); cl (clem_arrv_flip 4 4 "md") ]
                   else nil
               ; ai_block := if Nat.eqb i 16 then Some mmqBlk
                             else if Nat.eqb i 122 then Some mmtBlk else None |})
    (List.combine (List.seq 0 (length mmb_instrs)) mmb_instrs).

Example mmb_lint : (unbare_exists mmb_pre, unbare_exists mmb_post) = ([], []) := eq_refl.

(* ---- lint 2 (DRAFT, 2026-11-05; move to Example/InvLint.v at the next
   rebuild of its users): a BITVECTOR equation must not eliminate a
   parameter.  `n = u + cx` with n a context variable and u, cx existentials
   makes the solver substitute n := u + cx; every later equation over n then
   has a sum where a variable was, so a block context variable fixed by such
   an equation (mmq's R, by `T = L4 + R`) is never solved, and an
   existential's publicness reaches the caller only as `secLeak (u + cx)`,
   which the solver does not isolate.  Orient it with the existential bare:
   `cx = n - u`.  Flagged: a bare non-existential side whose other side is
   COMPOUND and mentions an existential (var = var is harmless either way).
   LIST equations are exempt: there substituting the parameter (`VY = rev yd
   ++ yr`) is what lets the value chain through blocks. *)
Fixpoint term_vars {Σ σ} (t : Term Σ σ) : list LVar :=
  match t with
  | term_var x => [x]
  | term_binop _ t1 t2 => term_vars t1 ++ term_vars t2
  | term_unop _ t1 => term_vars t1
  | _ => []
  end.

Definition elim_side {Σ σ} (ex : list LVar) (t1 t2 : Term Σ σ) : list LVar :=
  match t1, t2 with
  | term_var _, term_var _ => []
  | term_var x, _ =>
      if existsb (String.eqb x) ex then []
      else if existsb (fun y => existsb (String.eqb y) ex) (term_vars t2) then [x] else []
  | _, _ => []
  end.

Definition ty_is_bv (σ : Ty) : bool := match σ with ty.bvec _ => true | _ => false end.

Fixpoint asn_param_elim {Σ} (ex : list LVar) (a : Assertion Σ) : list LVar :=
  match a with
  | asn.formula (@formula_propeq _ σ t1 t2) =>
      if ty_is_bv σ then List.app (elim_side ex t1 t2) (elim_side ex t2 t1) else []
  | asn.sep a1 a2 | asn.or a1 a2 => List.app (asn_param_elim ex a1) (asn_param_elim ex a2)
  | asn.exist _ _ a' => asn_param_elim ex a'
  | _ => []
  end.

Definition param_eliminated {Σ} (a : Assertion Σ) : list LVar :=
  asn_param_elim (asn_exists a) a.

(* a DIAGNOSTIC, not a check (Emiel 2026-11-09): a syntactic `param = …`
   is harmless now that S2 picks the variable to eliminate (pick_pref), so
   the lint only reports which equations COULD eliminate a parameter *)
Compute
  ( param_eliminated mmq_inv, param_eliminated mmq_post
  , param_eliminated mmt_inv, param_eliminated mmt_post
  , param_eliminated mmb_pre, param_eliminated mmb_post ).

(* negative control: the pre-2026-11-05 orientations are flagged *)
Example mm_param_lint_neg :
  param_eliminated (Σ := ["n"∷ty_xlenbits])
    (asn.exist "u" ty_xlenbits (asn.exist "cx" ty_xlenbits
       (asn.formula (formula_propeq (term_var "n")
          (term_binop bop.bvadd (term_var "u") (term_var "cx")))))) = ["n"] := eq_refl.

(* STOPGAP closer (Emiel 2026-11-05; fold into MuladdParamClose.rv_leaf at
   the next rebuild of its users, then drop mb_search_ch): a leaf that holds
   by TRANSITIVITY over two value equations with compound sides.  y's take
   at 4 eliminates the parameter, VY := cons x r; the 4-unrolled block's
   post gives `cons x r = rev yd ++ yr`, the tail block's post
   `rev yd ++ yr = rev yd' ++ yr'`, and mmb_post wants
   `cons x r = rev yd' ++ yr'`.  rv_leaf splits RelVal equations into
   projections and closes leaves one equation at a time; this closer reduces
   the hypotheses and chains them at the RelVal level.  The root cause is
   the done/rest split of a READ-ONLY array; the cursor array of TODOS.txt
   "arrv ghost-lemma bloat" (B) keeps VY bare and removes the chain. *)
Ltac rv_chain := cbn -[Erasure.inst_symprop] in *; congruence.

(* MuladdParamClose.mb_search with rv_chain as a second leaf closer *)
Ltac mb_search_ch :=
  lazymatch goal with
  | |- exists _, _ =>
      (repeat eexists; repeat split;
       try (lazymatch goal with
            | |- Erasure.inst_eformula' _ _ => cbn -[Erasure.inst_symprop ty.SyncVal]
            | |- Erasure.inst_eq _ _ => cbn -[Erasure.inst_symprop ty.SyncVal] end);
       try mb_eq_evar); mb_search_ch
  | |- _ /\ _ => split; mb_search_ch
  | |- True => exact I
  | |- forall _, _ => intro; mb_search_ch
  | |- _ \/ _ => first [ left; mb_search_ch | right; mb_search_ch ]
  | |- _ => first [ solve [ rv_leaf ] | solve [ rv_chain ] ]
  end.

Lemma valid_mmb : cfg_vc_loop mmbRec mmb_annot.
Proof.
  Time (intros; vm_compute; solve_vc;
        try solve_symbase_fetch;
        cbn [Erasure.inst_symprop];
        cbn -[Erasure.inst_symprop] in * |- ;
        mb_search_ch).
Qed.
