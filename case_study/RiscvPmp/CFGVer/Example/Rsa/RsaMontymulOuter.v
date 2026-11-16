(* ========================================================================= *)
(* Example/Rsa/RsaMontymulOuter.v -- PLAN-rsa.md Phase 3c: br_i31_montymul's *)
(* OUTER loop (LIGHT: VCs only), with both inner loops of RsaMontymul.v as  *)
(* blocks.                                                                   *)
(*                                                                           *)
(* Source: tools/bearssl/listings/unmodified/i31_montmul.s, lines 59..224   *)
(* (.LBB0_2 .. `j .LBB0_2`), translated with                               *)
(*   asm_to_ast.py --tables-aliases --name mmo                               *)
(* Regenerate, do not edit -- except the latch's `beq`: its target .LBB0_11 *)
(* lies one instruction PAST the end, behind `.LBB0_10: li s7, 0` (the      *)
(* n = 0 path), so imm 604 / exit offset 620 (checked against the linked    *)
(* function, RsaMontymulFn.v; 600/616 before 2026-11-16 was wrong).         *)
(*                                                                           *)
(* The loop is ROTATED (D6): the prologue jumps into the body (.LBB0_3), the *)
(* latch (.LBB0_2) sits in front of it.  So:                                 *)
(*   mmbRec  the BODY, .LBB0_3 .. `j .LBB0_2`, a plain segment whose exit   *)
(*           is its own base - 20 (offset 2^32 - 20): the three branches to *)
(*           .LBB0_2 (after the 4-unrolled loop when no tail is left, the   *)
(*           never-taken `bgeu zero, s6`, and the closing `j`).             *)
(*   mmoRec  the LOOP, latch + body from .LBB0_2, the body a block at 5;    *)
(*           exit .LBB0_11 = end + 4 (offset 620), past `.LBB0_10`.         *)
(*                                                                           *)
(* d is WHOLE at the body's entry (D7): the body splits it into the inner   *)
(* loops' start shape (done empty, window d[0], rest d[1..n], the rest cut  *)
(* at L4 into "dq"/"dt") and the latch merges their end shape back.  y and  *)
(* m are cut at L4 the same way ("yq"/"yt", "mq"/"mt"); the latch joins.    *)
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
  ; BTYPE (bv.of_Z 604) S6 A0 RISCV_BEQ   (* beq	a0, s6, .LBB0_11 *)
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
  ( clem_arrv 4 4 "xv" (t_off x u 4) cx (t_off x n 4) xr
    ∗ clem_arrv 4 (-4) "xd" (t_off x u 0) u x xd
    ∗ A0 ↦ᵣ u
    ∗ asn.formula (formula_propeq VX (t_val2 xd xr))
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

(* the latch's entry: x one limb further; y and m in the two pieces the
   split at 9 made ("yq" the first L4 limbs, "yt" the last R; Emiel 2026-11-13
   "Latch joins": the latch joins them back, together with d's merge, so no
   path inside the body rejoins and re-splits); d in the inner loops' END
   shape: done d[0..n-1] at d ("dd"), the window d[n] ("dw"), and the two
   emptied rest pieces "dq" (at d[L4+1]) and "dt" (at the end) *)
Definition mmb_post : Assertion (mmbCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( asn.exist "u" ty_xlenbits (asn.exist "cx" ty_xlenbits
    (asn.exist "xr" (clemv_ty 4) (asn.exist "xd" (clemv_ty 4)
      ( x_state (term_var "x") (term_var "n") (term_var "VX")
          (term_var "u") (term_var "cx") (term_var "xr") (term_var "xd")
        ∗ secLeakvar "u" ∗ secLeakvar "cx" ))))
    ∗ asn.exist "y1" (clemv_ty 4) (asn.exist "y2" (clemv_ty 4)
      ( clem_arrv 4 4 "yq" (t_add (term_var "y") 4) (term_var "L4")
          (t_off (term_var "y") (term_var "L4") 4) (term_var "y1")
        ∗ clem_arrv 4 4 "yt" (t_off (term_var "y") (term_var "L4") 4) (term_var "R")
          (t_off (term_var "y") (term_var "n") 4) (term_var "y2")
        ∗ asn.formula (formula_propeq (term_var "VY")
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
    ∗ mmb_regs (term_var "x") (term_var "y") (term_var "m") (term_var "d")
        (term_var "n") (term_var "L4") (term_var "sp") (term_var "m0i")
    ∗ mmb_scratch )%asn.

Definition mmbSpec : SegSpec mmbCtx [ctx] :=
  MkSegSpec "q" (ExitOff 4294967276) mmb_instrs 40 [] mmb_pre mmb_post.
Definition mmbRec : @CFGVerifierContract mmbCtx := ss_contract mmbSpec.
Definition mmbBlk : BlkAnnot := ss_blk mmbSpec.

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
   d[1]: read in place (d split first; written takes, so auto-open leaves
   them alone); 9, before the beqz on L4 that every path passes: y, m and
   d's rest cut at a1 = L4 into the 4-unrolled loop's share ("yq", "mq",
   "dq") and the tail loop's ("yt", "mt", "dt"); 16 the 4-unrolled loop, 122
   the tail loop: BLOCKS *)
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
                     [ cl (clem_arrv_split 4 4 "yv" "yq" "yt" A1)
                     ; cl (clem_arrv_split 4 4 "mv" "mq" "mt" A1)
                     ; cl (clem_arrv_split 4 4 "dr" "dq" "dt" A1) ]
                   else nil
               ; ai_block := if Nat.eqb i 16 then Some mmqBlk
                             else if Nat.eqb i 122 then Some mmtBlk else None |})
    (List.combine (List.seq 0 (length mmb_instrs)) mmb_instrs).

Example mmb_lint : (unbare_exists mmb_pre, unbare_exists mmb_post) = ([], []) := eq_refl.

Lemma valid_mmb : cfg_vc_loop mmbBlk mmb_annot.
Proof. Time solve_mb_vc. Qed.

(* ------------------------------------------------------------------------ *)
(* mmoRec: the rotated outer LOOP (latch .LBB0_2 + the body as a block at 5) *)
(* ------------------------------------------------------------------------ *)

(* the latch's entry is the body's exit state: mmb_post with "an" read as
   "a", plus the context facts the next body entry consumes again *)
#[local] Existing Instance asn.sub_assertion.
Definition mmo_pre: Assertion (mmbCtx ▻ "a"∷ty_xlenbits) :=
  asn.sep
    (subst mmb_post (sub_snoc (sub_id _) ("an"∷ty_xlenbits) (term_var "a")))
    mmb_facts.

(* at the exit (.LBB0_11, a0 = n): x fully consumed, y, m and d whole.
   `_g`: y's and m's values as parameters (negative control (c1)) *)
Definition mmo_post_g (vy vm : Term (mmbCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) (clemv_ty 4))
    : Assertion (mmbCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( asn.exist "u" ty_xlenbits (asn.exist "cx" ty_xlenbits
    (asn.exist "xr" (clemv_ty 4) (asn.exist "xd" (clemv_ty 4)
      ( x_state (term_var "x") (term_var "n") (term_var "VX")
          (term_var "u") (term_var "cx") (term_var "xr") (term_var "xd")
        ∗ asn.formula (formula_propeq (term_var "cx") (term_val ty_xlenbits bv.zero))
        ∗ secLeakvar "u" ∗ secLeakvar "cx" ))))
    ∗ clem_arrv 4 4 "yv" (t_add (term_var "y") 4) (term_var "n")
        (t_off (term_var "y") (term_var "n") 4) vy
    ∗ clem_arrv 4 4 "mv" (t_add (term_var "m") 4) (term_var "n")
        (t_off (term_var "m") (term_var "n") 4) vm
    ∗ asn.exist "dv" (clemv_ty 4)
        (clem_arrv 4 4 "dd" (term_var "d") (t_add (term_var "n") 1)
           (t_off (term_var "d") (term_var "n") 4) (term_var "dv"))
    ∗ mmb_regs (term_var "x") (term_var "y") (term_var "m") (term_var "d")
        (term_var "n") (term_var "L4") (term_var "sp") (term_var "m0i")
    ∗ mmb_scratch )%asn.
Definition mmo_post := mmo_post_g (term_var "VY") (term_var "VM").

Definition mmoSpec : SegSpec mmbCtx [ctx] :=
  MkSegSpec "q" (ExitOff 620) mmo_instrs 20 [] mmo_pre mmo_post.
Definition mmoRec : @CFGVerifierContract mmbCtx := ss_contract mmoSpec.
Definition mmoBlk : BlkAnnot := ss_blk mmoSpec.

(* after the latch's `sw` to d[n] (auto-open took the window cell "dw"):
   the cell onto "dd", the emptied window and the two emptied rest pieces
   eliminated (ZZMmD.v's merge); y and m joined back (Emiel "Latch joins") *)
Definition mmo_merge : list Annot :=
  [ cl (clem_arrv_add_last 4 4 "dd")
  ; cl (clem_arrv_empty_elim 4 4 "dw")
  ; cl (clem_arrv_empty_elim 4 4 "dq")
  ; cl (clem_arrv_empty_elim 4 4 "dt")
  ; cl (clem_arrv_join 4 4 "yq" "yt" "yv")
  ; cl (clem_arrv_join 4 4 "mq" "mt" "mv") ].

(* 2 the latch's `sw`: then the merge; 5 the body: a BLOCK.
   `_g`: the merge as a parameter (negative control (c2)) *)
Definition mmo_annot_g (mg : list Annot) : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before := nil
               ; ai_instr := ins
               ; ai_ghost_after := if Nat.eqb i 2 then mg else nil
               ; ai_block := if Nat.eqb i 5 then Some mmbBlk else None |})
    (List.combine (List.seq 0 (length mmo_instrs)) mmo_instrs).
Definition mmo_annot : list AnnotInstr := mmo_annot_g mmo_merge.

Example mmo_lint : (unbare_exists mmo_pre, unbare_exists mmo_post) = ([], []) := eq_refl.

Lemma valid_mmo : cfg_vc_loop mmoBlk mmo_annot.
Proof. Time solve_mb_vc. Qed.

(* negative controls *)
(* (c1) y's and m's values swapped in the post *)
Goal cfg_vc_loop (ss_blk (MkSegSpec (F := mmbCtx) (E := [ctx]) "q" (ExitOff 620) mmo_instrs 20 []
                    mmo_pre (mmo_post_g (term_var "VM") (term_var "VY")))) mmo_annot.
Proof. Time Fail solve [solve_mb_vc]. Abort.
(* (c2) no latch merge: the body's end shape never becomes its start shape *)
Goal cfg_vc_loop mmoBlk (mmo_annot_g []).
Proof. Time Fail solve [solve_mb_vc]. Abort.
