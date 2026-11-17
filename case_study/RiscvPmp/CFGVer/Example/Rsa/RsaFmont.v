(* ========================================================================= *)
(* Example/Rsa/RsaFmont.v -- PLAN-rsa.md Phase 4f: br_i31_from_monty        *)
(* (src/int/i31_fmont.c, the HARDENED build: the final conditional subtract *)
(* is br_i31_sub(x, m, NOT(br_i31_sub(x, m, 0)))).  LIGHT, VCs only.        *)
(*                                                                           *)
(*    0:  jal ra, br_i31_from_monty     the harness: call once,              *)
(*    4:  j   _etext                    then leave                           *)
(*    8:  br_i31_from_monty             linked with its callee:              *)
(*  308:  br_i31_sub (function index 75): RsaSpikeSub.sub_instrs word for   *)
(*        word (fm_slice_sub)                                                *)
(*                                                                           *)
(* Function indices (byte offset - 8) / 4:                                   *)
(*   0..5    frame (32 bytes), saves ra, s0..s3                              *)
(*   6..9    n = (m[0]+31)>>5 (a3); beqz n -> 61 (infeasible, 0 < h)        *)
(*   10..20  the loop's registers: a4 = u = 0, a5 = 0x7fffffff, a6 = &x[n], *)
(*           a7 = &m[2], t0 = &x[2], t1 = m's end, t2 = 1; j -> 24          *)
(*   21..23  .LBB0_2  the outer LATCH: u++, x[n] := the carry (t4),         *)
(*           beq u, n -> 61                                                  *)
(*   24..36  .LBB0_3  the outer BODY's head: f = (x[1]*m0i) & 0x7fffffff    *)
(*           (t3), the v = 0 trip of the inner loop peeled off (it stores   *)
(*           nothing); beq n, 1 -> 21                                        *)
(*   37..39  the carry's top bit, t5 = &x[2], t6 = &m[2]                    *)
(*   40..59  .LBB0_5  the INNER loop, a do-while over v = 1..n-1:           *)
(*           x[v] := low 31 bits of x[v+1] + f*m[v+1] + carry               *)
(*   60      j -> 21                                                         *)
(*   61..74  sub(x, m, 0); a2 = result ^ 1; restores; the TAIL sub(x, m, a2)*)
(*   75..102 br_i31_sub                                                      *)
(*                                                                           *)
(* The outer loop is ROTATED (the prologue jumps into the body, the latch   *)
(* sits in front of it), as br_i31_montymul's is, so the cut is             *)
(* RsaMontymulOuter.v's -- four VCs:                                         *)
(*   fmiBlk  the INNER loop (40..59), a self-calling suffix-form block: a   *)
(*           file-local spec in RsaMontymul.v's vocabulary (mm_d, mm_bounds;*)
(*           Emiel 2026-11-16 "new spec, old vocabulary"): x is shifted     *)
(*           down in place, so it has d's three parts -- done "dd", the     *)
(*           one-cell window "dw", the rest "xt"; m's rest "mt" only read.  *)
(*   fmbBlk  the BODY (24..60), exit its own base - 12 (the latch); the     *)
(*           inner loop a block at 16.                                       *)
(*   fmoBlk  the LOOP (21..60), latch + body, the body a block at 3; exit   *)
(*           61 (offset 160).                                                *)
(*   fmBlk   the FUNCTION, exit the return address; blocks: the loop (21),  *)
(*           the body (24, entered from the prologue), br_i31_sub (75,      *)
(*           entered from the jal at 64 and the tail `j` at 74).            *)
(*                                                                           *)
(* x and m are WHOLE at the body's entry.  The body puts x in the inner     *)
(* loop's start shape (done empty, window x[1], rest x[2..n]) and cuts m    *)
(* at 1 (t2) into "mh" = m[1] and "mt"; the LATCH merges both back (Emiel   *)
(* 2026-11-13 "Latch joins"), also on the n = 1 path, which skips the inner *)
(* loop with the same shape (rest and done empty).                           *)
(*                                                                           *)
(* m0i (a2) is SECRET (Emiel 2026-11-16): no secLeakvar, and f, the carry   *)
(* and x's limbs never reach a branch or an address.                        *)
(*                                                                           *)
(* Instructions: tools/bearssl/listings/linked/from_monty_linked.v          *)
(* (hardened i31_fmont.s + i31_sub.s + spike/harness_fmont.s, `ld.lld       *)
(* --relax -Ttext=0`, `llvm-objdump-18 -d --no-show-raw-insn`,              *)
(* `asm_to_ast.py --objdump --tables-aliases --name fmm`), copied verbatim. *)
(* Regenerate, do not edit.                                                  *)
(* ========================================================================= *)
From Katamaran Require Import RiscvPmp.CFGVer.Example.Prelude.
From Katamaran Require Import RiscvPmp.CFGVer.GenSegment.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamClose.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamLoopN.
From Katamaran Require Import RiscvPmp.CFGVer.Example.InvLint.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaMontymul.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaMontymulOuter.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaSpikeSub.

Definition fmm_instrs : list AST :=
  [ RISCV_JAL (bv.of_Z 8) X1   (* jal	L_8	# 0x0: jal 0x8 <br_i31_from_monty> *)
  ; RISCV_JAL (bv.of_Z 420) X0   (* j	L_1a8	# 0x4: j 0x1a8 <_etext> *)
  ; ITYPE (bv.of_Z (-32)) X2 X2 RISCV_ADDI   (* addi	sp, sp, -32	# 0x8: addi sp, sp, -0x20 *)
  ; STORE (bv.of_Z 28) X1 X2 WORD   (* sw	ra, 28(sp)	# 0xc: sw ra, 0x1c(sp) *)
  ; STORE (bv.of_Z 24) S0 X2 WORD   (* sw	s0, 24(sp)	# 0x10: sw s0, 0x18(sp) *)
  ; STORE (bv.of_Z 20) S1 X2 WORD   (* sw	s1, 20(sp)	# 0x14: sw s1, 0x14(sp) *)
  ; STORE (bv.of_Z 16) S2 X2 WORD   (* sw	s2, 16(sp)	# 0x18: sw s2, 0x10(sp) *)
  ; STORE (bv.of_Z 12) S3 X2 WORD   (* sw	s3, 12(sp)	# 0x1c: sw s3, 0xc(sp) *)
  ; LOAD (bv.of_Z 0) A1 A3 false WORD   (* lw	a3, 0(a1)	# 0x20: lw a3, 0x0(a1) *)
  ; ITYPE (bv.of_Z 31) A3 A3 RISCV_ADDI   (* addi	a3, a3, 31	# 0x24: addi a3, a3, 0x1f *)
  ; SHIFTIOP (bv.of_Z 5) A3 A3 RISCV_SRLI   (* srli	a3, a3, 5	# 0x28: srli a3, a3, 0x5 *)
  ; BTYPE (bv.of_Z 208) X0 A3 RISCV_BEQ   (* beqz	a3, L_fc	# 0x2c: beqz a3, 0xfc <.LBB0_6> *)
  ; ITYPE (bv.of_Z 0) X0 A4 RISCV_ADDI   (* li	a4, 0	# 0x30: li a4, 0x0 *)
  ; UTYPE (bv.of_Z 524288) A5 RISCV_LUI   (* lui	a5, 524288	# 0x34: lui a5, 0x80000 *)
  ; ITYPE (bv.of_Z (-1)) A5 A5 RISCV_ADDI   (* addi	a5, a5, -1	# 0x38: addi a5, a5, -0x1 *)
  ; SHIFTIOP (bv.of_Z 2) A3 T1 RISCV_SLLI   (* slli	t1, a3, 2	# 0x3c: slli t1, a3, 0x2 *)
  ; RTYPE T1 A0 A6 RISCV_ADD   (* add	a6, a0, t1	# 0x40: add a6, a0, t1 *)
  ; ITYPE (bv.of_Z 8) A1 A7 RISCV_ADDI   (* addi	a7, a1, 8	# 0x44: addi a7, a1, 0x8 *)
  ; ITYPE (bv.of_Z 8) A0 T0 RISCV_ADDI   (* addi	t0, a0, 8	# 0x48: addi t0, a0, 0x8 *)
  ; RTYPE A1 T1 T1 RISCV_ADD   (* add	t1, t1, a1	# 0x4c: add t1, t1, a1 *)
  ; ITYPE (bv.of_Z 4) T1 T1 RISCV_ADDI   (* addi	t1, t1, 4	# 0x50: addi t1, t1, 0x4 *)
  ; ITYPE (bv.of_Z 1) X0 T2 RISCV_ADDI   (* li	t2, 1	# 0x54: li t2, 0x1 *)
  ; RISCV_JAL (bv.of_Z 16) X0   (* j	L_68	# 0x58: j 0x68 <.LBB0_3> *)
  ; ITYPE (bv.of_Z 1) A4 A4 RISCV_ADDI   (* addi	a4, a4, 1	# 0x5c: addi a4, a4, 0x1 *)
  ; STORE (bv.of_Z 0) T4 A6 WORD   (* sw	t4, 0(a6)	# 0x60: sw t4, 0x0(a6) *)
  ; BTYPE (bv.of_Z 152) A3 A4 RISCV_BEQ   (* beq	a4, a3, L_fc	# 0x64: beq a4, a3, 0xfc <.LBB0_6> *)
  ; LOAD (bv.of_Z 4) A0 T4 false WORD   (* lw	t4, 4(a0)	# 0x68: lw t4, 0x4(a0) *)
  ; LOAD (bv.of_Z 4) A1 T5 false WORD   (* lw	t5, 4(a1)	# 0x6c: lw t5, 0x4(a1) *)
  ; MUL T3 T4 A2   (* mul	t3, t4, a2	# 0x70: mul t3, t4, a2 *)
  ; RTYPE A5 T3 T3 RISCV_AND   (* and	t3, t3, a5	# 0x74: and t3, t3, a5 *)
  ; MULHU S0 T5 T3   (* mulhu	s0, t5, t3	# 0x78: mulhu s0, t5, t3 *)
  ; MUL T5 T5 T3   (* mul	t5, t5, t3	# 0x7c: mul t5, t5, t3 *)
  ; RTYPE T4 T5 T4 RISCV_ADD   (* add	t4, t5, t4	# 0x80: add t4, t5, t4 *)
  ; RTYPE T5 T4 T5 RISCV_SLTU   (* sltu	t5, t4, t5	# 0x84: sltu t5, t4, t5 *)
  ; RTYPE T5 S0 S0 RISCV_ADD   (* add	s0, s0, t5	# 0x88: add s0, s0, t5 *)
  ; SHIFTIOP (bv.of_Z 1) S0 T5 RISCV_SLLI   (* slli	t5, s0, 1	# 0x8c: slli t5, s0, 0x1 *)
  ; SHIFTIOP (bv.of_Z 31) T4 T4 RISCV_SRLI   (* srli	t4, t4, 31	# 0x90: srli t4, t4, 0x1f *)
  ; RTYPE T5 T4 T4 RISCV_OR   (* or	t4, t4, t5	# 0x94: or t4, t4, t5 *)
  ; BTYPE (bv.of_Z (-60)) T2 A3 RISCV_BEQ   (* beq	a3, t2, L_5c	# 0x98: beq a3, t2, 0x5c <.LBB0_2> *)
  ; SHIFTIOP (bv.of_Z 31) S0 S0 RISCV_SRLI   (* srli	s0, s0, 31	# 0x9c: srli s0, s0, 0x1f *)
  ; ITYPE (bv.of_Z 0) T0 T5 RISCV_ADDI   (* mv	t5, t0	# 0xa0: mv t5, t0 *)
  ; ITYPE (bv.of_Z 0) A7 T6 RISCV_ADDI   (* mv	t6, a7	# 0xa4: mv t6, a7 *)
  ; LOAD (bv.of_Z 0) T6 S1 false WORD   (* lw	s1, 0(t6)	# 0xa8: lw s1, 0x0(t6) *)
  ; LOAD (bv.of_Z 0) T5 S2 false WORD   (* lw	s2, 0(t5)	# 0xac: lw s2, 0x0(t5) *)
  ; MULHU S3 S1 T3   (* mulhu	s3, s1, t3	# 0xb0: mulhu s3, s1, t3 *)
  ; MUL S1 S1 T3   (* mul	s1, s1, t3	# 0xb4: mul s1, s1, t3 *)
  ; RTYPE S2 T4 S2 RISCV_ADD   (* add	s2, t4, s2	# 0xb8: add s2, t4, s2 *)
  ; RTYPE T4 S2 T4 RISCV_SLTU   (* sltu	t4, s2, t4	# 0xbc: sltu t4, s2, t4 *)
  ; RTYPE S1 S2 S1 RISCV_ADD   (* add	s1, s2, s1	# 0xc0: add s1, s2, s1 *)
  ; RTYPE S2 S1 S2 RISCV_SLTU   (* sltu	s2, s1, s2	# 0xc4: sltu s2, s1, s2 *)
  ; RTYPE S3 S0 S0 RISCV_ADD   (* add	s0, s0, s3	# 0xc8: add s0, s0, s3 *)
  ; RTYPE T4 S0 T4 RISCV_ADD   (* add	t4, s0, t4	# 0xcc: add t4, s0, t4 *)
  ; RTYPE S2 T4 S0 RISCV_ADD   (* add	s0, t4, s2	# 0xd0: add s0, t4, s2 *)
  ; SHIFTIOP (bv.of_Z 1) S0 T4 RISCV_SLLI   (* slli	t4, s0, 1	# 0xd4: slli t4, s0, 0x1 *)
  ; SHIFTIOP (bv.of_Z 31) S1 S2 RISCV_SRLI   (* srli	s2, s1, 31	# 0xd8: srli s2, s1, 0x1f *)
  ; RTYPE T4 S2 T4 RISCV_OR   (* or	t4, s2, t4	# 0xdc: or t4, s2, t4 *)
  ; SHIFTIOP (bv.of_Z 31) S0 S0 RISCV_SRLI   (* srli	s0, s0, 31	# 0xe0: srli s0, s0, 0x1f *)
  ; RTYPE A5 S1 S1 RISCV_AND   (* and	s1, s1, a5	# 0xe4: and s1, s1, a5 *)
  ; STORE (bv.of_Z (-4)) S1 T5 WORD   (* sw	s1, -4(t5)	# 0xe8: sw s1, -0x4(t5) *)
  ; ITYPE (bv.of_Z 4) T6 T6 RISCV_ADDI   (* addi	t6, t6, 4	# 0xec: addi t6, t6, 0x4 *)
  ; ITYPE (bv.of_Z 4) T5 T5 RISCV_ADDI   (* addi	t5, t5, 4	# 0xf0: addi t5, t5, 0x4 *)
  ; BTYPE (bv.of_Z (-76)) T1 T6 RISCV_BNE   (* bne	t6, t1, L_a8	# 0xf4: bne t6, t1, 0xa8 <.LBB0_5> *)
  ; RISCV_JAL (bv.of_Z (-156)) X0   (* j	L_5c	# 0xf8: j 0x5c <.LBB0_2> *)
  ; ITYPE (bv.of_Z 0) A0 S0 RISCV_ADDI   (* mv	s0, a0	# 0xfc: mv s0, a0 *)
  ; ITYPE (bv.of_Z 0) A1 S1 RISCV_ADDI   (* mv	s1, a1	# 0x100: mv s1, a1 *)
  ; ITYPE (bv.of_Z 0) X0 A2 RISCV_ADDI   (* li	a2, 0	# 0x104: li a2, 0x0 *)
  ; RISCV_JAL (bv.of_Z 44) X1   (* jal	L_134	# 0x108: jal 0x134 <br_i31_sub> *)
  ; ITYPE (bv.of_Z 1) A0 A2 RISCV_XORI   (* xori	a2, a0, 1	# 0x10c: xori a2, a0, 0x1 *)
  ; ITYPE (bv.of_Z 0) S0 A0 RISCV_ADDI   (* mv	a0, s0	# 0x110: mv a0, s0 *)
  ; ITYPE (bv.of_Z 0) S1 A1 RISCV_ADDI   (* mv	a1, s1	# 0x114: mv a1, s1 *)
  ; LOAD (bv.of_Z 28) X2 X1 false WORD   (* lw	ra, 28(sp)	# 0x118: lw ra, 0x1c(sp) *)
  ; LOAD (bv.of_Z 24) X2 S0 false WORD   (* lw	s0, 24(sp)	# 0x11c: lw s0, 0x18(sp) *)
  ; LOAD (bv.of_Z 20) X2 S1 false WORD   (* lw	s1, 20(sp)	# 0x120: lw s1, 0x14(sp) *)
  ; LOAD (bv.of_Z 16) X2 S2 false WORD   (* lw	s2, 16(sp)	# 0x124: lw s2, 0x10(sp) *)
  ; LOAD (bv.of_Z 12) X2 S3 false WORD   (* lw	s3, 12(sp)	# 0x128: lw s3, 0xc(sp) *)
  ; ITYPE (bv.of_Z 32) X2 X2 RISCV_ADDI   (* addi	sp, sp, 32	# 0x12c: addi sp, sp, 0x20 *)
  ; RISCV_JAL (bv.of_Z 4) X0   (* j	L_134	# 0x130: j 0x134 <br_i31_sub> *)
  ; LOAD (bv.of_Z 0) A0 A3 false WORD   (* lw	a3, 0(a0)	# 0x134: lw a3, 0x0(a0) *)
  ; ITYPE (bv.of_Z 63) A3 A4 RISCV_ADDI   (* addi	a4, a3, 63	# 0x138: addi a4, a3, 0x3f *)
  ; ITYPE (bv.of_Z 64) X0 A3 RISCV_ADDI   (* li	a3, 64	# 0x13c: li a3, 0x40 *)
  ; BTYPE (bv.of_Z 96) A3 A4 RISCV_BLTU   (* bltu	a4, a3, L_1a0	# 0x140: bltu a4, a3, 0x1a0 <.LBB0_4> *)
  ; ITYPE (bv.of_Z 0) X0 A3 RISCV_ADDI   (* li	a3, 0	# 0x144: li a3, 0x0 *)
  ; SHIFTIOP (bv.of_Z 5) A4 A5 RISCV_SRLI   (* srli	a5, a4, 5	# 0x148: srli a5, a4, 0x5 *)
  ; RTYPE A2 X0 A2 RISCV_SUB   (* neg	a2, a2	# 0x14c: neg a2, a2 *)
  ; ITYPE (bv.of_Z 4) A1 A4 RISCV_ADDI   (* addi	a4, a1, 4	# 0x150: addi a4, a1, 0x4 *)
  ; ITYPE (bv.of_Z 4) A0 A0 RISCV_ADDI   (* addi	a0, a0, 4	# 0x154: addi a0, a0, 0x4 *)
  ; SHIFTIOP (bv.of_Z 2) A5 A5 RISCV_SLLI   (* slli	a5, a5, 2	# 0x158: slli a5, a5, 0x2 *)
  ; RTYPE A5 A1 A1 RISCV_ADD   (* add	a1, a1, a5	# 0x15c: add a1, a1, a5 *)
  ; LOAD (bv.of_Z 0) A0 A6 false WORD   (* lw	a6, 0(a0)	# 0x160: lw a6, 0x0(a0) *)
  ; LOAD (bv.of_Z 0) A4 A5 false WORD   (* lw	a5, 0(a4)	# 0x164: lw a5, 0x0(a4) *)
  ; RTYPE A3 A6 A3 RISCV_ADD   (* add	a3, a6, a3	# 0x168: add a3, a6, a3 *)
  ; RTYPE A5 A3 A5 RISCV_SUB   (* sub	a5, a3, a5	# 0x16c: sub a5, a3, a5 *)
  ; SHIFTIOP (bv.of_Z 31) A5 A3 RISCV_SRAI   (* srai	a3, a5, 31	# 0x170: srai a3, a5, 0x1f *)
  ; SHIFTIOP (bv.of_Z 1) A5 A7 RISCV_SLLI   (* slli	a7, a5, 1	# 0x174: slli a7, a5, 0x1 *)
  ; SHIFTIOP (bv.of_Z 1) A7 A7 RISCV_SRLI   (* srli	a7, a7, 1	# 0x178: srli a7, a7, 0x1 *)
  ; RTYPE A6 A7 A7 RISCV_XOR   (* xor	a7, a7, a6	# 0x17c: xor a7, a7, a6 *)
  ; RTYPE A2 A7 A7 RISCV_AND   (* and	a7, a7, a2	# 0x180: and a7, a7, a2 *)
  ; RTYPE A6 A7 A6 RISCV_XOR   (* xor	a6, a7, a6	# 0x184: xor a6, a7, a6 *)
  ; STORE (bv.of_Z 0) A6 A0 WORD   (* sw	a6, 0(a0)	# 0x188: sw a6, 0x0(a0) *)
  ; ITYPE (bv.of_Z 4) A4 A4 RISCV_ADDI   (* addi	a4, a4, 4	# 0x18c: addi a4, a4, 0x4 *)
  ; ITYPE (bv.of_Z 4) A0 A0 RISCV_ADDI   (* addi	a0, a0, 4	# 0x190: addi a0, a0, 0x4 *)
  ; BTYPE (bv.of_Z (-52)) A1 A4 RISCV_BNE   (* bne	a4, a1, L_160	# 0x194: bne a4, a1, 0x160 <.LBB0_2> *)
  ; SHIFTIOP (bv.of_Z 31) A5 A0 RISCV_SRLI   (* srli	a0, a5, 31	# 0x198: srli a0, a5, 0x1f *)
  ; RISCV_JALR (bv.of_Z 0) X1 X0   (* ret		# 0x19c: ret *)
  ; ITYPE (bv.of_Z 0) X0 A0 RISCV_ADDI   (* li	a0, 0	# 0x1a0: li a0, 0x0 *)
  ; RISCV_JALR (bv.of_Z 0) X1 X0   (* ret		# 0x1a4: ret *)
  ].

(* Byte offset of each function's first instruction in fmm_instrs. *)
Definition fmm__start_off : N := 0.
Definition fmm_br_i31_from_monty_off : N := 8.
Definition fmm_br_i31_sub_off : N := 308.

(* the function: the listing without the harness *)
Definition fm_instrs : list AST := List.skipn 2 fmm_instrs.

(* br_i31_sub's code is RsaSpikeSub's, word for word *)
Example fm_slice_sub : List.skipn 75 fm_instrs = sub_instrs := eq_refl.

(* ------------------------------------------------------------------------ *)
(* 1. THE INNER LOOP (.LBB0_5): function indices 40..59, exit 60 (offset 80)*)
(*    One limb per trip: t6 = &m[v+1], t5 = &x[v+1], t1 = m's end; t3 = f,  *)
(*    t4/s0 the carry.  Do-while, entered with c <> 0.                      *)
(* ------------------------------------------------------------------------ *)
(* SUFFIX form, RsaMontymul.mmtSpec's twin without y.  FIXED: the code base *)
(* q, m's and x's ends eM, eX, x's start xS, the total T and the factor fm. *)
(* ENTRY: the count c to go, the done count k, m's rest (read only) and x's *)
(* three parts.                                                              *)
Definition fmi_instrs : list AST := List.firstn 20 (List.skipn 40 fm_instrs).

Definition fmiF : LCtx :=
  ["q"∷ty_xlenbits; "eM"∷ty_xlenbits; "eX"∷ty_xlenbits; "xS"∷ty_xlenbits;
   "T"∷ty_xlenbits; "fm"∷ty_xlenbits].
Definition fmiE : LCtx :=
  ["c"∷ty_xlenbits; "k"∷ty_xlenbits; "mr"∷clemv_ty 4;
   "dd"∷clemv_ty 4; "dw"∷clemv_ty 4; "dr"∷clemv_ty 4].
Definition fmiCtx : LCtx := fmiF ▻▻ fmiE.

Definition fmi_scratch {Σ} : Assertion Σ :=
  ( asn.exist "w29" ty_xlenbits (T4 ↦ᵣ term_var "w29")
    ∗ asn.exist "w8" ty_xlenbits (S0 ↦ᵣ term_var "w8")
    ∗ asn.exist "w9" ty_xlenbits (S1 ↦ᵣ term_var "w9")
    ∗ asn.exist "w18" ty_xlenbits (S2 ↦ᵣ term_var "w18")
    ∗ asn.exist "w19" ty_xlenbits (S3 ↦ᵣ term_var "w19") )%asn.

Definition fmi_regs {Σ} (c eM eX fm : Term Σ ty_xlenbits) : Assertion Σ :=
  ( T6 ↦ᵣ ln_back eM c 0 ∗ T5 ↦ᵣ ln_back eX c 0
    ∗ T1 ↦ᵣ eM ∗ T3 ↦ᵣ fm ∗ A5 ↦ᵣ mask31 )%asn.

(* `_g`: with or without `c <> 0` (negative control (c2)) *)
Definition fmi_pre_g (nz : Assertion (fmiCtx ▻ "a"∷ty_xlenbits))
    : Assertion (fmiCtx ▻ "a"∷ty_xlenbits) :=
  ( clem_arrv 4 4 "mt" (ln_back (term_var "eM") (term_var "c") 0) (term_var "c")
      (term_var "eM") (term_var "mr")
    ∗ mm_d "xt" (term_var "c") (term_var "k") (term_var "eX") (term_var "xS")
        (term_var "dd") (term_var "dw") (term_var "dr")
    ∗ fmi_regs (term_var "c") (term_var "eM") (term_var "eX") (term_var "fm")
    ∗ secLeakvar "c" ∗ secLeakvar "k"
    ∗ nz
    ∗ mm_bounds (term_var "c") (term_var "k") (term_var "T")
    ∗ secLeakvar "eM" ∗ secLeakvar "eX"
    ∗ fmi_scratch )%asn.
Definition fmi_pre : Assertion (fmiCtx ▻ "a"∷ty_xlenbits) :=
  fmi_pre_g (asn.formula (formula_relop bop.neq (term_var "c") (term_val ty_xlenbits bv.zero))).

(* at the exit: m's rest unchanged; x in its end shape (c0 = 0 limbs to go,
   all T done, the window on x[n]); the cursors at the ends.
   `_g`: the done count as a parameter (negative control (c1)) *)
Definition fmiP : LCtx := fmiCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits.
Definition fmiQ : LCtx :=
  fmiP ▻ "c0"∷ty_xlenbits ▻ "dd0"∷clemv_ty 4 ▻ "dw0"∷clemv_ty 4 ▻ "dr0"∷clemv_ty 4.
Definition fmi_post_g (kd : Term fmiQ ty_xlenbits) : Assertion fmiP :=
  ( clem_arrv 4 4 "mt" (ln_back (term_var "eM") (term_var "c") 0) (term_var "c")
      (term_var "eM") (term_var "mr")
    ∗ asn.exist "c0" ty_xlenbits
      (asn.exist "dd0" (clemv_ty 4) (asn.exist "dw0" (clemv_ty 4) (asn.exist "dr0" (clemv_ty 4)
      ( mm_d "xt" (term_var "c0") kd (term_var "eX") (term_var "xS")
          (term_var "dd0") (term_var "dw0") (term_var "dr0")
        ∗ fmi_regs (term_var "c0") (term_var "eM") (term_var "eX") (term_var "fm")
        ∗ asn.formula (formula_propeq (term_var "c0") (term_val ty_xlenbits bv.zero)) ))))
    ∗ fmi_scratch )%asn.
Definition fmi_post : Assertion fmiP := fmi_post_g (term_var "T").

Definition fmiSpec : SegSpec fmiF fmiE :=
  MkSegSpec "q" (ExitOff 80) fmi_instrs 30 [] fmi_pre fmi_post.
Definition fmiRec : @CFGVerifierContract fmiCtx := ss_contract fmiSpec.
Definition fmiBlk : BlkAnnot := ss_blk fmiSpec.

(* m: no ghosts (auto-open/close).  1 lw x[v+1]: from the rest into the
   window; 16 sw x[v]: the window's first cell, then onto done *)
Definition fmi_annot : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before :=
                   if Nat.eqb i 1 then [ cl (clem_arrv_take_first 4 4 "xt") ]
                   else if Nat.eqb i 16 then [ cl (clem_arrv_take_first 4 4 "dw") ]
                   else nil
               ; ai_instr := ins
               ; ai_ghost_after :=
                   if Nat.eqb i 1 then [ cl (clem_arrv_add_last 4 4 "dw") ]
                   else if Nat.eqb i 16 then [ cl (clem_arrv_add_last 4 4 "dd") ]
                   else nil
               ; ai_block := None |})
    (List.combine (List.seq 0 (length fmi_instrs)) fmi_instrs).

Example fmi_lint : (unbare_exists fmi_pre, unbare_exists fmi_post) = ([], []) := eq_refl.

Lemma valid_fmi_loop : cfg_vc_loop fmiBlk fmi_annot.
Proof. Time solve_mb_vc. Qed.

(* NEGATIVE CONTROLS (each must FAIL) *)
(* (c1) x's done count claimed to stay k (it must reach T = k + c) *)
Goal cfg_vc_loop (ss_blk (MkSegSpec (F := fmiF) (E := fmiE) "q" (ExitOff 80) fmi_instrs 30 []
                    fmi_pre (fmi_post_g (term_var "k")))) fmi_annot.
Proof. Time Fail solve [solve_mb_vc]. Abort.
(* (c2) no `c <> 0`: auto-open's take_first on m cannot fire *)
Goal cfg_vc_loop (ss_blk (MkSegSpec (F := fmiF) (E := fmiE) "q" (ExitOff 80) fmi_instrs 30 []
                    (fmi_pre_g ⊤%asn) fmi_post)) fmi_annot.
Proof. Time Fail solve [solve_mb_vc]. Abort.

(* ------------------------------------------------------------------------ *)
(* 2. THE BODY (.LBB0_3): function indices 24..60, exit the latch (its own  *)
(*    base - 12); one outer trip without the latch.                          *)
(* ------------------------------------------------------------------------ *)
(* q: the code base; x, m: the pointer arguments; n = (m[0]+31)>>5; m0i     *)
(* (secret); VM: m's limbs.  The outer counter u (a4) is an existential:    *)
(* the body does not touch it, the latch only needs it public.              *)
Definition fmbCtx : LCtx :=
  ["q"∷ty_xlenbits; "x"∷ty_xlenbits; "m"∷ty_xlenbits; "n"∷ty_xlenbits;
   "m0i"∷ty_xlenbits; "VM"∷clemv_ty 4].

(* the registers the body only reads (set by the prologue) *)
Definition fmb_regs {Σ} (x m n m0i : Term Σ ty_xlenbits) : Assertion Σ :=
  ( A0 ↦ᵣ x ∗ A1 ↦ᵣ m ∗ A2 ↦ᵣ m0i ∗ A3 ↦ᵣ n ∗ A5 ↦ᵣ mask31
    ∗ A6 ↦ᵣ t_off x n 0 ∗ A7 ↦ᵣ t_add m 8 ∗ T0 ↦ᵣ t_add x 8
    ∗ T1 ↦ᵣ t_off m n 4 ∗ T2 ↦ᵣ tv 1 )%asn.

(* the outer counter: public, any value *)
Definition fmb_cnt {Σ} : Assertion Σ :=
  asn.exist "u" ty_xlenbits
    (A4 ↦ᵣ term_var "u" ∗ asn.formula (formula_secLeak (term_var "u")))%asn.

(* everything the body (or the inner loop) overwrites; t4 carries the top
   word to the latch, which stores it whatever it is *)
Definition fmb_scratch {Σ} : Assertion Σ :=
  ( asn.exist "w28" ty_xlenbits (T3 ↦ᵣ term_var "w28")
    ∗ asn.exist "w29" ty_xlenbits (T4 ↦ᵣ term_var "w29")
    ∗ asn.exist "w30" ty_xlenbits (T5 ↦ᵣ term_var "w30")
    ∗ asn.exist "w31" ty_xlenbits (T6 ↦ᵣ term_var "w31")
    ∗ asn.exist "w8" ty_xlenbits (S0 ↦ᵣ term_var "w8")
    ∗ asn.exist "w9" ty_xlenbits (S1 ↦ᵣ term_var "w9")
    ∗ asn.exist "w18" ty_xlenbits (S2 ↦ᵣ term_var "w18")
    ∗ asn.exist "w19" ty_xlenbits (S3 ↦ᵣ term_var "w19") )%asn.

(* facts about the context, needed by every entry: at least one limb, the
   counts below 2^30 (n - 1 is the inner loop's count), publicness *)
Definition fmb_facts : Assertion (fmbCtx ▻ "a"∷ty_xlenbits) :=
  ( asn.formula (formula_relop bop.neq (term_var "n") (term_val ty_xlenbits bv.zero))
    ∗ lt30 (term_var "n") ∗ lt30 (t_add (term_var "n") (-1))
    ∗ asn.formula (formula_relop bop.bvule (tv 1) (term_var "n"))
    ∗ secLeakvar "x" ∗ secLeakvar "m" ∗ secLeakvar "n" )%asn.

(* x whole (any value), m whole *)
Definition fmb_arrays {Σ} (x m n : Term Σ ty_xlenbits) (vm : Term Σ (clemv_ty 4))
    : Assertion Σ :=
  ( asn.exist "dv" (clemv_ty 4)
      (clem_arrv 4 4 "dd" (subst (t_add x 4) sub_wk1) (subst n sub_wk1)
         (subst (t_off x n 4) sub_wk1) (term_var "dv"))
    ∗ clem_arrv 4 4 "mv" (t_add m 4) n (t_off m n 4) vm )%asn.

Definition fmb_pre : Assertion (fmbCtx ▻ "a"∷ty_xlenbits) :=
  ( fmb_arrays (term_var "x") (term_var "m") (term_var "n") (term_var "VM")
    ∗ fmb_cnt
    ∗ fmb_regs (term_var "x") (term_var "m") (term_var "n") (term_var "m0i")
    ∗ fmb_facts
    ∗ fmb_scratch )%asn.

(* the latch's entry: x in the inner loop's END shape -- done x[1..n-1]
   ("dd"), the window x[n] ("dw"), the emptied rest "xt" at the end; m in
   the two pieces of the cut at 1 ("mh" = m[1], "mt" the rest) *)
Definition fmb_post : Assertion (fmbCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( asn.exist "dd" (clemv_ty 4) (asn.exist "dw" (clemv_ty 4) (asn.exist "dt" (clemv_ty 4)
      ( clem_arrv 4 4 "dd" (t_add (term_var "x") 4) (t_add (term_var "n") (-1))
          (t_off (term_var "x") (term_var "n") 0) (term_var "dd")
        ∗ clem_arrv 4 4 "dw" (t_off (term_var "x") (term_var "n") 0) (tv 1)
          (t_off (term_var "x") (term_var "n") 4) (term_var "dw")
        ∗ clem_arrv 4 4 "xt" (t_off (term_var "x") (term_var "n") 4) (tv 0)
          (t_off (term_var "x") (term_var "n") 4) (term_var "dt") )))
    ∗ asn.exist "m1" (clemv_ty 4) (asn.exist "m2" (clemv_ty 4)
      ( clem_arrv 4 4 "mh" (t_add (term_var "m") 4) (tv 1)
          (t_add (term_var "m") 8) (term_var "m1")
        ∗ clem_arrv 4 4 "mt" (t_add (term_var "m") 8) (t_add (term_var "n") (-1))
          (t_off (term_var "m") (term_var "n") 4) (term_var "m2")
        ∗ asn.formula (formula_propeq (term_var "VM")
            (term_binop bop.append (term_var "m1") (term_var "m2"))) ))
    ∗ fmb_cnt
    ∗ fmb_regs (term_var "x") (term_var "m") (term_var "n") (term_var "m0i")
    ∗ fmb_scratch )%asn.

Definition fmb_instrs : list AST := List.firstn 37 (List.skipn 24 fm_instrs).

Definition fmbSpec : SegSpec fmbCtx [ctx] :=
  MkSegSpec "q" (ExitOff 4294967284) fmb_instrs 50 [] fmb_pre fmb_post.
Definition fmbRec : @CFGVerifierContract fmbCtx := ss_contract fmbSpec.
Definition fmbBlk : BlkAnnot := ss_blk fmbSpec.

(* x's split (RsaMontymulOuter.d_split, after the read): x[1] into the
   window, the rest retagged "xt", an empty done array at x[1] *)
Definition fm_x_split : list Annot :=
  [ cl (clem_arrv_empty_at 4 4 "dd" "dw")
  ; cl (clem_arrv_add_first 4 4 "dw")
  ; cl (clem_arrv_empty_at 4 4 "dd" "xt")
  ; cl (clem_arrv_join 4 4 "xt" "dd" "xt")
  ; cl (clem_arrv_empty_at 4 4 "dw" "dd") ].

(* 0 lw x[1]: taken off "dd", then the split; 1 lw m[1]: read in place,
   then m cut at t2 = 1 (before the `beq n, 1`, so both paths have the same
   shape); 16 the inner loop: a BLOCK *)
Definition fmb_annot : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before :=
                   if Nat.eqb i 0 then [ cl (clem_arrv_take_first 4 4 "dd") ]
                   else if Nat.eqb i 1 then [ cl (clem_arrv_take_first 4 4 "mv") ]
                   else nil
               ; ai_instr := ins
               ; ai_ghost_after :=
                   if Nat.eqb i 0 then fm_x_split
                   else if Nat.eqb i 1 then
                     [ cl (clem_arrv_add_first 4 4 "mv")
                     ; cl (clem_arrv_split 4 4 "mv" "mh" "mt" T2) ]
                   else nil
               ; ai_block := if Nat.eqb i 16 then Some fmiBlk else None |})
    (List.combine (List.seq 0 (length fmb_instrs)) fmb_instrs).

Example fmb_lint : (unbare_exists fmb_pre, unbare_exists fmb_post) = ([], []) := eq_refl.

Lemma valid_fmb : cfg_vc_loop fmbBlk fmb_annot.
Proof. Time solve_mb_vc. Qed.

(* ------------------------------------------------------------------------ *)
(* 3. THE OUTER LOOP (.LBB0_2): function indices 21..60, the latch + the    *)
(*    body as a block at 3; exit 61 (offset 160).                            *)
(* ------------------------------------------------------------------------ *)
(* the latch's entry is the body's exit state: fmb_post with "an" read as
   "a", plus the context facts the next body entry consumes again *)
#[local] Existing Instance asn.sub_assertion.
Definition fmo_pre : Assertion (fmbCtx ▻ "a"∷ty_xlenbits) :=
  asn.sep
    (subst fmb_post (sub_snoc (sub_id _) ("an"∷ty_xlenbits) (term_var "a")))
    fmb_facts.

(* at the exit (u = n): x whole again (any value), m whole with its value.
   `_g`: m's value as a parameter (negative control (c1)) *)
Definition fmo_post_g (vm : Term (fmbCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) (clemv_ty 4))
    : Assertion (fmbCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( fmb_arrays (term_var "x") (term_var "m") (term_var "n") vm
    ∗ fmb_cnt
    ∗ fmb_regs (term_var "x") (term_var "m") (term_var "n") (term_var "m0i")
    ∗ fmb_scratch )%asn.
Definition fmo_post := fmo_post_g (term_var "VM").

Definition fmo_instrs : list AST := List.firstn 40 (List.skipn 21 fm_instrs).

Definition fmoSpec : SegSpec fmbCtx [ctx] :=
  MkSegSpec "q" (ExitOff 160) fmo_instrs 20 [] fmo_pre fmo_post.
Definition fmoRec : @CFGVerifierContract fmbCtx := ss_contract fmoSpec.
Definition fmoBlk : BlkAnnot := ss_blk fmoSpec.

(* after the latch's `sw` to x[n] (auto-open took the window cell "dw"):
   the cell onto "dd", the emptied window and rest eliminated; m joined *)
Definition fmo_merge : list Annot :=
  [ cl (clem_arrv_add_last 4 4 "dd")
  ; cl (clem_arrv_empty_elim 4 4 "dw")
  ; cl (clem_arrv_empty_elim 4 4 "xt")
  ; cl (clem_arrv_join 4 4 "mh" "mt" "mv") ].

(* 1 the latch's `sw`: then the merge; 3 the body: a BLOCK.
   `_g`: the merge as a parameter (negative control (c2)) *)
Definition fmo_annot_g (mg : list Annot) : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before := nil
               ; ai_instr := ins
               ; ai_ghost_after := if Nat.eqb i 1 then mg else nil
               ; ai_block := if Nat.eqb i 3 then Some fmbBlk else None |})
    (List.combine (List.seq 0 (length fmo_instrs)) fmo_instrs).
Definition fmo_annot : list AnnotInstr := fmo_annot_g fmo_merge.

Example fmo_lint : (unbare_exists fmo_pre, unbare_exists fmo_post) = ([], []) := eq_refl.

Lemma valid_fmo : cfg_vc_loop fmoBlk fmo_annot.
Proof. Time solve_mb_vc. Qed.

(* negative controls *)
(* (c1) m claimed to come back with another value (x's old limbs do not
   exist as a name here, so: the empty list) *)
Goal cfg_vc_loop (ss_blk (MkSegSpec (F := fmbCtx) (E := [ctx]) "q" (ExitOff 160) fmo_instrs 20 []
                    fmo_pre (fmo_post_g (term_val (clemv_ty 4) nil)))) fmo_annot.
Proof. Time Fail solve [solve_mb_vc]. Abort.
(* (c2) no latch merge: the body's end shape never becomes its start shape *)
Goal cfg_vc_loop fmoBlk (fmo_annot_g []).
Proof. Time Fail solve [solve_mb_vc]. Abort.

(* ------------------------------------------------------------------------ *)
(* 4. THE FUNCTION, ITS EXIT THE RETURN ADDRESS                              *)
(* ------------------------------------------------------------------------ *)
(* q: the code base; r: the return address; sp: the stack pointer on entry; *)
(* v0..v3: s0..s3 on entry; x, m: the pointer arguments (a0, a1); m0i: a2   *)
(* (SECRET); h = m[0] = x[0], the encoded bit length; VX, VM: x's limbs     *)
(* (overwritten) and m's (only read).                                        *)
Definition fmCtx : LCtx :=
  ["q"∷ty_xlenbits; "r"∷ty_xlenbits; "sp"∷ty_xlenbits;
   "v0"∷ty_xlenbits; "v1"∷ty_xlenbits; "v2"∷ty_xlenbits; "v3"∷ty_xlenbits;
   "x"∷ty_xlenbits; "m"∷ty_xlenbits; "m0i"∷ty_xlenbits; "h"∷ty_xlenbits;
   "VX"∷clemv_ty 4; "VM"∷clemv_ty 4].

(* the frame: the 5 words the prologue saves to (sp-20 .. sp-4: s3, s2, s1,
   s0, ra), any value; sp-32 .. sp-24 are never touched *)
Definition fm_frame {Σ} (sp : Term Σ ty_xlenbits) : Assertion Σ :=
  gen_data_at (sub_id Σ) (t_add sp (-20))
    [DCell Secret; DCell Secret; DCell Secret; DCell Secret; DCell Secret] [env].

Local Notation fm_saved :=
  ( X2 ↦ᵣ term_var "sp" ∗ S0 ↦ᵣ term_var "v0" ∗ S1 ↦ᵣ term_var "v1"
    ∗ S2 ↦ᵣ term_var "v2" ∗ S3 ↦ᵣ term_var "v3" )%asn.

(* an operand's limbs, in br_i31_sub's spelling; the loops' n = (h+31)>>5 /
   t_off spelling is bridged by the closer (ZZMontymulFnEqs.v (A)/(B)) *)
Definition fm_limbs {Σ} (t : string) (p h : Term Σ ty_xlenbits) (v : Term Σ (clemv_ty 4))
    : Assertion Σ :=
  clem_arrv 4 4 t (t_off4 p) (t_limbs h) (t_end p h) v.

(* 0 < h < 2^16: at least one limb, and nothing wraps *)
Definition fm_h_range {Σ} (h : Term Σ ty_xlenbits) : Assertion Σ :=
  ( asn.formula (formula_relop bop.bvult (term_val ty_xlenbits bv.zero) h)
    ∗ asn.formula (formula_relop bop.bvult h (term_val ty_xlenbits (bv.of_N 65536))) )%asn.

(* the scratch the loops and br_i31_sub write *)
Definition fm_regs : list reg_spec_rel :=
  [ (A3, Secret); (A4, Secret); (A5, Secret); (A6, Secret); (A7, Secret)
  ; (T0, Secret); (T1, Secret); (T2, Secret); (T3, Secret); (T4, Secret)
  ; (T5, Secret); (T6, Secret) ].
(* the caller-saved registers handed back, any value *)
Definition fm_out_regs : list reg_spec_rel :=
  [ (A0, Secret); (A1, Secret); (A2, Secret); (A3, Secret); (A4, Secret)
  ; (A5, Secret); (A6, Secret); (A7, Secret)
  ; (T0, Secret); (T1, Secret); (T2, Secret); (T3, Secret); (T4, Secret)
  ; (T5, Secret); (T6, Secret) ].

Definition fm_pre : Assertion (fmCtx ▻ "a"∷ty_xlenbits) :=
  ( X1 ↦ᵣ term_var "r"
    ∗ fm_saved ∗ secLeakvar "sp" ∗ fm_frame (term_var "sp")
    ∗ A0 ↦ᵣ term_var "x" ∗ secLeakvar "x"
    ∗ A1 ↦ᵣ term_var "m" ∗ secLeakvar "m"
    ∗ A2 ↦ᵣ term_var "m0i"
    (* x[0] is br_i31_sub's header read, through the bare pointer *)
    ∗ term_var "x" ↦ₘ term_var "h" ∗ asn_in_range_at (term_var "x")
    ∗ fm_limbs "dd" (term_var "x") (term_var "h") (term_var "VX")
    (* m[0] is read through the bare pointer (index 6) *)
    ∗ term_var "m" ↦ₘ term_var "h" ∗ asn_in_range_at (term_var "m")
    ∗ fm_limbs "mv" (term_var "m") (term_var "h") (term_var "VM")
    ∗ secLeakvar "h" ∗ fm_h_range (term_var "h") )%asn.

(* x: header h and SOME limbs (br_i31_sub's out shape); m with its own;
   sp, s0..s3, ra restored; the frame and the scratch any value *)
Definition fm_post : Assertion (fmCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( X1 ↦ᵣ term_var "r"
    ∗ fm_saved ∗ fm_frame (term_var "sp")
    ∗ sub_mem_out "dd" "mv" (term_var "x") (term_var "m") (term_var "h") (term_var "VM")
    ∗ term_var "m" ↦ₘ term_var "h"
    ∗ gen_regs_at (term_var "a") fm_out_regs )%asn.

Definition fmSpec : SegSpec fmCtx [ctx] :=
  MkSegSpec "q" (ExitRet "r") fm_instrs 60 fm_regs fm_pre fm_post.
Definition fmRec : @CFGVerifierContract fmCtx := ss_contract fmSpec.
Definition fmBlk : BlkAnnot := ss_blk fmSpec.

Example fm_lint : (unbare_exists fm_pre, unbare_exists fm_post) = ([], []) := eq_refl.

(* blocks: 21 the outer loop, 24 its body (entered from the prologue's `j`),
   75 br_i31_sub (from the jal at 64 and the tail `j` at 74).  No ghosts. *)
Definition fm_block (i : nat) : option BlkAnnot :=
  if Nat.eqb i 21 then Some fmoBlk
  else if Nat.eqb i 24 then Some fmbBlk
  else if Nat.eqb i 75 then Some (subBlk "dd" "mv")
  else None.

Definition fm_annot : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before := nil ; ai_instr := ins ; ai_ghost_after := nil
               ; ai_block := fm_block i |})
    (List.combine (List.seq 0 (length fm_instrs)) fm_instrs).

Lemma valid_fm : cfg_vc_loop (selfBlk fmRec) fm_annot.
Proof. Time solve_mb_vc. Qed.
