(* ========================================================================= *)
(* Example/Rsa/RsaMontymulFn.v -- PLAN-rsa.md Phase 3c: br_i31_montymul AS  *)
(* A FUNCTION (LIGHT: VCs only; the blocks' validity is RsaMontymulValid.v). *)
(*                                                                           *)
(*   0:  jal ra, br_i31_montymul    the harness: call once,                  *)
(*   4:  j   _etext                 then leave                               *)
(*   8:  br_i31_montymul            hardened build, linked with its callees  *)
(* 928:  memset                     (function index 230)                     *)
(* 956:  br_i31_sub                 (function index 237)                     *)
(*                                                                           *)
(* Function indices (byte offset - 8) / 4:                                   *)
(*   0..13   frame (64 bytes) and the 13 saves                               *)
(*   14..28  m[0] = h, n = (h+31)>>5 (s6), d[0] := h, memset(d+4, 0,        *)
(*           ((h+31)>>3) & -4)                                               *)
(*   29..47  the spills (sp+4: m, sp+0: d, sp+8: m+4), the loop's registers  *)
(*   31      beqz s6 -> 202 (n = 0: infeasible, 0 < h)                       *)
(*   48      .LBB0_2  the outer loop, a block (RsaMontymulOuter.mmoBlk)      *)
(*   53      .LBB0_3  its body, a block (mmbBlk), entered from 47            *)
(*   203     .LBB0_11 d[0] := m[0], sub(d, m, 0), then the TAIL sub(d, m,    *)
(*           dh | NOT ...)                                                   *)
(*   230     memset, a block (RsaMemset.mfsBlk "dd")                         *)
(*   237     br_i31_sub, a block (RsaSpikeSub.subBlk "dd" "mv"), entered     *)
(*           from the jal at 210 and the tail `j` at 229                     *)
(*                                                                           *)
(* The arrays as the CALLER sees them, in br_i31_sub's spelling (t_limbs h  *)
(* limbs from +4, end t_end p h); mmb's n = (h+31)>>5 / t_off spelling is   *)
(* bridged by the closer (ZZMontymulFnEqs.v (A)/(B)).  Ghosts:              *)
(*   28  to_bytes "dd": d's limbs as memset's bytes (count 4·n, closer to   *)
(*       ((h+31)>>3)&-4, ZZMontymulFnEqs.v (C))                              *)
(*   29  of_bytes_al "dd" + add_first: d whole, header first (D); x's done  *)
(*       array seeded: empty_at "xv" "xd" + flip (H1)                       *)
(*   203 flip "xd" back + join onto "xv": x whole, value VX (H2)            *)
(*   206 take_first "dd": the header cell d[0] apart, for the store and sub *)
(*                                                                           *)
(* Instructions: tools/bearssl/listings/linked/montymul_memset_sub.v        *)
(* (asm_to_ast.py --objdump), copied verbatim.  Regenerate, do not edit.     *)
(* ========================================================================= *)
From Katamaran Require Import RiscvPmp.CFGVer.Example.Prelude.
From Katamaran Require Import RiscvPmp.CFGVer.GenSegment.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamClose.
From Katamaran Require Import RiscvPmp.CFGVer.Example.InvLint.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaMemset.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaMontymul.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaMontymulOuter.
(* last: its t_end (p + (t_mw h << 2)) shadows RsaMemset's *)
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaSpikeSub.

Definition mmf_instrs : list AST :=
  [ RISCV_JAL (bv.of_Z 8) X1   (* jal	L_8	# 0x0: jal 0x8 <br_i31_montymul> *)
  ; RISCV_JAL (bv.of_Z 1068) X0   (* j	L_430	# 0x4: j 0x430 <_etext> *)
  ; ITYPE (bv.of_Z (-64)) X2 X2 RISCV_ADDI   (* addi	sp, sp, -64	# 0x8: addi sp, sp, -0x40 *)
  ; STORE (bv.of_Z 60) X1 X2 WORD   (* sw	ra, 60(sp)	# 0xc: sw ra, 0x3c(sp) *)
  ; STORE (bv.of_Z 56) S0 X2 WORD   (* sw	s0, 56(sp)	# 0x10: sw s0, 0x38(sp) *)
  ; STORE (bv.of_Z 52) S1 X2 WORD   (* sw	s1, 52(sp)	# 0x14: sw s1, 0x34(sp) *)
  ; STORE (bv.of_Z 48) S2 X2 WORD   (* sw	s2, 48(sp)	# 0x18: sw s2, 0x30(sp) *)
  ; STORE (bv.of_Z 44) S3 X2 WORD   (* sw	s3, 44(sp)	# 0x1c: sw s3, 0x2c(sp) *)
  ; STORE (bv.of_Z 40) S4 X2 WORD   (* sw	s4, 40(sp)	# 0x20: sw s4, 0x28(sp) *)
  ; STORE (bv.of_Z 36) S5 X2 WORD   (* sw	s5, 36(sp)	# 0x24: sw s5, 0x24(sp) *)
  ; STORE (bv.of_Z 32) S6 X2 WORD   (* sw	s6, 32(sp)	# 0x28: sw s6, 0x20(sp) *)
  ; STORE (bv.of_Z 28) S7 X2 WORD   (* sw	s7, 28(sp)	# 0x2c: sw s7, 0x1c(sp) *)
  ; STORE (bv.of_Z 24) S8 X2 WORD   (* sw	s8, 24(sp)	# 0x30: sw s8, 0x18(sp) *)
  ; STORE (bv.of_Z 20) S9 X2 WORD   (* sw	s9, 20(sp)	# 0x34: sw s9, 0x14(sp) *)
  ; STORE (bv.of_Z 16) S10 X2 WORD   (* sw	s10, 16(sp)	# 0x38: sw s10, 0x10(sp) *)
  ; STORE (bv.of_Z 12) S11 X2 WORD   (* sw	s11, 12(sp)	# 0x3c: sw s11, 0xc(sp) *)
  ; ITYPE (bv.of_Z 0) A3 S0 RISCV_ADDI   (* mv	s0, a3	# 0x40: mv s0, a3 *)
  ; LOAD (bv.of_Z 0) A3 A3 false WORD   (* lw	a3, 0(a3)	# 0x44: lw a3, 0x0(a3) *)
  ; ITYPE (bv.of_Z 0) A4 S2 RISCV_ADDI   (* mv	s2, a4	# 0x48: mv s2, a4 *)
  ; ITYPE (bv.of_Z 0) A2 S3 RISCV_ADDI   (* mv	s3, a2	# 0x4c: mv s3, a2 *)
  ; ITYPE (bv.of_Z 0) A1 S4 RISCV_ADDI   (* mv	s4, a1	# 0x50: mv s4, a1 *)
  ; ITYPE (bv.of_Z 0) A0 S1 RISCV_ADDI   (* mv	s1, a0	# 0x54: mv s1, a0 *)
  ; ITYPE (bv.of_Z 31) A3 A0 RISCV_ADDI   (* addi	a0, a3, 31	# 0x58: addi a0, a3, 0x1f *)
  ; SHIFTIOP (bv.of_Z 5) A0 S6 RISCV_SRLI   (* srli	s6, a0, 5	# 0x5c: srli s6, a0, 0x5 *)
  ; ITYPE (bv.of_Z 4) S1 S5 RISCV_ADDI   (* addi	s5, s1, 4	# 0x60: addi s5, s1, 0x4 *)
  ; STORE (bv.of_Z 0) A3 S1 WORD   (* sw	a3, 0(s1)	# 0x64: sw a3, 0x0(s1) *)
  ; SHIFTIOP (bv.of_Z 3) A0 A0 RISCV_SRLI   (* srli	a0, a0, 3	# 0x68: srli a0, a0, 0x3 *)
  ; ITYPE (bv.of_Z (-4)) A0 A2 RISCV_ANDI   (* andi	a2, a0, -4	# 0x6c: andi a2, a0, -0x4 *)
  ; ITYPE (bv.of_Z 0) S5 A0 RISCV_ADDI   (* mv	a0, s5	# 0x70: mv a0, s5 *)
  ; ITYPE (bv.of_Z 0) X0 A1 RISCV_ADDI   (* li	a1, 0	# 0x74: li a1, 0x0 *)
  ; RISCV_JAL (bv.of_Z 808) X1   (* jal	L_3a0	# 0x78: jal 0x3a0 <memset> *)
  ; STORE (bv.of_Z 4) S0 X2 WORD   (* sw	s0, 4(sp)	# 0x7c: sw s0, 0x4(sp) *)
  ; STORE (bv.of_Z 0) S1 X2 WORD   (* sw	s1, 0(sp)	# 0x80: sw s1, 0x0(sp) *)
  ; BTYPE (bv.of_Z 684) X0 S6 RISCV_BEQ   (* beqz	s6, L_330	# 0x84: beqz s6, 0x330 <.LBB0_10> *)
  ; ITYPE (bv.of_Z 0) X0 A0 RISCV_ADDI   (* li	a0, 0	# 0x88: li a0, 0x0 *)
  ; ITYPE (bv.of_Z 0) X0 S7 RISCV_ADDI   (* li	s7, 0	# 0x8c: li s7, 0x0 *)
  ; ITYPE (bv.of_Z (-4)) S6 A1 RISCV_ANDI   (* andi	a1, s6, -4	# 0x90: andi a1, s6, -0x4 *)
  ; ITYPE (bv.of_Z (-1)) X0 A2 RISCV_ADDI   (* li	a2, -1	# 0x94: li a2, -0x1 *)
  ; UTYPE (bv.of_Z 524288) A3 RISCV_LUI   (* lui	a3, 524288	# 0x98: lui a3, 0x80000 *)
  ; ITYPE (bv.of_Z (-1)) A3 A3 RISCV_ADDI   (* addi	a3, a3, -1	# 0x9c: addi a3, a3, -0x1 *)
  ; SHIFTIOP (bv.of_Z 2) S6 T2 RISCV_SLLI   (* slli	t2, s6, 2	# 0xa0: slli t2, s6, 0x2 *)
  ; RTYPE T2 S1 A4 RISCV_ADD   (* add	a4, s1, t2	# 0xa4: add a4, s1, t2 *)
  ; ITYPE (bv.of_Z 8) S0 A5 RISCV_ADDI   (* addi	a5, s0, 8	# 0xa8: addi a5, s0, 0x8 *)
  ; ITYPE (bv.of_Z 8) S3 A6 RISCV_ADDI   (* addi	a6, s3, 8	# 0xac: addi a6, s3, 0x8 *)
  ; ITYPE (bv.of_Z 8) S1 A7 RISCV_ADDI   (* addi	a7, s1, 8	# 0xb0: addi a7, s1, 0x8 *)
  ; ITYPE (bv.of_Z 4) S0 S0 RISCV_ADDI   (* addi	s0, s0, 4	# 0xb4: addi s0, s0, 0x4 *)
  ; STORE (bv.of_Z 8) S0 X2 WORD   (* sw	s0, 8(sp)	# 0xb8: sw s0, 0x8(sp) *)
  ; ITYPE (bv.of_Z 4) S3 T1 RISCV_ADDI   (* addi	t1, s3, 4	# 0xbc: addi t1, s3, 0x4 *)
  ; RTYPE T2 S5 T2 RISCV_ADD   (* add	t2, s5, t2	# 0xc0: add t2, s5, t2 *)
  ; RISCV_JAL (bv.of_Z 24) X0   (* j	L_dc	# 0xc4: j 0xdc <.LBB0_3> *)
  ; RTYPE S7 S10 S7 RISCV_ADD   (* add	s7, s10, s7	# 0xc8: add s7, s10, s7 *)
  ; RTYPE A3 S7 T0 RISCV_AND   (* and	t0, s7, a3	# 0xcc: and t0, s7, a3 *)
  ; STORE (bv.of_Z 0) T0 A4 WORD   (* sw	t0, 0(a4)	# 0xd0: sw t0, 0x0(a4) *)
  ; SHIFTIOP (bv.of_Z 31) S7 S7 RISCV_SRLI   (* srli	s7, s7, 31	# 0xd4: srli s7, s7, 0x1f *)
  ; BTYPE (bv.of_Z 604) S6 A0 RISCV_BEQ   (* beq	a0, s6, L_334	# 0xd8: beq a0, s6, 0x334 <.LBB0_11> *)
  ; ITYPE (bv.of_Z 1) A0 A0 RISCV_ADDI   (* addi	a0, a0, 1	# 0xdc: addi a0, a0, 0x1 *)
  ; SHIFTIOP (bv.of_Z 2) A0 T3 RISCV_SLLI   (* slli	t3, a0, 2	# 0xe0: slli t3, a0, 0x2 *)
  ; RTYPE T3 S4 T3 RISCV_ADD   (* add	t3, s4, t3	# 0xe4: add t3, s4, t3 *)
  ; LOAD (bv.of_Z 0) T3 T3 false WORD   (* lw	t3, 0(t3)	# 0xe8: lw t3, 0x0(t3) *)
  ; LOAD (bv.of_Z 4) S3 T4 false WORD   (* lw	t4, 4(s3)	# 0xec: lw t4, 0x4(s3) *)
  ; LOAD (bv.of_Z 0) S5 T5 false WORD   (* lw	t5, 0(s5)	# 0xf0: lw t5, 0x0(s5) *)
  ; MUL T4 T4 T3   (* mul	t4, t4, t3	# 0xf4: mul t4, t4, t3 *)
  ; RTYPE T5 T4 T4 RISCV_ADD   (* add	t4, t4, t5	# 0xf8: add t4, t4, t5 *)
  ; MUL T4 T4 S2   (* mul	t4, t4, s2	# 0xfc: mul t4, t4, s2 *)
  ; RTYPE A3 T4 T4 RISCV_AND   (* and	t4, t4, a3	# 0x100: and t4, t4, a3 *)
  ; BTYPE (bv.of_Z 416) X0 A1 RISCV_BEQ   (* beqz	a1, L_2a4	# 0x104: beqz a1, 0x2a4 <.LBB0_7> *)
  ; ITYPE (bv.of_Z 0) X0 T5 RISCV_ADDI   (* li	t5, 0	# 0x108: li t5, 0x0 *)
  ; ITYPE (bv.of_Z 0) X0 S10 RISCV_ADDI   (* li	s10, 0	# 0x10c: li s10, 0x0 *)
  ; ITYPE (bv.of_Z 0) A7 T6 RISCV_ADDI   (* mv	t6, a7	# 0x110: mv t6, a7 *)
  ; ITYPE (bv.of_Z 0) A6 S8 RISCV_ADDI   (* mv	s8, a6	# 0x114: mv s8, a6 *)
  ; ITYPE (bv.of_Z 0) A5 S9 RISCV_ADDI   (* mv	s9, a5	# 0x118: mv s9, a5 *)
  ; LOAD (bv.of_Z (-4)) S8 S11 false WORD   (* lw	s11, -4(s8)	# 0x11c: lw s11, -0x4(s8) *)
  ; LOAD (bv.of_Z (-4)) S9 X1 false WORD   (* lw	ra, -4(s9)	# 0x120: lw ra, -0x4(s9) *)
  ; LOAD (bv.of_Z (-4)) T6 S0 false WORD   (* lw	s0, -4(t6)	# 0x124: lw s0, -0x4(t6) *)
  ; MULHU S1 S11 T3   (* mulhu	s1, s11, t3	# 0x128: mulhu s1, s11, t3 *)
  ; MUL S11 S11 T3   (* mul	s11, s11, t3	# 0x12c: mul s11, s11, t3 *)
  ; MULHU T0 X1 T4   (* mulhu	t0, ra, t4	# 0x130: mulhu t0, ra, t4 *)
  ; MUL X1 X1 T4   (* mul	ra, ra, t4	# 0x134: mul ra, ra, t4 *)
  ; RTYPE S10 S0 S10 RISCV_ADD   (* add	s10, s0, s10	# 0x138: add s10, s0, s10 *)
  ; RTYPE S0 S10 S0 RISCV_SLTU   (* sltu	s0, s10, s0	# 0x13c: sltu s0, s10, s0 *)
  ; RTYPE S11 S10 S11 RISCV_ADD   (* add	s11, s10, s11	# 0x140: add s11, s10, s11 *)
  ; RTYPE S10 S11 S10 RISCV_SLTU   (* sltu	s10, s11, s10	# 0x144: sltu s10, s11, s10 *)
  ; RTYPE S1 S0 S0 RISCV_ADD   (* add	s0, s0, s1	# 0x148: add s0, s0, s1 *)
  ; RTYPE S10 S0 S0 RISCV_ADD   (* add	s0, s0, s10	# 0x14c: add s0, s0, s10 *)
  ; RTYPE X1 S11 X1 RISCV_ADD   (* add	ra, s11, ra	# 0x150: add ra, s11, ra *)
  ; RTYPE S11 X1 S1 RISCV_SLTU   (* sltu	s1, ra, s11	# 0x154: sltu s1, ra, s11 *)
  ; RTYPE T0 S0 T0 RISCV_ADD   (* add	t0, s0, t0	# 0x158: add t0, s0, t0 *)
  ; RTYPE S1 T0 T0 RISCV_ADD   (* add	t0, t0, s1	# 0x15c: add t0, t0, s1 *)
  ; SHIFTIOP (bv.of_Z 1) T0 T0 RISCV_SLLI   (* slli	t0, t0, 1	# 0x160: slli t0, t0, 0x1 *)
  ; RTYPE A3 X1 S0 RISCV_AND   (* and	s0, ra, a3	# 0x164: and s0, ra, a3 *)
  ; STORE (bv.of_Z (-8)) S0 T6 WORD   (* sw	s0, -8(t6)	# 0x168: sw s0, -0x8(t6) *)
  ; LOAD (bv.of_Z 0) S8 S0 false WORD   (* lw	s0, 0(s8)	# 0x16c: lw s0, 0x0(s8) *)
  ; SHIFTIOP (bv.of_Z 31) X1 S1 RISCV_SRLI   (* srli	s1, ra, 31	# 0x170: srli s1, ra, 0x1f *)
  ; RTYPE T0 S1 T0 RISCV_OR   (* or	t0, s1, t0	# 0x174: or t0, s1, t0 *)
  ; LOAD (bv.of_Z 0) T6 S1 false WORD   (* lw	s1, 0(t6)	# 0x178: lw s1, 0x0(t6) *)
  ; MULHU S10 S0 T3   (* mulhu	s10, s0, t3	# 0x17c: mulhu s10, s0, t3 *)
  ; LOAD (bv.of_Z 0) S9 S11 false WORD   (* lw	s11, 0(s9)	# 0x180: lw s11, 0x0(s9) *)
  ; MUL S0 S0 T3   (* mul	s0, s0, t3	# 0x184: mul s0, s0, t3 *)
  ; RTYPE S1 S0 S1 RISCV_ADD   (* add	s1, s0, s1	# 0x188: add s1, s0, s1 *)
  ; RTYPE S0 S1 S0 RISCV_SLTU   (* sltu	s0, s1, s0	# 0x18c: sltu s0, s1, s0 *)
  ; MULHU X1 S11 T4   (* mulhu	ra, s11, t4	# 0x190: mulhu ra, s11, t4 *)
  ; MUL S11 S11 T4   (* mul	s11, s11, t4	# 0x194: mul s11, s11, t4 *)
  ; RTYPE S11 S1 S11 RISCV_ADD   (* add	s11, s1, s11	# 0x198: add s11, s1, s11 *)
  ; RTYPE S1 S11 S1 RISCV_SLTU   (* sltu	s1, s11, s1	# 0x19c: sltu s1, s11, s1 *)
  ; RTYPE X1 S10 S10 RISCV_ADD   (* add	s10, s10, ra	# 0x1a0: add s10, s10, ra *)
  ; RTYPE S0 S10 S0 RISCV_ADD   (* add	s0, s10, s0	# 0x1a4: add s0, s10, s0 *)
  ; RTYPE S1 S0 S0 RISCV_ADD   (* add	s0, s0, s1	# 0x1a8: add s0, s0, s1 *)
  ; RTYPE A2 T0 T0 RISCV_AND   (* and	t0, t0, a2	# 0x1ac: and t0, t0, a2 *)
  ; RTYPE T0 S11 T0 RISCV_ADD   (* add	t0, s11, t0	# 0x1b0: add t0, s11, t0 *)
  ; RTYPE S11 T0 S1 RISCV_SLTU   (* sltu	s1, t0, s11	# 0x1b4: sltu s1, t0, s11 *)
  ; RTYPE S1 S0 S0 RISCV_ADD   (* add	s0, s0, s1	# 0x1b8: add s0, s0, s1 *)
  ; SHIFTIOP (bv.of_Z 31) T0 S1 RISCV_SRLI   (* srli	s1, t0, 31	# 0x1bc: srli s1, t0, 0x1f *)
  ; RTYPE A3 T0 T0 RISCV_AND   (* and	t0, t0, a3	# 0x1c0: and t0, t0, a3 *)
  ; STORE (bv.of_Z (-4)) T0 T6 WORD   (* sw	t0, -4(t6)	# 0x1c4: sw t0, -0x4(t6) *)
  ; LOAD (bv.of_Z 4) S8 T0 false WORD   (* lw	t0, 4(s8)	# 0x1c8: lw t0, 0x4(s8) *)
  ; SHIFTIOP (bv.of_Z 1) S0 S0 RISCV_SLLI   (* slli	s0, s0, 1	# 0x1cc: slli s0, s0, 0x1 *)
  ; RTYPE S0 S1 S0 RISCV_OR   (* or	s0, s1, s0	# 0x1d0: or s0, s1, s0 *)
  ; LOAD (bv.of_Z 4) T6 S1 false WORD   (* lw	s1, 4(t6)	# 0x1d4: lw s1, 0x4(t6) *)
  ; MULHU S10 T0 T3   (* mulhu	s10, t0, t3	# 0x1d8: mulhu s10, t0, t3 *)
  ; LOAD (bv.of_Z 4) S9 S11 false WORD   (* lw	s11, 4(s9)	# 0x1dc: lw s11, 0x4(s9) *)
  ; MUL T0 T0 T3   (* mul	t0, t0, t3	# 0x1e0: mul t0, t0, t3 *)
  ; RTYPE S1 T0 S1 RISCV_ADD   (* add	s1, t0, s1	# 0x1e4: add s1, t0, s1 *)
  ; RTYPE T0 S1 T0 RISCV_SLTU   (* sltu	t0, s1, t0	# 0x1e8: sltu t0, s1, t0 *)
  ; MULHU X1 S11 T4   (* mulhu	ra, s11, t4	# 0x1ec: mulhu ra, s11, t4 *)
  ; MUL S11 S11 T4   (* mul	s11, s11, t4	# 0x1f0: mul s11, s11, t4 *)
  ; RTYPE S11 S1 S11 RISCV_ADD   (* add	s11, s1, s11	# 0x1f4: add s11, s1, s11 *)
  ; RTYPE S1 S11 S1 RISCV_SLTU   (* sltu	s1, s11, s1	# 0x1f8: sltu s1, s11, s1 *)
  ; RTYPE X1 S10 S10 RISCV_ADD   (* add	s10, s10, ra	# 0x1fc: add s10, s10, ra *)
  ; RTYPE T0 S10 T0 RISCV_ADD   (* add	t0, s10, t0	# 0x200: add t0, s10, t0 *)
  ; RTYPE S1 T0 T0 RISCV_ADD   (* add	t0, t0, s1	# 0x204: add t0, t0, s1 *)
  ; RTYPE A2 S0 S0 RISCV_AND   (* and	s0, s0, a2	# 0x208: and s0, s0, a2 *)
  ; RTYPE S0 S11 S0 RISCV_ADD   (* add	s0, s11, s0	# 0x20c: add s0, s11, s0 *)
  ; RTYPE S11 S0 S1 RISCV_SLTU   (* sltu	s1, s0, s11	# 0x210: sltu s1, s0, s11 *)
  ; RTYPE S1 T0 T0 RISCV_ADD   (* add	t0, t0, s1	# 0x214: add t0, t0, s1 *)
  ; SHIFTIOP (bv.of_Z 31) S0 S1 RISCV_SRLI   (* srli	s1, s0, 31	# 0x218: srli s1, s0, 0x1f *)
  ; SHIFTIOP (bv.of_Z 1) T0 T0 RISCV_SLLI   (* slli	t0, t0, 1	# 0x21c: slli t0, t0, 0x1 *)
  ; RTYPE A3 S0 S0 RISCV_AND   (* and	s0, s0, a3	# 0x220: and s0, s0, a3 *)
  ; STORE (bv.of_Z 0) S0 T6 WORD   (* sw	s0, 0(t6)	# 0x224: sw s0, 0x0(t6) *)
  ; LOAD (bv.of_Z 8) S8 S0 false WORD   (* lw	s0, 8(s8)	# 0x228: lw s0, 0x8(s8) *)
  ; RTYPE T0 S1 T0 RISCV_OR   (* or	t0, s1, t0	# 0x22c: or t0, s1, t0 *)
  ; ITYPE (bv.of_Z 4) T5 T5 RISCV_ADDI   (* addi	t5, t5, 4	# 0x230: addi t5, t5, 0x4 *)
  ; LOAD (bv.of_Z 8) T6 S1 false WORD   (* lw	s1, 8(t6)	# 0x234: lw s1, 0x8(t6) *)
  ; MULHU S10 S0 T3   (* mulhu	s10, s0, t3	# 0x238: mulhu s10, s0, t3 *)
  ; LOAD (bv.of_Z 8) S9 S11 false WORD   (* lw	s11, 8(s9)	# 0x23c: lw s11, 0x8(s9) *)
  ; MUL S0 S0 T3   (* mul	s0, s0, t3	# 0x240: mul s0, s0, t3 *)
  ; RTYPE S1 S0 S1 RISCV_ADD   (* add	s1, s0, s1	# 0x244: add s1, s0, s1 *)
  ; RTYPE S0 S1 S0 RISCV_SLTU   (* sltu	s0, s1, s0	# 0x248: sltu s0, s1, s0 *)
  ; MULHU X1 S11 T4   (* mulhu	ra, s11, t4	# 0x24c: mulhu ra, s11, t4 *)
  ; MUL S11 S11 T4   (* mul	s11, s11, t4	# 0x250: mul s11, s11, t4 *)
  ; RTYPE S11 S1 S11 RISCV_ADD   (* add	s11, s1, s11	# 0x254: add s11, s1, s11 *)
  ; RTYPE S1 S11 S1 RISCV_SLTU   (* sltu	s1, s11, s1	# 0x258: sltu s1, s11, s1 *)
  ; RTYPE X1 S10 S10 RISCV_ADD   (* add	s10, s10, ra	# 0x25c: add s10, s10, ra *)
  ; RTYPE S0 S10 S0 RISCV_ADD   (* add	s0, s10, s0	# 0x260: add s0, s10, s0 *)
  ; RTYPE S1 S0 S0 RISCV_ADD   (* add	s0, s0, s1	# 0x264: add s0, s0, s1 *)
  ; RTYPE A2 T0 T0 RISCV_AND   (* and	t0, t0, a2	# 0x268: and t0, t0, a2 *)
  ; RTYPE T0 S11 T0 RISCV_ADD   (* add	t0, s11, t0	# 0x26c: add t0, s11, t0 *)
  ; RTYPE S11 T0 S1 RISCV_SLTU   (* sltu	s1, t0, s11	# 0x270: sltu s1, t0, s11 *)
  ; RTYPE S1 S0 S0 RISCV_ADD   (* add	s0, s0, s1	# 0x274: add s0, s0, s1 *)
  ; SHIFTIOP (bv.of_Z 31) T0 S1 RISCV_SRLI   (* srli	s1, t0, 31	# 0x278: srli s1, t0, 0x1f *)
  ; SHIFTIOP (bv.of_Z 1) S0 S0 RISCV_SLLI   (* slli	s0, s0, 1	# 0x27c: slli s0, s0, 0x1 *)
  ; RTYPE S0 S1 S10 RISCV_OR   (* or	s10, s1, s0	# 0x280: or s10, s1, s0 *)
  ; RTYPE A3 T0 T0 RISCV_AND   (* and	t0, t0, a3	# 0x284: and t0, t0, a3 *)
  ; STORE (bv.of_Z 4) T0 T6 WORD   (* sw	t0, 4(t6)	# 0x288: sw t0, 0x4(t6) *)
  ; ITYPE (bv.of_Z 16) S9 S9 RISCV_ADDI   (* addi	s9, s9, 16	# 0x28c: addi s9, s9, 0x10 *)
  ; ITYPE (bv.of_Z 16) S8 S8 RISCV_ADDI   (* addi	s8, s8, 16	# 0x290: addi s8, s8, 0x10 *)
  ; ITYPE (bv.of_Z 16) T6 T6 RISCV_ADDI   (* addi	t6, t6, 16	# 0x294: addi t6, t6, 0x10 *)
  ; BTYPE (bv.of_Z (-380)) A1 T5 RISCV_BLTU   (* bltu	t5, a1, L_11c	# 0x298: bltu t5, a1, 0x11c <.LBB0_5> *)
  ; BTYPE (bv.of_Z (-468)) S6 T5 RISCV_BGEU   (* bgeu	t5, s6, L_c8	# 0x29c: bgeu t5, s6, 0xc8 <.LBB0_2> *)
  ; RISCV_JAL (bv.of_Z 16) X0   (* j	L_2b0	# 0x2a0: j 0x2b0 <.LBB0_8> *)
  ; ITYPE (bv.of_Z 0) X0 S10 RISCV_ADDI   (* li	s10, 0	# 0x2a4: li s10, 0x0 *)
  ; ITYPE (bv.of_Z 0) X0 T5 RISCV_ADDI   (* li	t5, 0	# 0x2a8: li t5, 0x0 *)
  ; BTYPE (bv.of_Z (-484)) S6 X0 RISCV_BGEU   (* bgeu	zero, s6, L_c8	# 0x2ac: bgeu zero, s6, 0xc8 <.LBB0_2> *)
  ; SHIFTIOP (bv.of_Z 2) T5 S8 RISCV_SLLI   (* slli	s8, t5, 2	# 0x2b0: slli s8, t5, 0x2 *)
  ; RTYPE S8 S5 T5 RISCV_ADD   (* add	t5, s5, s8	# 0x2b4: add t5, s5, s8 *)
  ; LOAD (bv.of_Z 8) X2 T6 false WORD   (* lw	t6, 8(sp)	# 0x2b8: lw t6, 0x8(sp) *)
  ; RTYPE S8 T6 T6 RISCV_ADD   (* add	t6, t6, s8	# 0x2bc: add t6, t6, s8 *)
  ; RTYPE S8 T1 S8 RISCV_ADD   (* add	s8, t1, s8	# 0x2c0: add s8, t1, s8 *)
  ; LOAD (bv.of_Z 0) S8 T0 false WORD   (* lw	t0, 0(s8)	# 0x2c4: lw t0, 0x0(s8) *)
  ; LOAD (bv.of_Z 0) T6 S0 false WORD   (* lw	s0, 0(t6)	# 0x2c8: lw s0, 0x0(t6) *)
  ; LOAD (bv.of_Z 0) T5 S1 false WORD   (* lw	s1, 0(t5)	# 0x2cc: lw s1, 0x0(t5) *)
  ; MULHU S9 T0 T3   (* mulhu	s9, t0, t3	# 0x2d0: mulhu s9, t0, t3 *)
  ; MUL T0 T0 T3   (* mul	t0, t0, t3	# 0x2d4: mul t0, t0, t3 *)
  ; MULHU S11 S0 T4   (* mulhu	s11, s0, t4	# 0x2d8: mulhu s11, s0, t4 *)
  ; MUL S0 S0 T4   (* mul	s0, s0, t4	# 0x2dc: mul s0, s0, t4 *)
  ; RTYPE S10 S1 S10 RISCV_ADD   (* add	s10, s1, s10	# 0x2e0: add s10, s1, s10 *)
  ; RTYPE S1 S10 S1 RISCV_SLTU   (* sltu	s1, s10, s1	# 0x2e4: sltu s1, s10, s1 *)
  ; RTYPE T0 S10 T0 RISCV_ADD   (* add	t0, s10, t0	# 0x2e8: add t0, s10, t0 *)
  ; RTYPE S10 T0 S10 RISCV_SLTU   (* sltu	s10, t0, s10	# 0x2ec: sltu s10, t0, s10 *)
  ; RTYPE S9 S1 S1 RISCV_ADD   (* add	s1, s1, s9	# 0x2f0: add s1, s1, s9 *)
  ; RTYPE S10 S1 S1 RISCV_ADD   (* add	s1, s1, s10	# 0x2f4: add s1, s1, s10 *)
  ; RTYPE S0 T0 S0 RISCV_ADD   (* add	s0, t0, s0	# 0x2f8: add s0, t0, s0 *)
  ; RTYPE T0 S0 T0 RISCV_SLTU   (* sltu	t0, s0, t0	# 0x2fc: sltu t0, s0, t0 *)
  ; RTYPE S11 S1 S1 RISCV_ADD   (* add	s1, s1, s11	# 0x300: add s1, s1, s11 *)
  ; RTYPE T0 S1 T0 RISCV_ADD   (* add	t0, s1, t0	# 0x304: add t0, s1, t0 *)
  ; SHIFTIOP (bv.of_Z 1) T0 T0 RISCV_SLLI   (* slli	t0, t0, 1	# 0x308: slli t0, t0, 0x1 *)
  ; SHIFTIOP (bv.of_Z 31) S0 S1 RISCV_SRLI   (* srli	s1, s0, 31	# 0x30c: srli s1, s0, 0x1f *)
  ; RTYPE T0 S1 S10 RISCV_OR   (* or	s10, s1, t0	# 0x310: or s10, s1, t0 *)
  ; RTYPE A3 S0 S0 RISCV_AND   (* and	s0, s0, a3	# 0x314: and s0, s0, a3 *)
  ; STORE (bv.of_Z (-4)) S0 T5 WORD   (* sw	s0, -4(t5)	# 0x318: sw s0, -0x4(t5) *)
  ; ITYPE (bv.of_Z 4) T5 T5 RISCV_ADDI   (* addi	t5, t5, 4	# 0x31c: addi t5, t5, 0x4 *)
  ; ITYPE (bv.of_Z 4) T6 T6 RISCV_ADDI   (* addi	t6, t6, 4	# 0x320: addi t6, t6, 0x4 *)
  ; ITYPE (bv.of_Z 4) S8 S8 RISCV_ADDI   (* addi	s8, s8, 4	# 0x324: addi s8, s8, 0x4 *)
  ; BTYPE (bv.of_Z (-100)) T2 T5 RISCV_BNE   (* bne	t5, t2, L_2c4	# 0x328: bne t5, t2, 0x2c4 <.LBB0_9> *)
  ; RISCV_JAL (bv.of_Z (-612)) X0   (* j	L_c8	# 0x32c: j 0xc8 <.LBB0_2> *)
  ; ITYPE (bv.of_Z 0) X0 S7 RISCV_ADDI   (* li	s7, 0	# 0x330: li s7, 0x0 *)
  ; LOAD (bv.of_Z 4) X2 S0 false WORD   (* lw	s0, 4(sp)	# 0x334: lw s0, 0x4(sp) *)
  ; LOAD (bv.of_Z 0) S0 A0 false WORD   (* lw	a0, 0(s0)	# 0x338: lw a0, 0x0(s0) *)
  ; LOAD (bv.of_Z 0) X2 S1 false WORD   (* lw	s1, 0(sp)	# 0x33c: lw s1, 0x0(sp) *)
  ; STORE (bv.of_Z 0) A0 S1 WORD   (* sw	a0, 0(s1)	# 0x340: sw a0, 0x0(s1) *)
  ; ITYPE (bv.of_Z 0) S1 A0 RISCV_ADDI   (* mv	a0, s1	# 0x344: mv a0, s1 *)
  ; ITYPE (bv.of_Z 0) S0 A1 RISCV_ADDI   (* mv	a1, s0	# 0x348: mv a1, s0 *)
  ; ITYPE (bv.of_Z 0) X0 A2 RISCV_ADDI   (* li	a2, 0	# 0x34c: li a2, 0x0 *)
  ; RISCV_JAL (bv.of_Z 108) X1   (* jal	L_3bc	# 0x350: jal 0x3bc <br_i31_sub> *)
  ; ITYPE (bv.of_Z 1) A0 A0 RISCV_XORI   (* xori	a0, a0, 1	# 0x354: xori a0, a0, 0x1 *)
  ; RTYPE S7 A0 A2 RISCV_OR   (* or	a2, a0, s7	# 0x358: or a2, a0, s7 *)
  ; ITYPE (bv.of_Z 0) S1 A0 RISCV_ADDI   (* mv	a0, s1	# 0x35c: mv a0, s1 *)
  ; ITYPE (bv.of_Z 0) S0 A1 RISCV_ADDI   (* mv	a1, s0	# 0x360: mv a1, s0 *)
  ; LOAD (bv.of_Z 60) X2 X1 false WORD   (* lw	ra, 60(sp)	# 0x364: lw ra, 0x3c(sp) *)
  ; LOAD (bv.of_Z 56) X2 S0 false WORD   (* lw	s0, 56(sp)	# 0x368: lw s0, 0x38(sp) *)
  ; LOAD (bv.of_Z 52) X2 S1 false WORD   (* lw	s1, 52(sp)	# 0x36c: lw s1, 0x34(sp) *)
  ; LOAD (bv.of_Z 48) X2 S2 false WORD   (* lw	s2, 48(sp)	# 0x370: lw s2, 0x30(sp) *)
  ; LOAD (bv.of_Z 44) X2 S3 false WORD   (* lw	s3, 44(sp)	# 0x374: lw s3, 0x2c(sp) *)
  ; LOAD (bv.of_Z 40) X2 S4 false WORD   (* lw	s4, 40(sp)	# 0x378: lw s4, 0x28(sp) *)
  ; LOAD (bv.of_Z 36) X2 S5 false WORD   (* lw	s5, 36(sp)	# 0x37c: lw s5, 0x24(sp) *)
  ; LOAD (bv.of_Z 32) X2 S6 false WORD   (* lw	s6, 32(sp)	# 0x380: lw s6, 0x20(sp) *)
  ; LOAD (bv.of_Z 28) X2 S7 false WORD   (* lw	s7, 28(sp)	# 0x384: lw s7, 0x1c(sp) *)
  ; LOAD (bv.of_Z 24) X2 S8 false WORD   (* lw	s8, 24(sp)	# 0x388: lw s8, 0x18(sp) *)
  ; LOAD (bv.of_Z 20) X2 S9 false WORD   (* lw	s9, 20(sp)	# 0x38c: lw s9, 0x14(sp) *)
  ; LOAD (bv.of_Z 16) X2 S10 false WORD   (* lw	s10, 16(sp)	# 0x390: lw s10, 0x10(sp) *)
  ; LOAD (bv.of_Z 12) X2 S11 false WORD   (* lw	s11, 12(sp)	# 0x394: lw s11, 0xc(sp) *)
  ; ITYPE (bv.of_Z 64) X2 X2 RISCV_ADDI   (* addi	sp, sp, 64	# 0x398: addi sp, sp, 0x40 *)
  ; RISCV_JAL (bv.of_Z 32) X0   (* j	L_3bc	# 0x39c: j 0x3bc <br_i31_sub> *)
  ; ITYPE (bv.of_Z 0) A0 A3 RISCV_ADDI   (* mv	a3, a0	# 0x3a0: mv a3, a0 *)
  ; BTYPE (bv.of_Z 20) X0 A2 RISCV_BEQ   (* beqz	a2, L_3b8	# 0x3a4: beqz a2, 0x3b8 <.Ldone> *)
  ; STORE (bv.of_Z 0) A1 A3 BYTE   (* sb	a1, 0(a3)	# 0x3a8: sb a1, 0x0(a3) *)
  ; ITYPE (bv.of_Z (-1)) A2 A2 RISCV_ADDI   (* addi	a2, a2, -1	# 0x3ac: addi a2, a2, -0x1 *)
  ; ITYPE (bv.of_Z 1) A3 A3 RISCV_ADDI   (* addi	a3, a3, 1	# 0x3b0: addi a3, a3, 0x1 *)
  ; BTYPE (bv.of_Z (-12)) X0 A2 RISCV_BNE   (* bnez	a2, L_3a8	# 0x3b4: bnez a2, 0x3a8 <.Lset> *)
  ; RISCV_JALR (bv.of_Z 0) X1 X0   (* ret		# 0x3b8: ret *)
  ; LOAD (bv.of_Z 0) A0 A3 false WORD   (* lw	a3, 0(a0)	# 0x3bc: lw a3, 0x0(a0) *)
  ; ITYPE (bv.of_Z 63) A3 A4 RISCV_ADDI   (* addi	a4, a3, 63	# 0x3c0: addi a4, a3, 0x3f *)
  ; ITYPE (bv.of_Z 64) X0 A3 RISCV_ADDI   (* li	a3, 64	# 0x3c4: li a3, 0x40 *)
  ; BTYPE (bv.of_Z 96) A3 A4 RISCV_BLTU   (* bltu	a4, a3, L_428	# 0x3c8: bltu a4, a3, 0x428 <.LBB0_4> *)
  ; ITYPE (bv.of_Z 0) X0 A3 RISCV_ADDI   (* li	a3, 0	# 0x3cc: li a3, 0x0 *)
  ; SHIFTIOP (bv.of_Z 5) A4 A5 RISCV_SRLI   (* srli	a5, a4, 5	# 0x3d0: srli a5, a4, 0x5 *)
  ; RTYPE A2 X0 A2 RISCV_SUB   (* neg	a2, a2	# 0x3d4: neg a2, a2 *)
  ; ITYPE (bv.of_Z 4) A1 A4 RISCV_ADDI   (* addi	a4, a1, 4	# 0x3d8: addi a4, a1, 0x4 *)
  ; ITYPE (bv.of_Z 4) A0 A0 RISCV_ADDI   (* addi	a0, a0, 4	# 0x3dc: addi a0, a0, 0x4 *)
  ; SHIFTIOP (bv.of_Z 2) A5 A5 RISCV_SLLI   (* slli	a5, a5, 2	# 0x3e0: slli a5, a5, 0x2 *)
  ; RTYPE A5 A1 A1 RISCV_ADD   (* add	a1, a1, a5	# 0x3e4: add a1, a1, a5 *)
  ; LOAD (bv.of_Z 0) A0 A6 false WORD   (* lw	a6, 0(a0)	# 0x3e8: lw a6, 0x0(a0) *)
  ; LOAD (bv.of_Z 0) A4 A5 false WORD   (* lw	a5, 0(a4)	# 0x3ec: lw a5, 0x0(a4) *)
  ; RTYPE A3 A6 A3 RISCV_ADD   (* add	a3, a6, a3	# 0x3f0: add a3, a6, a3 *)
  ; RTYPE A5 A3 A5 RISCV_SUB   (* sub	a5, a3, a5	# 0x3f4: sub a5, a3, a5 *)
  ; SHIFTIOP (bv.of_Z 31) A5 A3 RISCV_SRAI   (* srai	a3, a5, 31	# 0x3f8: srai a3, a5, 0x1f *)
  ; SHIFTIOP (bv.of_Z 1) A5 A7 RISCV_SLLI   (* slli	a7, a5, 1	# 0x3fc: slli a7, a5, 0x1 *)
  ; SHIFTIOP (bv.of_Z 1) A7 A7 RISCV_SRLI   (* srli	a7, a7, 1	# 0x400: srli a7, a7, 0x1 *)
  ; RTYPE A6 A7 A7 RISCV_XOR   (* xor	a7, a7, a6	# 0x404: xor a7, a7, a6 *)
  ; RTYPE A2 A7 A7 RISCV_AND   (* and	a7, a7, a2	# 0x408: and a7, a7, a2 *)
  ; RTYPE A6 A7 A6 RISCV_XOR   (* xor	a6, a7, a6	# 0x40c: xor a6, a7, a6 *)
  ; STORE (bv.of_Z 0) A6 A0 WORD   (* sw	a6, 0(a0)	# 0x410: sw a6, 0x0(a0) *)
  ; ITYPE (bv.of_Z 4) A4 A4 RISCV_ADDI   (* addi	a4, a4, 4	# 0x414: addi a4, a4, 0x4 *)
  ; ITYPE (bv.of_Z 4) A0 A0 RISCV_ADDI   (* addi	a0, a0, 4	# 0x418: addi a0, a0, 0x4 *)
  ; BTYPE (bv.of_Z (-52)) A1 A4 RISCV_BNE   (* bne	a4, a1, L_3e8	# 0x41c: bne a4, a1, 0x3e8 <.LBB0_2> *)
  ; SHIFTIOP (bv.of_Z 31) A5 A0 RISCV_SRLI   (* srli	a0, a5, 31	# 0x420: srli a0, a5, 0x1f *)
  ; RISCV_JALR (bv.of_Z 0) X1 X0   (* ret		# 0x424: ret *)
  ; ITYPE (bv.of_Z 0) X0 A0 RISCV_ADDI   (* li	a0, 0	# 0x428: li a0, 0x0 *)
  ; RISCV_JALR (bv.of_Z 0) X1 X0   (* ret		# 0x42c: ret *)
  ].

(* br_i31_montymul and its two callees, as linked (byte offset 8 on) *)
Definition fn_instrs : list AST := List.skipn 2 mmf_instrs.

(* the blocks' code is the linked code at their indices *)
Example fn_slice_mmo : List.firstn (length mmo_instrs) (List.skipn 48 fn_instrs) = mmo_instrs
  := eq_refl.
Example fn_slice_mfs : List.firstn (length memset_instrs) (List.skipn 230 fn_instrs) = memset_instrs
  := eq_refl.
Example fn_slice_sub : List.skipn 237 fn_instrs = sub_instrs := eq_refl.

(* ------------------------------------------------------------------------ *)
(* 1. THE CONTRACT, ITS EXIT THE RETURN ADDRESS                              *)
(* ------------------------------------------------------------------------ *)
(* q: the code base; r: the return address; sp: the stack pointer on entry; *)
(* v0..v11: s0..s11 on entry; d, x, y, m: the pointer arguments (a0..a3);   *)
(* m0i: a4; h = m[0], the encoded bit length; d0, dv: d's old header and    *)
(* limbs (overwritten); VX, VY, VM: x's, y's, m's limbs (only read).        *)
Definition fnCtx : LCtx :=
  ["q"∷ty_xlenbits; "r"∷ty_xlenbits; "sp"∷ty_xlenbits;
   "v0"∷ty_xlenbits; "v1"∷ty_xlenbits; "v2"∷ty_xlenbits; "v3"∷ty_xlenbits;
   "v4"∷ty_xlenbits; "v5"∷ty_xlenbits; "v6"∷ty_xlenbits; "v7"∷ty_xlenbits;
   "v8"∷ty_xlenbits; "v9"∷ty_xlenbits; "v10"∷ty_xlenbits; "v11"∷ty_xlenbits;
   "d"∷ty_xlenbits; "x"∷ty_xlenbits; "y"∷ty_xlenbits; "m"∷ty_xlenbits;
   "m0i"∷ty_xlenbits; "h"∷ty_xlenbits; "d0"∷ty_xlenbits;
   "dv"∷clemv_ty 4; "VX"∷clemv_ty 4; "VY"∷clemv_ty 4; "VM"∷clemv_ty 4].

(* the frame: the 16 words below sp, any value (the generator's cell form) *)
Definition fn_frame {Σ} (sp : Term Σ ty_xlenbits) : Assertion Σ :=
  gen_data_at (sub_id Σ) (t_add sp (-64))
    [DCell Secret; DCell Secret; DCell Secret; DCell Secret;
     DCell Secret; DCell Secret; DCell Secret; DCell Secret;
     DCell Secret; DCell Secret; DCell Secret; DCell Secret;
     DCell Secret; DCell Secret; DCell Secret; DCell Secret] [env].

(* sp and the callee-saved registers, pinned (a notation: elaborated in each
   context, pre and post) *)
Local Notation fn_saved :=
  ( X2 ↦ᵣ term_var "sp" ∗ S0 ↦ᵣ term_var "v0" ∗ S1 ↦ᵣ term_var "v1" ∗ S2 ↦ᵣ term_var "v2"
    ∗ S3 ↦ᵣ term_var "v3" ∗ S4 ↦ᵣ term_var "v4" ∗ S5 ↦ᵣ term_var "v5" ∗ S6 ↦ᵣ term_var "v6"
    ∗ S7 ↦ᵣ term_var "v7" ∗ S8 ↦ᵣ term_var "v8" ∗ S9 ↦ᵣ term_var "v9"
    ∗ S10 ↦ᵣ term_var "v10" ∗ S11 ↦ᵣ term_var "v11" )%asn.

(* an operand's limbs, in br_i31_sub's spelling *)
Definition fn_limbs {Σ} (t : string) (p h : Term Σ ty_xlenbits) (v : Term Σ (clemv_ty 4))
    : Assertion Σ :=
  clem_arrv 4 4 t (t_off4 p) (t_limbs h) (t_end p h) v.

(* the scratch montymul's body and the callees overwrite *)
Definition fn_regs : list reg_spec_rel :=
  [ (A5, Secret); (A6, Secret); (A7, Secret)
  ; (T0, Secret); (T1, Secret); (T2, Secret); (T3, Secret); (T4, Secret); (T5, Secret); (T6, Secret) ].

Definition fn_pre : Assertion (fnCtx ▻ "a"∷ty_xlenbits) :=
  ( X1 ↦ᵣ term_var "r"
    ∗ fn_saved ∗ secLeakvar "sp" ∗ fn_frame (term_var "sp")
    ∗ A0 ↦ᵣ term_var "d" ∗ secLeakvar "d"
    ∗ A1 ↦ᵣ term_var "x" ∗ secLeakvar "x"
    ∗ A2 ↦ᵣ term_var "y" ∗ secLeakvar "y"
    ∗ A3 ↦ᵣ term_var "m" ∗ secLeakvar "m"
    ∗ A4 ↦ᵣ term_var "m0i"
    ∗ term_var "d" ↦ₘ term_var "d0" ∗ asn_in_range_at (term_var "d")
    ∗ fn_limbs "dd" (term_var "d") (term_var "h") (term_var "dv")
    ∗ fn_limbs "xv" (term_var "x") (term_var "h") (term_var "VX")
    ∗ fn_limbs "yv" (term_var "y") (term_var "h") (term_var "VY")
    (* m[0] is read through the bare pointer (index 15, and again at 204):
       a raw word access needs its range, as d's header store does *)
    ∗ term_var "m" ↦ₘ term_var "h" ∗ asn_in_range_at (term_var "m")
    ∗ fn_limbs "mv" (term_var "m") (term_var "h") (term_var "VM")
    ∗ secLeakvar "h"
    (* 0 < h < 2^16: at least one limb, and nothing wraps *)
    ∗ asn.formula (formula_relop bop.bvult (term_val ty_xlenbits bv.zero) (term_var "h"))
    ∗ asn.formula (formula_relop bop.bvult (term_var "h") (term_val ty_xlenbits (bv.of_N 65536))) )%asn.

(* d: header h and SOME limbs (br_i31_sub's out shape); x, y, m with their
   own values; sp, s0..s11, ra restored; the frame and the scratch any value *)
Definition fn_post : Assertion (fnCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( X1 ↦ᵣ term_var "r"
    ∗ fn_saved ∗ fn_frame (term_var "sp")
    ∗ sub_mem_out "dd" "mv" (term_var "d") (term_var "m") (term_var "h") (term_var "VM")
    ∗ fn_limbs "xv" (term_var "x") (term_var "h") (term_var "VX")
    ∗ fn_limbs "yv" (term_var "y") (term_var "h") (term_var "VY")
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

Definition fnSpec : SegSpec fnCtx [ctx] :=
  MkSegSpec "q" (ExitRet "r") fn_instrs 120 fn_regs fn_pre fn_post.
Definition fnRec : @CFGVerifierContract fnCtx := ss_contract fnSpec.
Definition fnBlk : BlkAnnot := ss_blk fnSpec.

Example fn_lint : (unbare_exists fn_pre, unbare_exists fn_post) = ([], []) := eq_refl.

(* ------------------------------------------------------------------------ *)
(* 2. GHOSTS AND BLOCKS                                                      *)
(* ------------------------------------------------------------------------ *)
Definition fn_ghosts (i : nat) : list Annot :=
  if Nat.eqb i 28 then [ cl (clem_arrv_to_bytes "dd") ]
  else if Nat.eqb i 29 then
    [ cl (clem_arrv_of_bytes_al "dd"); cl (clem_arrv_add_first 4 4 "dd")
    ; cl (clem_arrv_empty_at 4 4 "xv" "xd"); cl (clem_arrv_flip 4 4 "xd") ]
  else if Nat.eqb i 203 then
    [ cl (clem_arrv_flip 4 (-4) "xd"); cl (clem_arrv_join 4 4 "xd" "xv" "xv") ]
  else if Nat.eqb i 206 then [ cl (clem_arrv_take_first 4 4 "dd") ]
  else nil.

Definition fn_block (i : nat) : option BlkAnnot :=
  if Nat.eqb i 48 then Some mmoBlk
  else if Nat.eqb i 53 then Some mmbBlk
  else if Nat.eqb i 230 then Some (mfsBlk "dd")
  else if Nat.eqb i 237 then Some (subBlk "dd" "mv")
  else None.

Definition fn_annot_g (gs : nat -> list Annot) : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before := gs i ; ai_instr := ins ; ai_ghost_after := nil
               ; ai_block := fn_block i |})
    (List.combine (List.seq 0 (length fn_instrs)) fn_instrs).
Definition fn_annot : list AnnotInstr := fn_annot_g fn_ghosts.

(* solve_mb_vc 422 s, the file 10.5 min wall, 10.6 GB peak (2026-11-16).
   No `Fail` controls here: each costs a full run.  The one observed: without
   asn_in_range_at m in fn_pre the VC fails at exactly one leaf,
   0 <= maxAddr - (4 + unsigned m), the load at index 15 (ZZMontymulFnDbg.v,
   mb_search with a printing leaf arm).  The ghost steps have their own
   controls in ZZMontymulFnEqs.v. *)
Lemma valid_fn : cfg_vc_loop (selfBlk fnRec) fn_annot.
Proof. Time solve_mb_vc. Qed.
