(* ========================================================================= *)
(* Example/Rsa/RsaTmont.v -- PLAN-rsa.md Phase 4e: br_i31_to_monty          *)
(* (src/int/i31_tmont.c; the hardened and the unmodified builds are byte    *)
(* identical).  LIGHT, VCs only.                                             *)
(*                                                                           *)
(*    0:  jal ra, br_i31_to_monty       the harness: call once,              *)
(*    4:  j   _etext                    then leave                           *)
(*    8:  br_i31_to_monty               linked with its callee:              *)
(*  100:  br_i31_muladd_small and ITS callees (function index 23): the      *)
(*        rest is RsaMuladd.ms_instrs word for word (tm_slice_muladd)        *)
(*                                                                           *)
(* Function indices (byte offset - 8) / 4:                                   *)
(*   0..10   frame (16 bytes), saves ra, s0..s2; s0 = m; s2 = (m[0]+31)>>5; *)
(*           beqz s2 -> 17 (infeasible, 0 < h); s1 = x                      *)
(*   11..16  THE LOOP, a do-while: muladd_small(x, 0, m); s2--; bnez s2 -> 11*)
(*   17..22  restores, ret                                                   *)
(*                                                                           *)
(* Two VCs: the loop (a self-calling loop block, muladd_small a BLOCK at    *)
(* its loop index 12 = function index 23) and the function (the loop a      *)
(* block at 11).  The loop's code runs to the END of the listing, because   *)
(* muladd_small's code must be inside it.  No ghosts.                        *)
(*                                                                           *)
(* Instructions: tools/bearssl/listings/linked/to_monty_linked.v (hardened  *)
(* i31_tmont.s + i31_muladd.s + i32_div32.s + memmove_picolibc.s +          *)
(* i31_add.s + i31_sub.s + spike/harness_tmont.s, `ld.lld --relax           *)
(* -Ttext=0`, `llvm-objdump-18 -d --no-show-raw-insn`, `asm_to_ast.py       *)
(* --objdump --tables-aliases --name tmm`), copied verbatim.  Regenerate,   *)
(* do not edit.                                                              *)
(* ========================================================================= *)
From Katamaran Require Import RiscvPmp.CFGVer.Example.Prelude.
From Katamaran Require Import RiscvPmp.CFGVer.GenSegment.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamClose.
From Katamaran Require Import RiscvPmp.CFGVer.Example.InvLint.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaSpikeSub.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaMuladd.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaMuladdFn.

Definition tmm_instrs : list AST :=
  [ RISCV_JAL (bv.of_Z 8) X1   (* jal	L_8	# 0x0: jal 0x8 <br_i31_to_monty> *)
  ; RISCV_JAL (bv.of_Z 1268) X0   (* j	L_4f8	# 0x4: j 0x4f8 <_etext> *)
  ; ITYPE (bv.of_Z (-16)) X2 X2 RISCV_ADDI   (* addi	sp, sp, -16	# 0x8: addi sp, sp, -0x10 *)
  ; STORE (bv.of_Z 12) X1 X2 WORD   (* sw	ra, 12(sp)	# 0xc: sw ra, 0xc(sp) *)
  ; STORE (bv.of_Z 8) S0 X2 WORD   (* sw	s0, 8(sp)	# 0x10: sw s0, 0x8(sp) *)
  ; STORE (bv.of_Z 4) S1 X2 WORD   (* sw	s1, 4(sp)	# 0x14: sw s1, 0x4(sp) *)
  ; STORE (bv.of_Z 0) S2 X2 WORD   (* sw	s2, 0(sp)	# 0x18: sw s2, 0x0(sp) *)
  ; ITYPE (bv.of_Z 0) A1 S0 RISCV_ADDI   (* mv	s0, a1	# 0x1c: mv s0, a1 *)
  ; LOAD (bv.of_Z 0) A1 A1 false WORD   (* lw	a1, 0(a1)	# 0x20: lw a1, 0x0(a1) *)
  ; ITYPE (bv.of_Z 31) A1 A1 RISCV_ADDI   (* addi	a1, a1, 31	# 0x24: addi a1, a1, 0x1f *)
  ; SHIFTIOP (bv.of_Z 5) A1 S2 RISCV_SRLI   (* srli	s2, a1, 5	# 0x28: srli s2, a1, 0x5 *)
  ; BTYPE (bv.of_Z 32) X0 S2 RISCV_BEQ   (* beqz	s2, L_4c	# 0x2c: beqz s2, 0x4c <.LBB0_3> *)
  ; ITYPE (bv.of_Z 0) A0 S1 RISCV_ADDI   (* mv	s1, a0	# 0x30: mv s1, a0 *)
  ; ITYPE (bv.of_Z 0) S1 A0 RISCV_ADDI   (* mv	a0, s1	# 0x34: mv a0, s1 *)
  ; ITYPE (bv.of_Z 0) X0 A1 RISCV_ADDI   (* li	a1, 0	# 0x38: li a1, 0x0 *)
  ; ITYPE (bv.of_Z 0) S0 A2 RISCV_ADDI   (* mv	a2, s0	# 0x3c: mv a2, s0 *)
  ; RISCV_JAL (bv.of_Z 36) X1   (* jal	L_64	# 0x40: jal 0x64 <br_i31_muladd_small> *)
  ; ITYPE (bv.of_Z (-1)) S2 S2 RISCV_ADDI   (* addi	s2, s2, -1	# 0x44: addi s2, s2, -0x1 *)
  ; BTYPE (bv.of_Z (-20)) X0 S2 RISCV_BNE   (* bnez	s2, L_34	# 0x48: bnez s2, 0x34 <.LBB0_2> *)
  ; LOAD (bv.of_Z 12) X2 X1 false WORD   (* lw	ra, 12(sp)	# 0x4c: lw ra, 0xc(sp) *)
  ; LOAD (bv.of_Z 8) X2 S0 false WORD   (* lw	s0, 8(sp)	# 0x50: lw s0, 0x8(sp) *)
  ; LOAD (bv.of_Z 4) X2 S1 false WORD   (* lw	s1, 4(sp)	# 0x54: lw s1, 0x4(sp) *)
  ; LOAD (bv.of_Z 0) X2 S2 false WORD   (* lw	s2, 0(sp)	# 0x58: lw s2, 0x0(sp) *)
  ; ITYPE (bv.of_Z 16) X2 X2 RISCV_ADDI   (* addi	sp, sp, 16	# 0x5c: addi sp, sp, 0x10 *)
  ; RISCV_JALR (bv.of_Z 0) X1 X0   (* ret		# 0x60: ret *)
  ; ITYPE (bv.of_Z (-80)) X2 X2 RISCV_ADDI   (* addi	sp, sp, -80	# 0x64: addi sp, sp, -0x50 *)
  ; STORE (bv.of_Z 76) X1 X2 WORD   (* sw	ra, 76(sp)	# 0x68: sw ra, 0x4c(sp) *)
  ; STORE (bv.of_Z 72) S0 X2 WORD   (* sw	s0, 72(sp)	# 0x6c: sw s0, 0x48(sp) *)
  ; STORE (bv.of_Z 68) S1 X2 WORD   (* sw	s1, 68(sp)	# 0x70: sw s1, 0x44(sp) *)
  ; STORE (bv.of_Z 64) S2 X2 WORD   (* sw	s2, 64(sp)	# 0x74: sw s2, 0x40(sp) *)
  ; STORE (bv.of_Z 60) S3 X2 WORD   (* sw	s3, 60(sp)	# 0x78: sw s3, 0x3c(sp) *)
  ; STORE (bv.of_Z 56) S4 X2 WORD   (* sw	s4, 56(sp)	# 0x7c: sw s4, 0x38(sp) *)
  ; STORE (bv.of_Z 52) S5 X2 WORD   (* sw	s5, 52(sp)	# 0x80: sw s5, 0x34(sp) *)
  ; STORE (bv.of_Z 48) S6 X2 WORD   (* sw	s6, 48(sp)	# 0x84: sw s6, 0x30(sp) *)
  ; STORE (bv.of_Z 44) S7 X2 WORD   (* sw	s7, 44(sp)	# 0x88: sw s7, 0x2c(sp) *)
  ; STORE (bv.of_Z 40) S8 X2 WORD   (* sw	s8, 40(sp)	# 0x8c: sw s8, 0x28(sp) *)
  ; STORE (bv.of_Z 36) S9 X2 WORD   (* sw	s9, 36(sp)	# 0x90: sw s9, 0x24(sp) *)
  ; STORE (bv.of_Z 32) S10 X2 WORD   (* sw	s10, 32(sp)	# 0x94: sw s10, 0x20(sp) *)
  ; STORE (bv.of_Z 28) S11 X2 WORD   (* sw	s11, 28(sp)	# 0x98: sw s11, 0x1c(sp) *)
  ; ITYPE (bv.of_Z 0) A2 S1 RISCV_ADDI   (* mv	s1, a2	# 0x9c: mv s1, a2 *)
  ; LOAD (bv.of_Z 0) A2 A2 false WORD   (* lw	a2, 0(a2)	# 0xa0: lw a2, 0x0(a2) *)
  ; BTYPE (bv.of_Z 560) X0 A2 RISCV_BEQ   (* beqz	a2, L_2d4	# 0xa4: beqz a2, 0x2d4 <.LBB0_11> *)
  ; ITYPE (bv.of_Z 0) A0 S0 RISCV_ADDI   (* mv	s0, a0	# 0xa8: mv s0, a0 *)
  ; ITYPE (bv.of_Z 31) X0 A0 RISCV_ADDI   (* li	a0, 31	# 0xac: li a0, 0x1f *)
  ; BTYPE (bv.of_Z 44) A2 A0 RISCV_BLTU   (* bltu	a0, a2, L_dc	# 0xb0: bltu a0, a2, 0xdc <.LBB0_3> *)
  ; LOAD (bv.of_Z 4) S0 A3 false WORD   (* lw	a3, 4(s0)	# 0xb4: lw a3, 0x4(s0) *)
  ; LOAD (bv.of_Z 4) S1 A2 false WORD   (* lw	a2, 4(s1)	# 0xb8: lw a2, 0x4(s1) *)
  ; SHIFTIOP (bv.of_Z 1) A3 A0 RISCV_SRLI   (* srli	a0, a3, 1	# 0xbc: srli a0, a3, 0x1 *)
  ; SHIFTIOP (bv.of_Z 31) A3 A3 RISCV_SLLI   (* slli	a3, a3, 31	# 0xc0: slli a3, a3, 0x1f *)
  ; RTYPE A1 A3 A1 RISCV_OR   (* or	a1, a3, a1	# 0xc4: or a1, a3, a1 *)
  ; ITYPE (bv.of_Z 20) X2 A3 RISCV_ADDI   (* addi	a3, sp, 20	# 0xc8: addi a3, sp, 0x14 *)
  ; RISCV_JAL (bv.of_Z 580) X1   (* jal	L_310	# 0xcc: jal 0x310 <br_divrem> *)
  ; LOAD (bv.of_Z 20) X2 A0 false WORD   (* lw	a0, 20(sp)	# 0xd0: lw a0, 0x14(sp) *)
  ; STORE (bv.of_Z 4) A0 S0 WORD   (* sw	a0, 4(s0)	# 0xd4: sw a0, 0x4(s0) *)
  ; RISCV_JAL (bv.of_Z 508) X0   (* j	L_2d4	# 0xd8: j 0x2d4 <.LBB0_11> *)
  ; ITYPE (bv.of_Z 0) A1 S9 RISCV_ADDI   (* mv	s9, a1	# 0xdc: mv s9, a1 *)
  ; UTYPE (bv.of_Z 524288) S5 RISCV_LUI   (* lui	s5, 524288	# 0xe0: lui s5, 0x80000 *)
  ; ITYPE (bv.of_Z 31) A2 S4 RISCV_ADDI   (* addi	s4, a2, 31	# 0xe4: addi s4, a2, 0x1f *)
  ; SHIFTIOP (bv.of_Z 5) S4 S6 RISCV_SRLI   (* srli	s6, s4, 5	# 0xe8: srli s6, s4, 0x5 *)
  ; SHIFTIOP (bv.of_Z 2) S6 S6 RISCV_SLLI   (* slli	s6, s6, 2	# 0xec: slli s6, s6, 0x2 *)
  ; RTYPE S6 S0 S11 RISCV_ADD   (* add	s11, s0, s6	# 0xf0: add s11, s0, s6 *)
  ; LOAD (bv.of_Z 0) S11 S8 false WORD   (* lw	s8, 0(s11)	# 0xf4: lw s8, 0x0(s11) *)
  ; ITYPE (bv.of_Z (-1)) S5 S5 RISCV_ADDI   (* addi	s5, s5, -1	# 0xf8: addi s5, s5, -0x1 *)
  ; ITYPE (bv.of_Z 31) A2 S10 RISCV_ANDI   (* andi	s10, a2, 31	# 0xfc: andi s10, a2, 0x1f *)
  ; ITYPE (bv.of_Z 4) S0 S2 RISCV_ADDI   (* addi	s2, s0, 4	# 0x100: addi s2, s0, 0x4 *)
  ; STORE (bv.of_Z 16) S8 X2 WORD   (* sw	s8, 16(sp)	# 0x104: sw s8, 0x10(sp) *)
  ; BTYPE (bv.of_Z 124) X0 S10 RISCV_BEQ   (* beqz	s10, L_184	# 0x108: beqz s10, 0x184 <.LBB0_5> *)
  ; ITYPE (bv.of_Z (-4)) S6 S3 RISCV_ADDI   (* addi	s3, s6, -4	# 0x10c: addi s3, s6, -0x4 *)
  ; RTYPE S3 S0 S7 RISCV_ADD   (* add	s7, s0, s3	# 0x110: add s7, s0, s3 *)
  ; LOAD (bv.of_Z 0) S7 A0 false WORD   (* lw	a0, 0(s7)	# 0x114: lw a0, 0x0(s7) *)
  ; STORE (bv.of_Z 12) S4 X2 WORD   (* sw	s4, 12(sp)	# 0x118: sw s4, 0xc(sp) *)
  ; ITYPE (bv.of_Z 31) S10 S4 RISCV_XORI   (* xori	s4, s10, 31	# 0x11c: xori s4, s10, 0x1f *)
  ; RTYPE S4 S8 A1 RISCV_SLL   (* sll	a1, s8, s4	# 0x120: sll a1, s8, s4 *)
  ; RTYPE S10 A0 A0 RISCV_SRL   (* srl	a0, a0, s10	# 0x124: srl a0, a0, s10 *)
  ; RTYPE S5 A1 A1 RISCV_AND   (* and	a1, a1, s5	# 0x128: and a1, a1, s5 *)
  ; RTYPE A1 A0 S8 RISCV_OR   (* or	s8, a0, a1	# 0x12c: or s8, a0, a1 *)
  ; ITYPE (bv.of_Z 8) S0 A0 RISCV_ADDI   (* addi	a0, s0, 8	# 0x130: addi a0, s0, 0x8 *)
  ; ITYPE (bv.of_Z 0) S2 A1 RISCV_ADDI   (* mv	a1, s2	# 0x134: mv a1, s2 *)
  ; ITYPE (bv.of_Z 0) S3 A2 RISCV_ADDI   (* mv	a2, s3	# 0x138: mv a2, s3 *)
  ; RISCV_JAL (bv.of_Z 668) X1   (* jal	L_3d8	# 0x13c: jal 0x3d8 <memmove> *)
  ; STORE (bv.of_Z 4) S9 S0 WORD   (* sw	s9, 4(s0)	# 0x140: sw s9, 0x4(s0) *)
  ; LOAD (bv.of_Z 0) S11 A0 false WORD   (* lw	a0, 0(s11)	# 0x144: lw a0, 0x0(s11) *)
  ; LOAD (bv.of_Z 0) S7 A1 false WORD   (* lw	a1, 0(s7)	# 0x148: lw a1, 0x0(s7) *)
  ; RTYPE S4 A0 A0 RISCV_SLL   (* sll	a0, a0, s4	# 0x14c: sll a0, a0, s4 *)
  ; RTYPE S10 A1 A1 RISCV_SRL   (* srl	a1, a1, s10	# 0x150: srl a1, a1, s10 *)
  ; RTYPE S6 S1 A2 RISCV_ADD   (* add	a2, s1, s6	# 0x154: add a2, s1, s6 *)
  ; LOAD (bv.of_Z 0) A2 A2 false WORD   (* lw	a2, 0(a2)	# 0x158: lw a2, 0x0(a2) *)
  ; RTYPE S3 S1 S3 RISCV_ADD   (* add	s3, s1, s3	# 0x15c: add s3, s1, s3 *)
  ; LOAD (bv.of_Z 0) S3 A3 false WORD   (* lw	a3, 0(s3)	# 0x160: lw a3, 0x0(s3) *)
  ; RTYPE S5 A0 A0 RISCV_AND   (* and	a0, a0, s5	# 0x164: and a0, a0, s5 *)
  ; RTYPE A1 A0 A1 RISCV_OR   (* or	a1, a0, a1	# 0x168: or a1, a0, a1 *)
  ; RTYPE S4 A2 A0 RISCV_SLL   (* sll	a0, a2, s4	# 0x16c: sll a0, a2, s4 *)
  ; LOAD (bv.of_Z 12) X2 S4 false WORD   (* lw	s4, 12(sp)	# 0x170: lw s4, 0xc(sp) *)
  ; RTYPE S10 A3 A2 RISCV_SRL   (* srl	a2, a3, s10	# 0x174: srl a2, a3, s10 *)
  ; RTYPE S5 A0 A0 RISCV_AND   (* and	a0, a0, s5	# 0x178: and a0, a0, s5 *)
  ; RTYPE A2 A0 S3 RISCV_OR   (* or	s3, a0, a2	# 0x17c: or s3, a0, a2 *)
  ; RISCV_JAL (bv.of_Z 36) X0   (* j	L_1a4	# 0x180: j 0x1a4 <.LBB0_6> *)
  ; ITYPE (bv.of_Z 8) S0 A0 RISCV_ADDI   (* addi	a0, s0, 8	# 0x184: addi a0, s0, 0x8 *)
  ; ITYPE (bv.of_Z 4) S0 A1 RISCV_ADDI   (* addi	a1, s0, 4	# 0x188: addi a1, s0, 0x4 *)
  ; ITYPE (bv.of_Z (-4)) S6 A2 RISCV_ADDI   (* addi	a2, s6, -4	# 0x18c: addi a2, s6, -0x4 *)
  ; RISCV_JAL (bv.of_Z 584) X1   (* jal	L_3d8	# 0x190: jal 0x3d8 <memmove> *)
  ; STORE (bv.of_Z 4) S9 S0 WORD   (* sw	s9, 4(s0)	# 0x194: sw s9, 0x4(s0) *)
  ; LOAD (bv.of_Z 0) S11 A1 false WORD   (* lw	a1, 0(s11)	# 0x198: lw a1, 0x0(s11) *)
  ; RTYPE S6 S1 A0 RISCV_ADD   (* add	a0, s1, s6	# 0x19c: add a0, s1, s6 *)
  ; LOAD (bv.of_Z 0) A0 S3 false WORD   (* lw	s3, 0(a0)	# 0x1a0: lw s3, 0x0(a0) *)
  ; SHIFTIOP (bv.of_Z 1) S8 A0 RISCV_SRLI   (* srli	a0, s8, 1	# 0x1a4: srli a0, s8, 0x1 *)
  ; SHIFTIOP (bv.of_Z 31) S8 A2 RISCV_SLLI   (* slli	a2, s8, 31	# 0x1a8: slli a2, s8, 0x1f *)
  ; RTYPE A1 A2 A1 RISCV_OR   (* or	a1, a2, a1	# 0x1ac: or a1, a2, a1 *)
  ; ITYPE (bv.of_Z 24) X2 A3 RISCV_ADDI   (* addi	a3, sp, 24	# 0x1b0: addi a3, sp, 0x18 *)
  ; ITYPE (bv.of_Z 0) S3 A2 RISCV_ADDI   (* mv	a2, s3	# 0x1b4: mv a2, s3 *)
  ; RISCV_JAL (bv.of_Z 344) X1   (* jal	L_310	# 0x1b8: jal 0x310 <br_divrem> *)
  ; ITYPE (bv.of_Z 32) X0 A1 RISCV_ADDI   (* li	a1, 32	# 0x1bc: li a1, 0x20 *)
  ; BTYPE (bv.of_Z 16) A1 S4 RISCV_BGEU   (* bgeu	s4, a1, L_1d0	# 0x1c0: bgeu s4, a1, 0x1d0 <.LBB0_8> *)
  ; ITYPE (bv.of_Z 0) X0 A1 RISCV_ADDI   (* li	a1, 0	# 0x1c4: li a1, 0x0 *)
  ; ITYPE (bv.of_Z 1) X0 A0 RISCV_ADDI   (* li	a0, 1	# 0x1c8: li a0, 0x1 *)
  ; RISCV_JAL (bv.of_Z 176) X0   (* j	L_27c	# 0x1cc: j 0x27c <.LBB0_10> *)
  ; ITYPE (bv.of_Z 0) X0 A1 RISCV_ADDI   (* li	a1, 0	# 0x1d0: li a1, 0x0 *)
  ; RTYPE S3 S8 A2 RISCV_XOR   (* xor	a2, s8, s3	# 0x1d4: xor a2, s8, s3 *)
  ; ITYPE (bv.of_Z 1) A2 A2 RISCV_SLTIU   (* seqz	a2, a2	# 0x1d8: seqz a2, a2 *)
  ; ITYPE (bv.of_Z 1) A0 A3 RISCV_SLTIU   (* seqz	a3, a0	# 0x1dc: seqz a3, a0 *)
  ; ITYPE (bv.of_Z (-1)) A3 A3 RISCV_ADDI   (* addi	a3, a3, -1	# 0x1e0: addi a3, a3, -0x1 *)
  ; ITYPE (bv.of_Z (-1)) A0 A0 RISCV_ADDI   (* addi	a0, a0, -1	# 0x1e4: addi a0, a0, -0x1 *)
  ; RTYPE A0 A3 A0 RISCV_AND   (* and	a0, a3, a0	# 0x1e8: and a0, a3, a0 *)
  ; RTYPE S5 A0 A3 RISCV_XOR   (* xor	a3, a0, s5	# 0x1ec: xor a3, a0, s5 *)
  ; RTYPE A2 X0 A2 RISCV_SUB   (* neg	a2, a2	# 0x1f0: neg a2, a2 *)
  ; RTYPE A2 A3 A2 RISCV_AND   (* and	a2, a3, a2	# 0x1f4: and a2, a3, a2 *)
  ; RTYPE A0 A2 A2 RISCV_XOR   (* xor	a2, a2, a0	# 0x1f8: xor a2, a2, a0 *)
  ; ITYPE (bv.of_Z 4) S1 A3 RISCV_ADDI   (* addi	a3, s1, 4	# 0x1fc: addi a3, s1, 0x4 *)
  ; RTYPE S6 S2 S6 RISCV_ADD   (* add	s6, s2, s6	# 0x200: add s6, s2, s6 *)
  ; ITYPE (bv.of_Z 1) X0 A0 RISCV_ADDI   (* li	a0, 1	# 0x204: li a0, 0x1 *)
  ; LOAD (bv.of_Z 0) A3 A4 false WORD   (* lw	a4, 0(a3)	# 0x208: lw a4, 0x0(a3) *)
  ; MULHU A5 A4 A2   (* mulhu	a5, a4, a2	# 0x20c: mulhu a5, a4, a2 *)
  ; MUL A6 A4 A2   (* mul	a6, a4, a2	# 0x210: mul a6, a4, a2 *)
  ; RTYPE A1 A6 A1 RISCV_ADD   (* add	a1, a6, a1	# 0x214: add a1, a6, a1 *)
  ; RTYPE A6 A1 A6 RISCV_SLTU   (* sltu	a6, a1, a6	# 0x218: sltu a6, a1, a6 *)
  ; RTYPE A6 A5 A5 RISCV_ADD   (* add	a5, a5, a6	# 0x21c: add a5, a5, a6 *)
  ; SHIFTIOP (bv.of_Z 1) A5 A5 RISCV_SLLI   (* slli	a5, a5, 1	# 0x220: slli a5, a5, 0x1 *)
  ; LOAD (bv.of_Z 0) S2 A6 false WORD   (* lw	a6, 0(s2)	# 0x224: lw a6, 0x0(s2) *)
  ; SHIFTIOP (bv.of_Z 31) A1 A7 RISCV_SRLI   (* srli	a7, a1, 31	# 0x228: srli a7, a1, 0x1f *)
  ; RTYPE A5 A7 A5 RISCV_OR   (* or	a5, a7, a5	# 0x22c: or a5, a7, a5 *)
  ; RTYPE S5 A1 A1 RISCV_AND   (* and	a1, a1, s5	# 0x230: and a1, a1, s5 *)
  ; RTYPE A1 A6 A6 RISCV_SUB   (* sub	a6, a6, a1	# 0x234: sub a6, a6, a1 *)
  ; SHIFTIOP (bv.of_Z 31) A6 A1 RISCV_SRLI   (* srli	a1, a6, 31	# 0x238: srli a1, a6, 0x1f *)
  ; RTYPE A5 A1 A1 RISCV_ADD   (* add	a1, a1, a5	# 0x23c: add a1, a1, a5 *)
  ; RTYPE S5 A6 A5 RISCV_AND   (* and	a5, a6, s5	# 0x240: and a5, a6, s5 *)
  ; STORE (bv.of_Z 0) A5 S2 WORD   (* sw	a5, 0(s2)	# 0x244: sw a5, 0x0(s2) *)
  ; RTYPE A5 A4 A6 RISCV_XOR   (* xor	a6, a4, a5	# 0x248: xor a6, a4, a5 *)
  ; ITYPE (bv.of_Z 1) A6 A6 RISCV_SLTIU   (* seqz	a6, a6	# 0x24c: seqz a6, a6 *)
  ; RTYPE A5 A4 A5 RISCV_SUB   (* sub	a5, a4, a5	# 0x250: sub a5, a4, a5 *)
  ; ITYPE (bv.of_Z (-1)) A4 A4 RISCV_XORI   (* not	a4, a4	# 0x254: not a4, a4 *)
  ; RTYPE A4 A5 A4 RISCV_AND   (* and	a4, a5, a4	# 0x258: and a4, a5, a4 *)
  ; SHIFTIOP (bv.of_Z 31) A4 A4 RISCV_SRLI   (* srli	a4, a4, 31	# 0x25c: srli a4, a4, 0x1f *)
  ; RTYPE A6 X0 A5 RISCV_SUB   (* neg	a5, a6	# 0x260: neg a5, a6 *)
  ; RTYPE A0 A4 A0 RISCV_XOR   (* xor	a0, a4, a0	# 0x264: xor a0, a4, a0 *)
  ; RTYPE A5 A0 A0 RISCV_AND   (* and	a0, a0, a5	# 0x268: and a0, a0, a5 *)
  ; RTYPE A4 A0 A0 RISCV_XOR   (* xor	a0, a0, a4	# 0x26c: xor a0, a0, a4 *)
  ; ITYPE (bv.of_Z 4) S2 S2 RISCV_ADDI   (* addi	s2, s2, 4	# 0x270: addi s2, s2, 0x4 *)
  ; ITYPE (bv.of_Z 4) A3 A3 RISCV_ADDI   (* addi	a3, a3, 4	# 0x274: addi a3, a3, 0x4 *)
  ; BTYPE (bv.of_Z (-112)) S6 S2 RISCV_BNE   (* bne	s2, s6, L_208	# 0x278: bne s2, s6, 0x208 <.LBB0_9> *)
  ; LOAD (bv.of_Z 16) X2 A5 false WORD   (* lw	a5, 16(sp)	# 0x27c: lw a5, 0x10(sp) *)
  ; RTYPE A1 A5 A2 RISCV_SUB   (* sub	a2, a5, a1	# 0x280: sub a2, a5, a1 *)
  ; RTYPE A5 A1 A3 RISCV_XOR   (* xor	a3, a1, a5	# 0x284: xor a3, a1, a5 *)
  ; RTYPE A1 A2 A4 RISCV_XOR   (* xor	a4, a2, a1	# 0x288: xor a4, a2, a1 *)
  ; RTYPE A3 A4 A4 RISCV_AND   (* and	a4, a4, a3	# 0x28c: and a4, a4, a3 *)
  ; RTYPE A2 A4 A2 RISCV_XOR   (* xor	a2, a4, a2	# 0x290: xor a2, a4, a2 *)
  ; SHIFTIOP (bv.of_Z 31) A2 A2 RISCV_SRLI   (* srli	a2, a2, 31	# 0x294: srli a2, a2, 0x1f *)
  ; ITYPE (bv.of_Z (-1)) A2 A4 RISCV_XORI   (* not	a4, a2	# 0x298: not a4, a2 *)
  ; RTYPE A5 A1 A1 RISCV_SUB   (* sub	a1, a1, a5	# 0x29c: sub a1, a1, a5 *)
  ; RTYPE A5 A1 A5 RISCV_XOR   (* xor	a5, a1, a5	# 0x2a0: xor a5, a1, a5 *)
  ; RTYPE A3 A5 A3 RISCV_AND   (* and	a3, a5, a3	# 0x2a4: and a3, a5, a3 *)
  ; RTYPE A1 A3 A1 RISCV_XOR   (* xor	a1, a3, a1	# 0x2a8: xor a1, a3, a1 *)
  ; SHIFTIOP (bv.of_Z 31) A1 A1 RISCV_SRLI   (* srli	a1, a1, 31	# 0x2ac: srli a1, a1, 0x1f *)
  ; RTYPE A0 A1 A0 RISCV_OR   (* or	a0, a1, a0	# 0x2b0: or a0, a1, a0 *)
  ; RTYPE A4 A0 S2 RISCV_AND   (* and	s2, a0, a4	# 0x2b4: and s2, a0, a4 *)
  ; ITYPE (bv.of_Z 0) S0 A0 RISCV_ADDI   (* mv	a0, s0	# 0x2b8: mv a0, s0 *)
  ; ITYPE (bv.of_Z 0) S1 A1 RISCV_ADDI   (* mv	a1, s1	# 0x2bc: mv a1, s1 *)
  ; RISCV_JAL (bv.of_Z 336) X1   (* jal	L_410	# 0x2c0: jal 0x410 <br_i31_add> *)
  ; ITYPE (bv.of_Z 0) S0 A0 RISCV_ADDI   (* mv	a0, s0	# 0x2c4: mv a0, s0 *)
  ; ITYPE (bv.of_Z 0) S1 A1 RISCV_ADDI   (* mv	a1, s1	# 0x2c8: mv a1, s1 *)
  ; ITYPE (bv.of_Z 0) S2 A2 RISCV_ADDI   (* mv	a2, s2	# 0x2cc: mv a2, s2 *)
  ; RISCV_JAL (bv.of_Z 436) X1   (* jal	L_484	# 0x2d0: jal 0x484 <br_i31_sub> *)
  ; LOAD (bv.of_Z 76) X2 X1 false WORD   (* lw	ra, 76(sp)	# 0x2d4: lw ra, 0x4c(sp) *)
  ; LOAD (bv.of_Z 72) X2 S0 false WORD   (* lw	s0, 72(sp)	# 0x2d8: lw s0, 0x48(sp) *)
  ; LOAD (bv.of_Z 68) X2 S1 false WORD   (* lw	s1, 68(sp)	# 0x2dc: lw s1, 0x44(sp) *)
  ; LOAD (bv.of_Z 64) X2 S2 false WORD   (* lw	s2, 64(sp)	# 0x2e0: lw s2, 0x40(sp) *)
  ; LOAD (bv.of_Z 60) X2 S3 false WORD   (* lw	s3, 60(sp)	# 0x2e4: lw s3, 0x3c(sp) *)
  ; LOAD (bv.of_Z 56) X2 S4 false WORD   (* lw	s4, 56(sp)	# 0x2e8: lw s4, 0x38(sp) *)
  ; LOAD (bv.of_Z 52) X2 S5 false WORD   (* lw	s5, 52(sp)	# 0x2ec: lw s5, 0x34(sp) *)
  ; LOAD (bv.of_Z 48) X2 S6 false WORD   (* lw	s6, 48(sp)	# 0x2f0: lw s6, 0x30(sp) *)
  ; LOAD (bv.of_Z 44) X2 S7 false WORD   (* lw	s7, 44(sp)	# 0x2f4: lw s7, 0x2c(sp) *)
  ; LOAD (bv.of_Z 40) X2 S8 false WORD   (* lw	s8, 40(sp)	# 0x2f8: lw s8, 0x28(sp) *)
  ; LOAD (bv.of_Z 36) X2 S9 false WORD   (* lw	s9, 36(sp)	# 0x2fc: lw s9, 0x24(sp) *)
  ; LOAD (bv.of_Z 32) X2 S10 false WORD   (* lw	s10, 32(sp)	# 0x300: lw s10, 0x20(sp) *)
  ; LOAD (bv.of_Z 28) X2 S11 false WORD   (* lw	s11, 28(sp)	# 0x304: lw s11, 0x1c(sp) *)
  ; ITYPE (bv.of_Z 80) X2 X2 RISCV_ADDI   (* addi	sp, sp, 80	# 0x308: addi sp, sp, 0x50 *)
  ; RISCV_JALR (bv.of_Z 0) X1 X0   (* ret		# 0x30c: ret *)
  ; ITYPE (bv.of_Z 0) X0 A4 RISCV_ADDI   (* li	a4, 0	# 0x310: li a4, 0x0 *)
  ; RTYPE A2 A0 A5 RISCV_XOR   (* xor	a5, a0, a2	# 0x314: xor a5, a0, a2 *)
  ; ITYPE (bv.of_Z 1) A5 A5 RISCV_SLTIU   (* seqz	a5, a5	# 0x318: seqz a5, a5 *)
  ; ITYPE (bv.of_Z (-1)) A5 A5 RISCV_ADDI   (* addi	a5, a5, -1	# 0x31c: addi a5, a5, -0x1 *)
  ; RTYPE A0 A5 A0 RISCV_AND   (* and	a0, a5, a0	# 0x320: and a0, a5, a0 *)
  ; ITYPE (bv.of_Z 32) X0 A5 RISCV_ADDI   (* li	a5, 32	# 0x324: li a5, 0x20 *)
  ; ITYPE (bv.of_Z 1) X0 A6 RISCV_ADDI   (* li	a6, 1	# 0x328: li a6, 0x1 *)
  ; ITYPE (bv.of_Z 1) X0 A7 RISCV_ADDI   (* li	a7, 1	# 0x32c: li a7, 0x1 *)
  ; ITYPE (bv.of_Z (-1)) A5 A5 RISCV_ADDI   (* addi	a5, a5, -1	# 0x330: addi a5, a5, -0x1 *)
  ; RTYPE A7 A0 T0 RISCV_SLL   (* sll	t0, a0, a7	# 0x334: sll t0, a0, a7 *)
  ; RTYPE A5 A1 T1 RISCV_SRL   (* srl	t1, a1, a5	# 0x338: srl t1, a1, a5 *)
  ; RTYPE T1 T0 T0 RISCV_OR   (* or	t0, t0, t1	# 0x33c: or t0, t0, t1 *)
  ; RTYPE A2 T0 T1 RISCV_SUB   (* sub	t1, t0, a2	# 0x340: sub t1, t0, a2 *)
  ; RTYPE A2 T0 T0 RISCV_XOR   (* xor	t0, t0, a2	# 0x344: xor t0, t0, a2 *)
  ; RTYPE A2 T1 T2 RISCV_XOR   (* xor	t2, t1, a2	# 0x348: xor t2, t1, a2 *)
  ; RTYPE T0 T2 T0 RISCV_AND   (* and	t0, t2, t0	# 0x34c: and t0, t2, t0 *)
  ; RTYPE T1 T0 T0 RISCV_XOR   (* xor	t0, t0, t1	# 0x350: xor t0, t0, t1 *)
  ; ITYPE (bv.of_Z (-1)) T0 T0 RISCV_XORI   (* not	t0, t0	# 0x354: not t0, t0 *)
  ; SHIFTIOP (bv.of_Z 31) T0 T0 RISCV_SRLI   (* srli	t0, t0, 31	# 0x358: srli t0, t0, 0x1f *)
  ; RTYPE A5 A0 T2 RISCV_SRL   (* srl	t2, a0, a5	# 0x35c: srl t2, a0, a5 *)
  ; RTYPE T0 T2 T0 RISCV_OR   (* or	t0, t2, t0	# 0x360: or t0, t2, t0 *)
  ; RTYPE A7 T1 T1 RISCV_SRL   (* srl	t1, t1, a7	# 0x364: srl t1, t1, a7 *)
  ; RTYPE A5 A2 T2 RISCV_SLL   (* sll	t2, a2, a5	# 0x368: sll t2, a2, a5 *)
  ; RTYPE T2 A1 T2 RISCV_SUB   (* sub	t2, a1, t2	# 0x36c: sub t2, a1, t2 *)
  ; RTYPE T0 X0 T3 RISCV_SUB   (* neg	t3, t0	# 0x370: neg t3, t0 *)
  ; RTYPE A0 T1 T1 RISCV_XOR   (* xor	t1, t1, a0	# 0x374: xor t1, t1, a0 *)
  ; RTYPE T3 T1 T1 RISCV_AND   (* and	t1, t1, t3	# 0x378: and t1, t1, t3 *)
  ; RTYPE A0 T1 A0 RISCV_XOR   (* xor	a0, t1, a0	# 0x37c: xor a0, t1, a0 *)
  ; RTYPE A1 T2 T1 RISCV_XOR   (* xor	t1, t2, a1	# 0x380: xor t1, t2, a1 *)
  ; RTYPE T3 T1 T1 RISCV_AND   (* and	t1, t1, t3	# 0x384: and t1, t1, t3 *)
  ; RTYPE A1 T1 A1 RISCV_XOR   (* xor	a1, t1, a1	# 0x388: xor a1, t1, a1 *)
  ; RTYPE A5 T0 T0 RISCV_SLL   (* sll	t0, t0, a5	# 0x38c: sll t0, t0, a5 *)
  ; RTYPE A4 T0 A4 RISCV_OR   (* or	a4, t0, a4	# 0x390: or a4, t0, a4 *)
  ; ITYPE (bv.of_Z 1) A7 A7 RISCV_ADDI   (* addi	a7, a7, 1	# 0x394: addi a7, a7, 0x1 *)
  ; BTYPE (bv.of_Z (-104)) A5 A6 RISCV_BLTU   (* bltu	a6, a5, L_330	# 0x398: bltu a6, a5, 0x330 <.LBB0_1> *)
  ; RTYPE A2 A1 A5 RISCV_SUB   (* sub	a5, a1, a2	# 0x39c: sub a5, a1, a2 *)
  ; RTYPE A2 A1 A6 RISCV_XOR   (* xor	a6, a1, a2	# 0x3a0: xor a6, a1, a2 *)
  ; RTYPE A2 A5 A2 RISCV_XOR   (* xor	a2, a5, a2	# 0x3a4: xor a2, a5, a2 *)
  ; RTYPE A6 A2 A2 RISCV_AND   (* and	a2, a2, a6	# 0x3a8: and a2, a2, a6 *)
  ; RTYPE A5 A2 A2 RISCV_XOR   (* xor	a2, a2, a5	# 0x3ac: xor a2, a2, a5 *)
  ; ITYPE (bv.of_Z (-1)) A2 A2 RISCV_XORI   (* not	a2, a2	# 0x3b0: not a2, a2 *)
  ; SHIFTIOP (bv.of_Z 31) A2 A2 RISCV_SRLI   (* srli	a2, a2, 31	# 0x3b4: srli a2, a2, 0x1f *)
  ; RTYPE A2 A0 A2 RISCV_OR   (* or	a2, a0, a2	# 0x3b8: or a2, a0, a2 *)
  ; RTYPE A4 A2 A0 RISCV_OR   (* or	a0, a2, a4	# 0x3bc: or a0, a2, a4 *)
  ; RTYPE A2 X0 A2 RISCV_SUB   (* neg	a2, a2	# 0x3c0: neg a2, a2 *)
  ; RTYPE A1 A5 A5 RISCV_XOR   (* xor	a5, a5, a1	# 0x3c4: xor a5, a5, a1 *)
  ; RTYPE A2 A5 A2 RISCV_AND   (* and	a2, a5, a2	# 0x3c8: and a2, a5, a2 *)
  ; RTYPE A1 A2 A1 RISCV_XOR   (* xor	a1, a2, a1	# 0x3cc: xor a1, a2, a1 *)
  ; STORE (bv.of_Z 0) A1 A3 WORD   (* sw	a1, 0(a3)	# 0x3d0: sw a1, 0x0(a3) *)
  ; RISCV_JALR (bv.of_Z 0) X1 X0   (* ret		# 0x3d4: ret *)
  ; BTYPE (bv.of_Z 52) X0 A2 RISCV_BEQ   (* beqz	a2, L_40c	# 0x3d8: beqz a2, 0x40c <.Ldone> *)
  ; ITYPE (bv.of_Z 0) A0 A4 RISCV_ADDI   (* mv	a4, a0	# 0x3dc: mv a4, a0 *)
  ; ITYPE (bv.of_Z 1) X0 A3 RISCV_ADDI   (* li	a3, 1	# 0x3e0: li a3, 0x1 *)
  ; BTYPE (bv.of_Z 24) A1 A0 RISCV_BLTU   (* bltu	a0, a1, L_3fc	# 0x3e4: bltu a0, a1, 0x3fc <.Lcopy> *)
  ; ITYPE (bv.of_Z (-1)) X0 A3 RISCV_ADDI   (* li	a3, -1	# 0x3e8: li a3, -0x1 *)
  ; RTYPE A2 A4 A4 RISCV_ADD   (* add	a4, a4, a2	# 0x3ec: add a4, a4, a2 *)
  ; RTYPE A2 A1 A1 RISCV_ADD   (* add	a1, a1, a2	# 0x3f0: add a1, a1, a2 *)
  ; RTYPE A3 A4 A4 RISCV_ADD   (* add	a4, a4, a3	# 0x3f4: add a4, a4, a3 *)
  ; RTYPE A3 A1 A1 RISCV_ADD   (* add	a1, a1, a3	# 0x3f8: add a1, a1, a3 *)
  ; LOAD (bv.of_Z 0) A1 A5 true BYTE   (* lbu	a5, 0(a1)	# 0x3fc: lbu a5, 0x0(a1) *)
  ; ITYPE (bv.of_Z (-1)) A2 A2 RISCV_ADDI   (* addi	a2, a2, -1	# 0x400: addi a2, a2, -0x1 *)
  ; STORE (bv.of_Z 0) A5 A4 BYTE   (* sb	a5, 0(a4)	# 0x404: sb a5, 0x0(a4) *)
  ; BTYPE (bv.of_Z (-20)) X0 A2 RISCV_BNE   (* bnez	a2, L_3f4	# 0x408: bnez a2, 0x3f4 <.Lincrement> *)
  ; RISCV_JALR (bv.of_Z 0) X1 X0   (* ret		# 0x40c: ret *)
  ; ITYPE (bv.of_Z 0) A0 A3 RISCV_ADDI   (* mv	a3, a0	# 0x410: mv a3, a0 *)
  ; LOAD (bv.of_Z 0) A0 A0 false WORD   (* lw	a0, 0(a0)	# 0x414: lw a0, 0x0(a0) *)
  ; ITYPE (bv.of_Z 63) A0 A4 RISCV_ADDI   (* addi	a4, a0, 63	# 0x418: addi a4, a0, 0x3f *)
  ; ITYPE (bv.of_Z 64) X0 A0 RISCV_ADDI   (* li	a0, 64	# 0x41c: li a0, 0x40 *)
  ; BTYPE (bv.of_Z 92) A0 A4 RISCV_BLTU   (* bltu	a4, a0, L_47c	# 0x420: bltu a4, a0, 0x47c <.LBB0_4> *)
  ; ITYPE (bv.of_Z 0) X0 A0 RISCV_ADDI   (* li	a0, 0	# 0x424: li a0, 0x0 *)
  ; SHIFTIOP (bv.of_Z 5) A4 A5 RISCV_SRLI   (* srli	a5, a4, 5	# 0x428: srli a5, a4, 0x5 *)
  ; RTYPE A2 X0 A2 RISCV_SUB   (* neg	a2, a2	# 0x42c: neg a2, a2 *)
  ; ITYPE (bv.of_Z 4) A1 A4 RISCV_ADDI   (* addi	a4, a1, 4	# 0x430: addi a4, a1, 0x4 *)
  ; ITYPE (bv.of_Z 4) A3 A3 RISCV_ADDI   (* addi	a3, a3, 4	# 0x434: addi a3, a3, 0x4 *)
  ; SHIFTIOP (bv.of_Z 2) A5 A5 RISCV_SLLI   (* slli	a5, a5, 2	# 0x438: slli a5, a5, 0x2 *)
  ; RTYPE A5 A1 A1 RISCV_ADD   (* add	a1, a1, a5	# 0x43c: add a1, a1, a5 *)
  ; LOAD (bv.of_Z 0) A3 A5 false WORD   (* lw	a5, 0(a3)	# 0x440: lw a5, 0x0(a3) *)
  ; LOAD (bv.of_Z 0) A4 A6 false WORD   (* lw	a6, 0(a4)	# 0x444: lw a6, 0x0(a4) *)
  ; RTYPE A0 A5 A0 RISCV_ADD   (* add	a0, a5, a0	# 0x448: add a0, a5, a0 *)
  ; RTYPE A6 A0 A6 RISCV_ADD   (* add	a6, a0, a6	# 0x44c: add a6, a0, a6 *)
  ; SHIFTIOP (bv.of_Z 31) A6 A0 RISCV_SRLI   (* srli	a0, a6, 31	# 0x450: srli a0, a6, 0x1f *)
  ; SHIFTIOP (bv.of_Z 1) A6 A6 RISCV_SLLI   (* slli	a6, a6, 1	# 0x454: slli a6, a6, 0x1 *)
  ; SHIFTIOP (bv.of_Z 1) A6 A6 RISCV_SRLI   (* srli	a6, a6, 1	# 0x458: srli a6, a6, 0x1 *)
  ; RTYPE A5 A6 A6 RISCV_XOR   (* xor	a6, a6, a5	# 0x45c: xor a6, a6, a5 *)
  ; RTYPE A2 A6 A6 RISCV_AND   (* and	a6, a6, a2	# 0x460: and a6, a6, a2 *)
  ; RTYPE A5 A6 A5 RISCV_XOR   (* xor	a5, a6, a5	# 0x464: xor a5, a6, a5 *)
  ; STORE (bv.of_Z 0) A5 A3 WORD   (* sw	a5, 0(a3)	# 0x468: sw a5, 0x0(a3) *)
  ; ITYPE (bv.of_Z 4) A4 A4 RISCV_ADDI   (* addi	a4, a4, 4	# 0x46c: addi a4, a4, 0x4 *)
  ; ITYPE (bv.of_Z 4) A3 A3 RISCV_ADDI   (* addi	a3, a3, 4	# 0x470: addi a3, a3, 0x4 *)
  ; BTYPE (bv.of_Z (-52)) A1 A4 RISCV_BNE   (* bne	a4, a1, L_440	# 0x474: bne a4, a1, 0x440 <.LBB0_2> *)
  ; RISCV_JALR (bv.of_Z 0) X1 X0   (* ret		# 0x478: ret *)
  ; ITYPE (bv.of_Z 0) X0 A0 RISCV_ADDI   (* li	a0, 0	# 0x47c: li a0, 0x0 *)
  ; RISCV_JALR (bv.of_Z 0) X1 X0   (* ret		# 0x480: ret *)
  ; LOAD (bv.of_Z 0) A0 A3 false WORD   (* lw	a3, 0(a0)	# 0x484: lw a3, 0x0(a0) *)
  ; ITYPE (bv.of_Z 63) A3 A4 RISCV_ADDI   (* addi	a4, a3, 63	# 0x488: addi a4, a3, 0x3f *)
  ; ITYPE (bv.of_Z 64) X0 A3 RISCV_ADDI   (* li	a3, 64	# 0x48c: li a3, 0x40 *)
  ; BTYPE (bv.of_Z 96) A3 A4 RISCV_BLTU   (* bltu	a4, a3, L_4f0	# 0x490: bltu a4, a3, 0x4f0 <.LBB0_4> *)
  ; ITYPE (bv.of_Z 0) X0 A3 RISCV_ADDI   (* li	a3, 0	# 0x494: li a3, 0x0 *)
  ; SHIFTIOP (bv.of_Z 5) A4 A5 RISCV_SRLI   (* srli	a5, a4, 5	# 0x498: srli a5, a4, 0x5 *)
  ; RTYPE A2 X0 A2 RISCV_SUB   (* neg	a2, a2	# 0x49c: neg a2, a2 *)
  ; ITYPE (bv.of_Z 4) A1 A4 RISCV_ADDI   (* addi	a4, a1, 4	# 0x4a0: addi a4, a1, 0x4 *)
  ; ITYPE (bv.of_Z 4) A0 A0 RISCV_ADDI   (* addi	a0, a0, 4	# 0x4a4: addi a0, a0, 0x4 *)
  ; SHIFTIOP (bv.of_Z 2) A5 A5 RISCV_SLLI   (* slli	a5, a5, 2	# 0x4a8: slli a5, a5, 0x2 *)
  ; RTYPE A5 A1 A1 RISCV_ADD   (* add	a1, a1, a5	# 0x4ac: add a1, a1, a5 *)
  ; LOAD (bv.of_Z 0) A0 A6 false WORD   (* lw	a6, 0(a0)	# 0x4b0: lw a6, 0x0(a0) *)
  ; LOAD (bv.of_Z 0) A4 A5 false WORD   (* lw	a5, 0(a4)	# 0x4b4: lw a5, 0x0(a4) *)
  ; RTYPE A3 A6 A3 RISCV_ADD   (* add	a3, a6, a3	# 0x4b8: add a3, a6, a3 *)
  ; RTYPE A5 A3 A5 RISCV_SUB   (* sub	a5, a3, a5	# 0x4bc: sub a5, a3, a5 *)
  ; SHIFTIOP (bv.of_Z 31) A5 A3 RISCV_SRAI   (* srai	a3, a5, 31	# 0x4c0: srai a3, a5, 0x1f *)
  ; SHIFTIOP (bv.of_Z 1) A5 A7 RISCV_SLLI   (* slli	a7, a5, 1	# 0x4c4: slli a7, a5, 0x1 *)
  ; SHIFTIOP (bv.of_Z 1) A7 A7 RISCV_SRLI   (* srli	a7, a7, 1	# 0x4c8: srli a7, a7, 0x1 *)
  ; RTYPE A6 A7 A7 RISCV_XOR   (* xor	a7, a7, a6	# 0x4cc: xor a7, a7, a6 *)
  ; RTYPE A2 A7 A7 RISCV_AND   (* and	a7, a7, a2	# 0x4d0: and a7, a7, a2 *)
  ; RTYPE A6 A7 A6 RISCV_XOR   (* xor	a6, a7, a6	# 0x4d4: xor a6, a7, a6 *)
  ; STORE (bv.of_Z 0) A6 A0 WORD   (* sw	a6, 0(a0)	# 0x4d8: sw a6, 0x0(a0) *)
  ; ITYPE (bv.of_Z 4) A4 A4 RISCV_ADDI   (* addi	a4, a4, 4	# 0x4dc: addi a4, a4, 0x4 *)
  ; ITYPE (bv.of_Z 4) A0 A0 RISCV_ADDI   (* addi	a0, a0, 4	# 0x4e0: addi a0, a0, 0x4 *)
  ; BTYPE (bv.of_Z (-52)) A1 A4 RISCV_BNE   (* bne	a4, a1, L_4b0	# 0x4e4: bne a4, a1, 0x4b0 <.LBB0_2> *)
  ; SHIFTIOP (bv.of_Z 31) A5 A0 RISCV_SRLI   (* srli	a0, a5, 31	# 0x4e8: srli a0, a5, 0x1f *)
  ; RISCV_JALR (bv.of_Z 0) X1 X0   (* ret		# 0x4ec: ret *)
  ; ITYPE (bv.of_Z 0) X0 A0 RISCV_ADDI   (* li	a0, 0	# 0x4f0: li a0, 0x0 *)
  ; RISCV_JALR (bv.of_Z 0) X1 X0   (* ret		# 0x4f4: ret *)
  ].

(* Byte offset of each function's first instruction in tmm_instrs. *)
Definition tmm__start_off : N := 0.
Definition tmm_br_i31_to_monty_off : N := 8.
Definition tmm_br_i31_muladd_small_off : N := 100.
Definition tmm_br_divrem_off : N := 784.
Definition tmm_memmove_off : N := 984.
Definition tmm_br_i31_add_off : N := 1040.
Definition tmm_br_i31_sub_off : N := 1156.

(* br_i31_to_monty and its callees, as linked (byte offset 8 on) *)
Definition tm_instrs : list AST := List.skipn 2 tmm_instrs.

(* muladd_small and its callees sit at function index 23, unchanged *)
Example tm_slice_muladd : List.skipn 23 tm_instrs = ms_instrs := eq_refl.

(* x's first limb does not wrap: muladd_small's premise, passed on *)
Definition tm_x_range {Σ} (x : Term Σ ty_xlenbits) : Assertion Σ :=
  asn.formula (formula_relop bop.le
    (term_binop bop.plus (term_unop uop.unsigned x) (term_val ty.int 8%Z))
    (term_val ty.int (Z.of_N maxAddr))).

(* 0 < h < 2^16 *)
Definition tm_h_range {Σ} (h : Term Σ ty_xlenbits) : Assertion Σ :=
  ( asn.formula (formula_relop bop.bvult (term_val ty_xlenbits bv.zero) h)
    ∗ asn.formula (formula_relop bop.bvult h (term_val ty_xlenbits (bv.of_N 65536))) )%asn.

(* ------------------------------------------------------------------------ *)
(* 1. THE LOOP: function indices 11..16, exit 17 (offset 24)                 *)
(* ------------------------------------------------------------------------ *)
(* FIXED: the code base q (of the LOOP, function index 11), the stack       *)
(* pointer sp INSIDE to_monty (the caller's sp - 16), x, m, h, the callee-  *)
(* saved registers the loop does not use (v3..v11) and m's limbs (only      *)
(* read).  ENTRY: the count to go c (S2, public) and x's limbs.  A do-while:*)
(* the body runs before the test, so the contract needs nothing about c;    *)
(* the back edge calls the loop on c - 1.                                    *)
Definition tml_instrs : list AST := List.skipn 11 tm_instrs.

Definition tmlF : LCtx :=
  ["q"∷ty_xlenbits; "sp"∷ty_xlenbits; "x"∷ty_xlenbits; "m"∷ty_xlenbits; "h"∷ty_xlenbits;
   "v3"∷ty_xlenbits; "v4"∷ty_xlenbits; "v5"∷ty_xlenbits; "v6"∷ty_xlenbits;
   "v7"∷ty_xlenbits; "v8"∷ty_xlenbits; "v9"∷ty_xlenbits; "v10"∷ty_xlenbits;
   "v11"∷ty_xlenbits; "VM"∷clemv_ty 4].
Definition tmlE : LCtx := ["c"∷ty_xlenbits; "VX"∷clemv_ty 4].
Definition tmlCtx : LCtx := tmlF ▻▻ tmlE.

Local Notation tml_high :=
  ( S3 ↦ᵣ term_var "v3" ∗ S4 ↦ᵣ term_var "v4" ∗ S5 ↦ᵣ term_var "v5" ∗ S6 ↦ᵣ term_var "v6"
    ∗ S7 ↦ᵣ term_var "v7" ∗ S8 ↦ᵣ term_var "v8" ∗ S9 ↦ᵣ term_var "v9"
    ∗ S10 ↦ᵣ term_var "v10" ∗ S11 ↦ᵣ term_var "v11" )%asn.

(* ra, the arguments and the scratch muladd_small hands back, any value *)
Definition tml_regs : list reg_spec_rel :=
  [ (X1, Secret); (A0, Secret); (A1, Secret); (A2, Secret); (A3, Secret); (A4, Secret)
  ; (A5, Secret); (A6, Secret); (A7, Secret)
  ; (T0, Secret); (T1, Secret); (T2, Secret); (T3, Secret) ].

Definition tml_pre : Assertion (tmlCtx ▻ "a"∷ty_xlenbits) :=
  ( X2 ↦ᵣ term_var "sp" ∗ secLeakvar "sp" ∗ fn_frame (term_var "sp")
    ∗ S0 ↦ᵣ term_var "m" ∗ secLeakvar "m"
    ∗ S1 ↦ᵣ term_var "x" ∗ secLeakvar "x"
    ∗ S2 ↦ᵣ term_var "c" ∗ secLeakvar "c"
    ∗ tml_high
    ∗ term_var "x" ↦ₘ term_var "h"
    ∗ ms_limbs "va" (term_var "x") (term_var "h") (term_var "VX")
    ∗ term_var "m" ↦ₘ term_var "h" ∗ asn_in_range_at (term_var "m")
    ∗ ms_limbs "vb" (term_var "m") (term_var "h") (term_var "VM")
    ∗ secLeakvar "h" ∗ tm_h_range (term_var "h") ∗ tm_x_range (term_var "x") )%asn.

(* at the exit: x with SOME limbs, m with its own, S2 any value (it is 0) *)
Definition tml_post : Assertion (tmlCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( X2 ↦ᵣ term_var "sp" ∗ fn_frame (term_var "sp")
    ∗ S0 ↦ᵣ term_var "m" ∗ S1 ↦ᵣ term_var "x"
    ∗ asn.exist "w2" ty_xlenbits (S2 ↦ᵣ term_var "w2")
    ∗ tml_high
    ∗ term_var "x" ↦ₘ term_var "h"
    ∗ asn.exist "VX'" (clemv_ty 4)
        (ms_limbs "va" (term_var "x") (term_var "h") (term_var "VX'"))
    ∗ term_var "m" ↦ₘ term_var "h"
    ∗ ms_limbs "vb" (term_var "m") (term_var "h") (term_var "VM")
    ∗ gen_regs_at (term_var "a") tml_regs )%asn.

Definition tmlSpec : SegSpec tmlF tmlE :=
  MkSegSpec "q" (ExitOff 24) tml_instrs 20 tml_regs tml_pre tml_post.
Definition tmlRec : @CFGVerifierContract tmlCtx := ss_contract tmlSpec.
Definition tmlBlk : BlkAnnot := ss_blk tmlSpec.

Example tml_lint : (unbare_exists tml_pre, unbare_exists tml_post) = ([], []) := eq_refl.

(* muladd_small is a block on ITS first instruction, loop index 12 *)
Definition tml_annot : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before := nil ; ai_instr := ins ; ai_ghost_after := nil
               ; ai_block := if Nat.eqb i 12 then Some RsaMuladdFn.fnBlk else None |})
    (List.combine (List.seq 0 (length tml_instrs)) tml_instrs).

Lemma valid_tm_loop : cfg_vc_loop tmlBlk tml_annot.
Proof. Time solve_mb_vc. Qed.

(* NEGATIVE CONTROL: a post claiming x's limbs UNCHANGED (VX) is rejected --
   muladd_small's write is tracked through the block, the post is not vacuous. *)
Definition tml_post_same : Assertion (tmlCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( X2 ↦ᵣ term_var "sp" ∗ fn_frame (term_var "sp")
    ∗ S0 ↦ᵣ term_var "m" ∗ S1 ↦ᵣ term_var "x"
    ∗ asn.exist "w2" ty_xlenbits (S2 ↦ᵣ term_var "w2")
    ∗ tml_high
    ∗ term_var "x" ↦ₘ term_var "h"
    ∗ ms_limbs "va" (term_var "x") (term_var "h") (term_var "VX")
    ∗ term_var "m" ↦ₘ term_var "h"
    ∗ ms_limbs "vb" (term_var "m") (term_var "h") (term_var "VM")
    ∗ gen_regs_at (term_var "a") tml_regs )%asn.
Definition tmlSameSpec : SegSpec tmlF tmlE :=
  MkSegSpec "q" (ExitOff 24) tml_instrs 20 tml_regs tml_pre tml_post_same.
Definition tml_annot_same : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before := nil ; ai_instr := ins ; ai_ghost_after := nil
               ; ai_block := if Nat.eqb i 12 then Some RsaMuladdFn.fnBlk else None |})
    (List.combine (List.seq 0 (length tml_instrs)) tml_instrs).

Goal cfg_vc_loop (ss_blk tmlSameSpec) tml_annot_same.
Proof. Time Fail solve_mb_vc. Abort.

(* ------------------------------------------------------------------------ *)
(* 2. br_i31_to_monty, ITS EXIT THE RETURN ADDRESS                          *)
(* ------------------------------------------------------------------------ *)
(* q: the code base; r: the return address; sp: the stack pointer on entry; *)
(* v0..v11: s0..s11 on entry; x, m: the pointer arguments (a0, a1);         *)
(* h = m[0] = x[0], the encoded bit length; VX, VM: x's limbs (overwritten) *)
(* and m's (only read).                                                      *)
Definition tmCtx : LCtx :=
  ["q"∷ty_xlenbits; "r"∷ty_xlenbits; "sp"∷ty_xlenbits;
   "v0"∷ty_xlenbits; "v1"∷ty_xlenbits; "v2"∷ty_xlenbits; "v3"∷ty_xlenbits;
   "v4"∷ty_xlenbits; "v5"∷ty_xlenbits; "v6"∷ty_xlenbits; "v7"∷ty_xlenbits;
   "v8"∷ty_xlenbits; "v9"∷ty_xlenbits; "v10"∷ty_xlenbits; "v11"∷ty_xlenbits;
   "x"∷ty_xlenbits; "m"∷ty_xlenbits; "h"∷ty_xlenbits;
   "VX"∷clemv_ty 4; "VM"∷clemv_ty 4].

(* the frame: the 24 words below sp, any value -- muladd_small's 20 (below  *)
(* sp - 16), then to_monty's own 4 (s2, s1, s0, ra)                          *)
Definition tm_frame {Σ} (sp : Term Σ ty_xlenbits) : Assertion Σ :=
  gen_data_at (sub_id Σ) (t_add sp (-96))
    [DCell Secret; DCell Secret; DCell Secret; DCell Secret;
     DCell Secret; DCell Secret; DCell Secret; DCell Secret;
     DCell Secret; DCell Secret; DCell Secret; DCell Secret;
     DCell Secret; DCell Secret; DCell Secret; DCell Secret;
     DCell Secret; DCell Secret; DCell Secret; DCell Secret;
     DCell Secret; DCell Secret; DCell Secret; DCell Secret] [env].

Local Notation tm_saved :=
  ( X2 ↦ᵣ term_var "sp" ∗ S0 ↦ᵣ term_var "v0" ∗ S1 ↦ᵣ term_var "v1" ∗ S2 ↦ᵣ term_var "v2"
    ∗ tml_high )%asn.

(* the scratch the body and muladd_small write *)
Definition tm_regs : list reg_spec_rel :=
  [ (A2, Secret); (A3, Secret); (A4, Secret); (A5, Secret); (A6, Secret); (A7, Secret)
  ; (T0, Secret); (T1, Secret); (T2, Secret); (T3, Secret) ].
(* the caller-saved registers handed back, any value *)
Definition tm_out_regs : list reg_spec_rel :=
  [ (A0, Secret); (A1, Secret); (A2, Secret); (A3, Secret); (A4, Secret)
  ; (A5, Secret); (A6, Secret); (A7, Secret)
  ; (T0, Secret); (T1, Secret); (T2, Secret); (T3, Secret) ].

Definition tm_pre : Assertion (tmCtx ▻ "a"∷ty_xlenbits) :=
  ( X1 ↦ᵣ term_var "r"
    ∗ tm_saved ∗ secLeakvar "sp" ∗ tm_frame (term_var "sp")
    ∗ A0 ↦ᵣ term_var "x" ∗ secLeakvar "x"
    ∗ A1 ↦ᵣ term_var "m" ∗ secLeakvar "m"
    ∗ term_var "x" ↦ₘ term_var "h"
    ∗ ms_limbs "va" (term_var "x") (term_var "h") (term_var "VX")
    (* m[0] is read through the bare pointer (index 6) *)
    ∗ term_var "m" ↦ₘ term_var "h" ∗ asn_in_range_at (term_var "m")
    ∗ ms_limbs "vb" (term_var "m") (term_var "h") (term_var "VM")
    ∗ secLeakvar "h" ∗ tm_h_range (term_var "h") ∗ tm_x_range (term_var "x") )%asn.

(* x: header h and SOME limbs; m with its own; sp, s0..s11, ra restored;
   the frame and the scratch any value *)
Definition tm_post : Assertion (tmCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( X1 ↦ᵣ term_var "r"
    ∗ tm_saved ∗ tm_frame (term_var "sp")
    ∗ term_var "x" ↦ₘ term_var "h"
    ∗ asn.exist "VX'" (clemv_ty 4)
        (ms_limbs "va" (term_var "x") (term_var "h") (term_var "VX'"))
    ∗ term_var "m" ↦ₘ term_var "h"
    ∗ ms_limbs "vb" (term_var "m") (term_var "h") (term_var "VM")
    ∗ gen_regs_at (term_var "a") tm_out_regs )%asn.

Definition tmSpec : SegSpec tmCtx [ctx] :=
  MkSegSpec "q" (ExitRet "r") tm_instrs 40 tm_regs tm_pre tm_post.
Definition tmRec : @CFGVerifierContract tmCtx := ss_contract tmSpec.
Definition tmBlk : BlkAnnot := ss_blk tmSpec.

Example tm_lint : (unbare_exists tm_pre, unbare_exists tm_post) = ([], []) := eq_refl.

(* the loop is a block at function index 11 *)
Definition tm_annot : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before := nil ; ai_instr := ins ; ai_ghost_after := nil
               ; ai_block := if Nat.eqb i 11 then Some tmlBlk else None |})
    (List.combine (List.seq 0 (length tm_instrs)) tm_instrs).

Lemma valid_tm : cfg_vc_loop (selfBlk tmRec) tm_annot.
Proof. Time solve_mb_vc. Qed.
