(* ========================================================================= *)
(* Example/Rsa/RsaMuladd.v -- PLAN-rsa.md Phase 4c: br_i31_muladd_small     *)
(* (src/int/i31_muladd.c), HARDENED build, as a FUNCTION built from SEGMENT *)
(* BLOCKS (D10).  LIGHT, VCs only.                                           *)
(*                                                                           *)
(*    0:  jal ra, br_i31_muladd_small   the harness: call once,              *)
(*    4:  j   _etext                    then leave                           *)
(*    8:  br_i31_muladd_small           linked with its callees:             *)
(*  692:  br_divrem    (function index 171)                                  *)
(*  892:  memmove      (221, picolibc, tools/bearssl/spike/memmove_picolibc.s)*)
(*  948:  br_i31_add   (235)                                                 *)
(* 1064:  br_i31_sub   (264)                                                 *)
(*                                                                           *)
(* Function indices (byte offset - 8) / 4:                                   *)
(*   0..19    frame (80 bytes), 13 saves, h = m[0]; beqz h -> 156          *)
(*            (infeasible, 0 < h); bltu 31 h -> 30                          *)
(*   20..29   SEGMENT S, h <= 31 (one limb): divrem(x[1]>>1, x[1]<<31|z,  *)
(*            m[1], sp+20); x[1] := *(sp+20); j 156                         *)
(*   30..41   mw = (h+31)>>5 (s6 = mw<<2), hi = x[mw] (spilled at sp+16); *)
(*            beqz (h&31) -> 72                                              *)
(*   42..71   SEGMENT L1, h&31 /= 0: x[mw-1] read, memmove(x+8, x+4,       *)
(*            4(mw-1)) at 54, x[1] := z, the top cells of x and m read      *)
(*   72..79   SEGMENT L0, h&31 = 0: memmove at 75, x[1] := z, x[mw], m[mw] *)
(*   80..85   divrem(hi>>1, hi<<31|a0, b0, sp+24)                           *)
(*   86..90   bgeu (h+31) 32 -> 91 (the fall-through is infeasible)         *)
(*   91..104  q (branch-free: the hardened EQ(hi,b0) MUX), loop setup       *)
(*   105..133 THE Q-LOOP, a LoopN block; exit 134                           *)
(*   134..155 SEGMENT T: ctl from the loop's carries, add(x, m, ctl),       *)
(*            sub(x, m, ctl')                                                *)
(*   156..170 restores, ret                                                  *)
(*                                                                           *)
(* Tags: x's limbs "va", m's limbs "vb" -- br_i31_add/sub's own VCs apply   *)
(* as they are; memmove's byte views "vs" (moved), "vg" (the window),      *)
(* "vd" (the destination), as RsaMemmove's contract (b) VCs.               *)
(*                                                                           *)
(* Instructions: tools/bearssl/listings/linked/muladd_small_linked.v        *)
(* (hardened i31_muladd.s + i32_div32.s + memmove_picolibc.s + i31_add.s +  *)
(* i31_sub.s + spike/harness_muladd.s, `ld.lld --relax -Ttext=0`,           *)
(* `llvm-objdump-18 -d --no-show-raw-insn`, `asm_to_ast.py --objdump        *)
(* --tables-aliases --name msm`), copied verbatim.  Regenerate, do not edit.*)
(* ========================================================================= *)
From Katamaran Require Import RiscvPmp.CFGVer.Example.Prelude.
From Katamaran Require Import RiscvPmp.CFGVer.GenSegment.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamClose.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamLoopN.
From Katamaran Require Import RiscvPmp.CFGVer.Example.InvLint.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaDivrem.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaMemmove.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaAdd.
(* last: its t_end (p + (t_mw h << 2)) shadows RsaMemmove's *)
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaSpikeSub.

Definition msm_instrs : list AST :=
  [ RISCV_JAL (bv.of_Z 8) X1   (* jal	L_8	# 0x0: jal 0x8 <br_i31_muladd_small> *)
  ; RISCV_JAL (bv.of_Z 1176) X0   (* j	L_49c	# 0x4: j 0x49c <_etext> *)
  ; ITYPE (bv.of_Z (-80)) X2 X2 RISCV_ADDI   (* addi	sp, sp, -80	# 0x8: addi sp, sp, -0x50 *)
  ; STORE (bv.of_Z 76) X1 X2 WORD   (* sw	ra, 76(sp)	# 0xc: sw ra, 0x4c(sp) *)
  ; STORE (bv.of_Z 72) S0 X2 WORD   (* sw	s0, 72(sp)	# 0x10: sw s0, 0x48(sp) *)
  ; STORE (bv.of_Z 68) S1 X2 WORD   (* sw	s1, 68(sp)	# 0x14: sw s1, 0x44(sp) *)
  ; STORE (bv.of_Z 64) S2 X2 WORD   (* sw	s2, 64(sp)	# 0x18: sw s2, 0x40(sp) *)
  ; STORE (bv.of_Z 60) S3 X2 WORD   (* sw	s3, 60(sp)	# 0x1c: sw s3, 0x3c(sp) *)
  ; STORE (bv.of_Z 56) S4 X2 WORD   (* sw	s4, 56(sp)	# 0x20: sw s4, 0x38(sp) *)
  ; STORE (bv.of_Z 52) S5 X2 WORD   (* sw	s5, 52(sp)	# 0x24: sw s5, 0x34(sp) *)
  ; STORE (bv.of_Z 48) S6 X2 WORD   (* sw	s6, 48(sp)	# 0x28: sw s6, 0x30(sp) *)
  ; STORE (bv.of_Z 44) S7 X2 WORD   (* sw	s7, 44(sp)	# 0x2c: sw s7, 0x2c(sp) *)
  ; STORE (bv.of_Z 40) S8 X2 WORD   (* sw	s8, 40(sp)	# 0x30: sw s8, 0x28(sp) *)
  ; STORE (bv.of_Z 36) S9 X2 WORD   (* sw	s9, 36(sp)	# 0x34: sw s9, 0x24(sp) *)
  ; STORE (bv.of_Z 32) S10 X2 WORD   (* sw	s10, 32(sp)	# 0x38: sw s10, 0x20(sp) *)
  ; STORE (bv.of_Z 28) S11 X2 WORD   (* sw	s11, 28(sp)	# 0x3c: sw s11, 0x1c(sp) *)
  ; ITYPE (bv.of_Z 0) A2 S1 RISCV_ADDI   (* mv	s1, a2	# 0x40: mv s1, a2 *)
  ; LOAD (bv.of_Z 0) A2 A2 false WORD   (* lw	a2, 0(a2)	# 0x44: lw a2, 0x0(a2) *)
  ; BTYPE (bv.of_Z 560) X0 A2 RISCV_BEQ   (* beqz	a2, L_278	# 0x48: beqz a2, 0x278 <.LBB0_11> *)
  ; ITYPE (bv.of_Z 0) A0 S0 RISCV_ADDI   (* mv	s0, a0	# 0x4c: mv s0, a0 *)
  ; ITYPE (bv.of_Z 31) X0 A0 RISCV_ADDI   (* li	a0, 31	# 0x50: li a0, 0x1f *)
  ; BTYPE (bv.of_Z 44) A2 A0 RISCV_BLTU   (* bltu	a0, a2, L_80	# 0x54: bltu a0, a2, 0x80 <.LBB0_3> *)
  ; LOAD (bv.of_Z 4) S0 A3 false WORD   (* lw	a3, 4(s0)	# 0x58: lw a3, 0x4(s0) *)
  ; LOAD (bv.of_Z 4) S1 A2 false WORD   (* lw	a2, 4(s1)	# 0x5c: lw a2, 0x4(s1) *)
  ; SHIFTIOP (bv.of_Z 1) A3 A0 RISCV_SRLI   (* srli	a0, a3, 1	# 0x60: srli a0, a3, 0x1 *)
  ; SHIFTIOP (bv.of_Z 31) A3 A3 RISCV_SLLI   (* slli	a3, a3, 31	# 0x64: slli a3, a3, 0x1f *)
  ; RTYPE A1 A3 A1 RISCV_OR   (* or	a1, a3, a1	# 0x68: or a1, a3, a1 *)
  ; ITYPE (bv.of_Z 20) X2 A3 RISCV_ADDI   (* addi	a3, sp, 20	# 0x6c: addi a3, sp, 0x14 *)
  ; RISCV_JAL (bv.of_Z 580) X1   (* jal	L_2b4	# 0x70: jal 0x2b4 <br_divrem> *)
  ; LOAD (bv.of_Z 20) X2 A0 false WORD   (* lw	a0, 20(sp)	# 0x74: lw a0, 0x14(sp) *)
  ; STORE (bv.of_Z 4) A0 S0 WORD   (* sw	a0, 4(s0)	# 0x78: sw a0, 0x4(s0) *)
  ; RISCV_JAL (bv.of_Z 508) X0   (* j	L_278	# 0x7c: j 0x278 <.LBB0_11> *)
  ; ITYPE (bv.of_Z 0) A1 S9 RISCV_ADDI   (* mv	s9, a1	# 0x80: mv s9, a1 *)
  ; UTYPE (bv.of_Z 524288) S5 RISCV_LUI   (* lui	s5, 524288	# 0x84: lui s5, 0x80000 *)
  ; ITYPE (bv.of_Z 31) A2 S4 RISCV_ADDI   (* addi	s4, a2, 31	# 0x88: addi s4, a2, 0x1f *)
  ; SHIFTIOP (bv.of_Z 5) S4 S6 RISCV_SRLI   (* srli	s6, s4, 5	# 0x8c: srli s6, s4, 0x5 *)
  ; SHIFTIOP (bv.of_Z 2) S6 S6 RISCV_SLLI   (* slli	s6, s6, 2	# 0x90: slli s6, s6, 0x2 *)
  ; RTYPE S6 S0 S11 RISCV_ADD   (* add	s11, s0, s6	# 0x94: add s11, s0, s6 *)
  ; LOAD (bv.of_Z 0) S11 S8 false WORD   (* lw	s8, 0(s11)	# 0x98: lw s8, 0x0(s11) *)
  ; ITYPE (bv.of_Z (-1)) S5 S5 RISCV_ADDI   (* addi	s5, s5, -1	# 0x9c: addi s5, s5, -0x1 *)
  ; ITYPE (bv.of_Z 31) A2 S10 RISCV_ANDI   (* andi	s10, a2, 31	# 0xa0: andi s10, a2, 0x1f *)
  ; ITYPE (bv.of_Z 4) S0 S2 RISCV_ADDI   (* addi	s2, s0, 4	# 0xa4: addi s2, s0, 0x4 *)
  ; STORE (bv.of_Z 16) S8 X2 WORD   (* sw	s8, 16(sp)	# 0xa8: sw s8, 0x10(sp) *)
  ; BTYPE (bv.of_Z 124) X0 S10 RISCV_BEQ   (* beqz	s10, L_128	# 0xac: beqz s10, 0x128 <.LBB0_5> *)
  ; ITYPE (bv.of_Z (-4)) S6 S3 RISCV_ADDI   (* addi	s3, s6, -4	# 0xb0: addi s3, s6, -0x4 *)
  ; RTYPE S3 S0 S7 RISCV_ADD   (* add	s7, s0, s3	# 0xb4: add s7, s0, s3 *)
  ; LOAD (bv.of_Z 0) S7 A0 false WORD   (* lw	a0, 0(s7)	# 0xb8: lw a0, 0x0(s7) *)
  ; STORE (bv.of_Z 12) S4 X2 WORD   (* sw	s4, 12(sp)	# 0xbc: sw s4, 0xc(sp) *)
  ; ITYPE (bv.of_Z 31) S10 S4 RISCV_XORI   (* xori	s4, s10, 31	# 0xc0: xori s4, s10, 0x1f *)
  ; RTYPE S4 S8 A1 RISCV_SLL   (* sll	a1, s8, s4	# 0xc4: sll a1, s8, s4 *)
  ; RTYPE S10 A0 A0 RISCV_SRL   (* srl	a0, a0, s10	# 0xc8: srl a0, a0, s10 *)
  ; RTYPE S5 A1 A1 RISCV_AND   (* and	a1, a1, s5	# 0xcc: and a1, a1, s5 *)
  ; RTYPE A1 A0 S8 RISCV_OR   (* or	s8, a0, a1	# 0xd0: or s8, a0, a1 *)
  ; ITYPE (bv.of_Z 8) S0 A0 RISCV_ADDI   (* addi	a0, s0, 8	# 0xd4: addi a0, s0, 0x8 *)
  ; ITYPE (bv.of_Z 0) S2 A1 RISCV_ADDI   (* mv	a1, s2	# 0xd8: mv a1, s2 *)
  ; ITYPE (bv.of_Z 0) S3 A2 RISCV_ADDI   (* mv	a2, s3	# 0xdc: mv a2, s3 *)
  ; RISCV_JAL (bv.of_Z 668) X1   (* jal	L_37c	# 0xe0: jal 0x37c <memmove> *)
  ; STORE (bv.of_Z 4) S9 S0 WORD   (* sw	s9, 4(s0)	# 0xe4: sw s9, 0x4(s0) *)
  ; LOAD (bv.of_Z 0) S11 A0 false WORD   (* lw	a0, 0(s11)	# 0xe8: lw a0, 0x0(s11) *)
  ; LOAD (bv.of_Z 0) S7 A1 false WORD   (* lw	a1, 0(s7)	# 0xec: lw a1, 0x0(s7) *)
  ; RTYPE S4 A0 A0 RISCV_SLL   (* sll	a0, a0, s4	# 0xf0: sll a0, a0, s4 *)
  ; RTYPE S10 A1 A1 RISCV_SRL   (* srl	a1, a1, s10	# 0xf4: srl a1, a1, s10 *)
  ; RTYPE S6 S1 A2 RISCV_ADD   (* add	a2, s1, s6	# 0xf8: add a2, s1, s6 *)
  ; LOAD (bv.of_Z 0) A2 A2 false WORD   (* lw	a2, 0(a2)	# 0xfc: lw a2, 0x0(a2) *)
  ; RTYPE S3 S1 S3 RISCV_ADD   (* add	s3, s1, s3	# 0x100: add s3, s1, s3 *)
  ; LOAD (bv.of_Z 0) S3 A3 false WORD   (* lw	a3, 0(s3)	# 0x104: lw a3, 0x0(s3) *)
  ; RTYPE S5 A0 A0 RISCV_AND   (* and	a0, a0, s5	# 0x108: and a0, a0, s5 *)
  ; RTYPE A1 A0 A1 RISCV_OR   (* or	a1, a0, a1	# 0x10c: or a1, a0, a1 *)
  ; RTYPE S4 A2 A0 RISCV_SLL   (* sll	a0, a2, s4	# 0x110: sll a0, a2, s4 *)
  ; LOAD (bv.of_Z 12) X2 S4 false WORD   (* lw	s4, 12(sp)	# 0x114: lw s4, 0xc(sp) *)
  ; RTYPE S10 A3 A2 RISCV_SRL   (* srl	a2, a3, s10	# 0x118: srl a2, a3, s10 *)
  ; RTYPE S5 A0 A0 RISCV_AND   (* and	a0, a0, s5	# 0x11c: and a0, a0, s5 *)
  ; RTYPE A2 A0 S3 RISCV_OR   (* or	s3, a0, a2	# 0x120: or s3, a0, a2 *)
  ; RISCV_JAL (bv.of_Z 36) X0   (* j	L_148	# 0x124: j 0x148 <.LBB0_6> *)
  ; ITYPE (bv.of_Z 8) S0 A0 RISCV_ADDI   (* addi	a0, s0, 8	# 0x128: addi a0, s0, 0x8 *)
  ; ITYPE (bv.of_Z 4) S0 A1 RISCV_ADDI   (* addi	a1, s0, 4	# 0x12c: addi a1, s0, 0x4 *)
  ; ITYPE (bv.of_Z (-4)) S6 A2 RISCV_ADDI   (* addi	a2, s6, -4	# 0x130: addi a2, s6, -0x4 *)
  ; RISCV_JAL (bv.of_Z 584) X1   (* jal	L_37c	# 0x134: jal 0x37c <memmove> *)
  ; STORE (bv.of_Z 4) S9 S0 WORD   (* sw	s9, 4(s0)	# 0x138: sw s9, 0x4(s0) *)
  ; LOAD (bv.of_Z 0) S11 A1 false WORD   (* lw	a1, 0(s11)	# 0x13c: lw a1, 0x0(s11) *)
  ; RTYPE S6 S1 A0 RISCV_ADD   (* add	a0, s1, s6	# 0x140: add a0, s1, s6 *)
  ; LOAD (bv.of_Z 0) A0 S3 false WORD   (* lw	s3, 0(a0)	# 0x144: lw s3, 0x0(a0) *)
  ; SHIFTIOP (bv.of_Z 1) S8 A0 RISCV_SRLI   (* srli	a0, s8, 1	# 0x148: srli a0, s8, 0x1 *)
  ; SHIFTIOP (bv.of_Z 31) S8 A2 RISCV_SLLI   (* slli	a2, s8, 31	# 0x14c: slli a2, s8, 0x1f *)
  ; RTYPE A1 A2 A1 RISCV_OR   (* or	a1, a2, a1	# 0x150: or a1, a2, a1 *)
  ; ITYPE (bv.of_Z 24) X2 A3 RISCV_ADDI   (* addi	a3, sp, 24	# 0x154: addi a3, sp, 0x18 *)
  ; ITYPE (bv.of_Z 0) S3 A2 RISCV_ADDI   (* mv	a2, s3	# 0x158: mv a2, s3 *)
  ; RISCV_JAL (bv.of_Z 344) X1   (* jal	L_2b4	# 0x15c: jal 0x2b4 <br_divrem> *)
  ; ITYPE (bv.of_Z 32) X0 A1 RISCV_ADDI   (* li	a1, 32	# 0x160: li a1, 0x20 *)
  ; BTYPE (bv.of_Z 16) A1 S4 RISCV_BGEU   (* bgeu	s4, a1, L_174	# 0x164: bgeu s4, a1, 0x174 <.LBB0_8> *)
  ; ITYPE (bv.of_Z 0) X0 A1 RISCV_ADDI   (* li	a1, 0	# 0x168: li a1, 0x0 *)
  ; ITYPE (bv.of_Z 1) X0 A0 RISCV_ADDI   (* li	a0, 1	# 0x16c: li a0, 0x1 *)
  ; RISCV_JAL (bv.of_Z 176) X0   (* j	L_220	# 0x170: j 0x220 <.LBB0_10> *)
  ; ITYPE (bv.of_Z 0) X0 A1 RISCV_ADDI   (* li	a1, 0	# 0x174: li a1, 0x0 *)
  ; RTYPE S3 S8 A2 RISCV_XOR   (* xor	a2, s8, s3	# 0x178: xor a2, s8, s3 *)
  ; ITYPE (bv.of_Z 1) A2 A2 RISCV_SLTIU   (* seqz	a2, a2	# 0x17c: seqz a2, a2 *)
  ; ITYPE (bv.of_Z 1) A0 A3 RISCV_SLTIU   (* seqz	a3, a0	# 0x180: seqz a3, a0 *)
  ; ITYPE (bv.of_Z (-1)) A3 A3 RISCV_ADDI   (* addi	a3, a3, -1	# 0x184: addi a3, a3, -0x1 *)
  ; ITYPE (bv.of_Z (-1)) A0 A0 RISCV_ADDI   (* addi	a0, a0, -1	# 0x188: addi a0, a0, -0x1 *)
  ; RTYPE A0 A3 A0 RISCV_AND   (* and	a0, a3, a0	# 0x18c: and a0, a3, a0 *)
  ; RTYPE S5 A0 A3 RISCV_XOR   (* xor	a3, a0, s5	# 0x190: xor a3, a0, s5 *)
  ; RTYPE A2 X0 A2 RISCV_SUB   (* neg	a2, a2	# 0x194: neg a2, a2 *)
  ; RTYPE A2 A3 A2 RISCV_AND   (* and	a2, a3, a2	# 0x198: and a2, a3, a2 *)
  ; RTYPE A0 A2 A2 RISCV_XOR   (* xor	a2, a2, a0	# 0x19c: xor a2, a2, a0 *)
  ; ITYPE (bv.of_Z 4) S1 A3 RISCV_ADDI   (* addi	a3, s1, 4	# 0x1a0: addi a3, s1, 0x4 *)
  ; RTYPE S6 S2 S6 RISCV_ADD   (* add	s6, s2, s6	# 0x1a4: add s6, s2, s6 *)
  ; ITYPE (bv.of_Z 1) X0 A0 RISCV_ADDI   (* li	a0, 1	# 0x1a8: li a0, 0x1 *)
  ; LOAD (bv.of_Z 0) A3 A4 false WORD   (* lw	a4, 0(a3)	# 0x1ac: lw a4, 0x0(a3) *)
  ; MULHU A5 A4 A2   (* mulhu	a5, a4, a2	# 0x1b0: mulhu a5, a4, a2 *)
  ; MUL A6 A4 A2   (* mul	a6, a4, a2	# 0x1b4: mul a6, a4, a2 *)
  ; RTYPE A1 A6 A1 RISCV_ADD   (* add	a1, a6, a1	# 0x1b8: add a1, a6, a1 *)
  ; RTYPE A6 A1 A6 RISCV_SLTU   (* sltu	a6, a1, a6	# 0x1bc: sltu a6, a1, a6 *)
  ; RTYPE A6 A5 A5 RISCV_ADD   (* add	a5, a5, a6	# 0x1c0: add a5, a5, a6 *)
  ; SHIFTIOP (bv.of_Z 1) A5 A5 RISCV_SLLI   (* slli	a5, a5, 1	# 0x1c4: slli a5, a5, 0x1 *)
  ; LOAD (bv.of_Z 0) S2 A6 false WORD   (* lw	a6, 0(s2)	# 0x1c8: lw a6, 0x0(s2) *)
  ; SHIFTIOP (bv.of_Z 31) A1 A7 RISCV_SRLI   (* srli	a7, a1, 31	# 0x1cc: srli a7, a1, 0x1f *)
  ; RTYPE A5 A7 A5 RISCV_OR   (* or	a5, a7, a5	# 0x1d0: or a5, a7, a5 *)
  ; RTYPE S5 A1 A1 RISCV_AND   (* and	a1, a1, s5	# 0x1d4: and a1, a1, s5 *)
  ; RTYPE A1 A6 A6 RISCV_SUB   (* sub	a6, a6, a1	# 0x1d8: sub a6, a6, a1 *)
  ; SHIFTIOP (bv.of_Z 31) A6 A1 RISCV_SRLI   (* srli	a1, a6, 31	# 0x1dc: srli a1, a6, 0x1f *)
  ; RTYPE A5 A1 A1 RISCV_ADD   (* add	a1, a1, a5	# 0x1e0: add a1, a1, a5 *)
  ; RTYPE S5 A6 A5 RISCV_AND   (* and	a5, a6, s5	# 0x1e4: and a5, a6, s5 *)
  ; STORE (bv.of_Z 0) A5 S2 WORD   (* sw	a5, 0(s2)	# 0x1e8: sw a5, 0x0(s2) *)
  ; RTYPE A5 A4 A6 RISCV_XOR   (* xor	a6, a4, a5	# 0x1ec: xor a6, a4, a5 *)
  ; ITYPE (bv.of_Z 1) A6 A6 RISCV_SLTIU   (* seqz	a6, a6	# 0x1f0: seqz a6, a6 *)
  ; RTYPE A5 A4 A5 RISCV_SUB   (* sub	a5, a4, a5	# 0x1f4: sub a5, a4, a5 *)
  ; ITYPE (bv.of_Z (-1)) A4 A4 RISCV_XORI   (* not	a4, a4	# 0x1f8: not a4, a4 *)
  ; RTYPE A4 A5 A4 RISCV_AND   (* and	a4, a5, a4	# 0x1fc: and a4, a5, a4 *)
  ; SHIFTIOP (bv.of_Z 31) A4 A4 RISCV_SRLI   (* srli	a4, a4, 31	# 0x200: srli a4, a4, 0x1f *)
  ; RTYPE A6 X0 A5 RISCV_SUB   (* neg	a5, a6	# 0x204: neg a5, a6 *)
  ; RTYPE A0 A4 A0 RISCV_XOR   (* xor	a0, a4, a0	# 0x208: xor a0, a4, a0 *)
  ; RTYPE A5 A0 A0 RISCV_AND   (* and	a0, a0, a5	# 0x20c: and a0, a0, a5 *)
  ; RTYPE A4 A0 A0 RISCV_XOR   (* xor	a0, a0, a4	# 0x210: xor a0, a0, a4 *)
  ; ITYPE (bv.of_Z 4) S2 S2 RISCV_ADDI   (* addi	s2, s2, 4	# 0x214: addi s2, s2, 0x4 *)
  ; ITYPE (bv.of_Z 4) A3 A3 RISCV_ADDI   (* addi	a3, a3, 4	# 0x218: addi a3, a3, 0x4 *)
  ; BTYPE (bv.of_Z (-112)) S6 S2 RISCV_BNE   (* bne	s2, s6, L_1ac	# 0x21c: bne s2, s6, 0x1ac <.LBB0_9> *)
  ; LOAD (bv.of_Z 16) X2 A5 false WORD   (* lw	a5, 16(sp)	# 0x220: lw a5, 0x10(sp) *)
  ; RTYPE A1 A5 A2 RISCV_SUB   (* sub	a2, a5, a1	# 0x224: sub a2, a5, a1 *)
  ; RTYPE A5 A1 A3 RISCV_XOR   (* xor	a3, a1, a5	# 0x228: xor a3, a1, a5 *)
  ; RTYPE A1 A2 A4 RISCV_XOR   (* xor	a4, a2, a1	# 0x22c: xor a4, a2, a1 *)
  ; RTYPE A3 A4 A4 RISCV_AND   (* and	a4, a4, a3	# 0x230: and a4, a4, a3 *)
  ; RTYPE A2 A4 A2 RISCV_XOR   (* xor	a2, a4, a2	# 0x234: xor a2, a4, a2 *)
  ; SHIFTIOP (bv.of_Z 31) A2 A2 RISCV_SRLI   (* srli	a2, a2, 31	# 0x238: srli a2, a2, 0x1f *)
  ; ITYPE (bv.of_Z (-1)) A2 A4 RISCV_XORI   (* not	a4, a2	# 0x23c: not a4, a2 *)
  ; RTYPE A5 A1 A1 RISCV_SUB   (* sub	a1, a1, a5	# 0x240: sub a1, a1, a5 *)
  ; RTYPE A5 A1 A5 RISCV_XOR   (* xor	a5, a1, a5	# 0x244: xor a5, a1, a5 *)
  ; RTYPE A3 A5 A3 RISCV_AND   (* and	a3, a5, a3	# 0x248: and a3, a5, a3 *)
  ; RTYPE A1 A3 A1 RISCV_XOR   (* xor	a1, a3, a1	# 0x24c: xor a1, a3, a1 *)
  ; SHIFTIOP (bv.of_Z 31) A1 A1 RISCV_SRLI   (* srli	a1, a1, 31	# 0x250: srli a1, a1, 0x1f *)
  ; RTYPE A0 A1 A0 RISCV_OR   (* or	a0, a1, a0	# 0x254: or a0, a1, a0 *)
  ; RTYPE A4 A0 S2 RISCV_AND   (* and	s2, a0, a4	# 0x258: and s2, a0, a4 *)
  ; ITYPE (bv.of_Z 0) S0 A0 RISCV_ADDI   (* mv	a0, s0	# 0x25c: mv a0, s0 *)
  ; ITYPE (bv.of_Z 0) S1 A1 RISCV_ADDI   (* mv	a1, s1	# 0x260: mv a1, s1 *)
  ; RISCV_JAL (bv.of_Z 336) X1   (* jal	L_3b4	# 0x264: jal 0x3b4 <br_i31_add> *)
  ; ITYPE (bv.of_Z 0) S0 A0 RISCV_ADDI   (* mv	a0, s0	# 0x268: mv a0, s0 *)
  ; ITYPE (bv.of_Z 0) S1 A1 RISCV_ADDI   (* mv	a1, s1	# 0x26c: mv a1, s1 *)
  ; ITYPE (bv.of_Z 0) S2 A2 RISCV_ADDI   (* mv	a2, s2	# 0x270: mv a2, s2 *)
  ; RISCV_JAL (bv.of_Z 436) X1   (* jal	L_428	# 0x274: jal 0x428 <br_i31_sub> *)
  ; LOAD (bv.of_Z 76) X2 X1 false WORD   (* lw	ra, 76(sp)	# 0x278: lw ra, 0x4c(sp) *)
  ; LOAD (bv.of_Z 72) X2 S0 false WORD   (* lw	s0, 72(sp)	# 0x27c: lw s0, 0x48(sp) *)
  ; LOAD (bv.of_Z 68) X2 S1 false WORD   (* lw	s1, 68(sp)	# 0x280: lw s1, 0x44(sp) *)
  ; LOAD (bv.of_Z 64) X2 S2 false WORD   (* lw	s2, 64(sp)	# 0x284: lw s2, 0x40(sp) *)
  ; LOAD (bv.of_Z 60) X2 S3 false WORD   (* lw	s3, 60(sp)	# 0x288: lw s3, 0x3c(sp) *)
  ; LOAD (bv.of_Z 56) X2 S4 false WORD   (* lw	s4, 56(sp)	# 0x28c: lw s4, 0x38(sp) *)
  ; LOAD (bv.of_Z 52) X2 S5 false WORD   (* lw	s5, 52(sp)	# 0x290: lw s5, 0x34(sp) *)
  ; LOAD (bv.of_Z 48) X2 S6 false WORD   (* lw	s6, 48(sp)	# 0x294: lw s6, 0x30(sp) *)
  ; LOAD (bv.of_Z 44) X2 S7 false WORD   (* lw	s7, 44(sp)	# 0x298: lw s7, 0x2c(sp) *)
  ; LOAD (bv.of_Z 40) X2 S8 false WORD   (* lw	s8, 40(sp)	# 0x29c: lw s8, 0x28(sp) *)
  ; LOAD (bv.of_Z 36) X2 S9 false WORD   (* lw	s9, 36(sp)	# 0x2a0: lw s9, 0x24(sp) *)
  ; LOAD (bv.of_Z 32) X2 S10 false WORD   (* lw	s10, 32(sp)	# 0x2a4: lw s10, 0x20(sp) *)
  ; LOAD (bv.of_Z 28) X2 S11 false WORD   (* lw	s11, 28(sp)	# 0x2a8: lw s11, 0x1c(sp) *)
  ; ITYPE (bv.of_Z 80) X2 X2 RISCV_ADDI   (* addi	sp, sp, 80	# 0x2ac: addi sp, sp, 0x50 *)
  ; RISCV_JALR (bv.of_Z 0) X1 X0   (* ret		# 0x2b0: ret *)
  ; ITYPE (bv.of_Z 0) X0 A4 RISCV_ADDI   (* li	a4, 0	# 0x2b4: li a4, 0x0 *)
  ; RTYPE A2 A0 A5 RISCV_XOR   (* xor	a5, a0, a2	# 0x2b8: xor a5, a0, a2 *)
  ; ITYPE (bv.of_Z 1) A5 A5 RISCV_SLTIU   (* seqz	a5, a5	# 0x2bc: seqz a5, a5 *)
  ; ITYPE (bv.of_Z (-1)) A5 A5 RISCV_ADDI   (* addi	a5, a5, -1	# 0x2c0: addi a5, a5, -0x1 *)
  ; RTYPE A0 A5 A0 RISCV_AND   (* and	a0, a5, a0	# 0x2c4: and a0, a5, a0 *)
  ; ITYPE (bv.of_Z 32) X0 A5 RISCV_ADDI   (* li	a5, 32	# 0x2c8: li a5, 0x20 *)
  ; ITYPE (bv.of_Z 1) X0 A6 RISCV_ADDI   (* li	a6, 1	# 0x2cc: li a6, 0x1 *)
  ; ITYPE (bv.of_Z 1) X0 A7 RISCV_ADDI   (* li	a7, 1	# 0x2d0: li a7, 0x1 *)
  ; ITYPE (bv.of_Z (-1)) A5 A5 RISCV_ADDI   (* addi	a5, a5, -1	# 0x2d4: addi a5, a5, -0x1 *)
  ; RTYPE A7 A0 T0 RISCV_SLL   (* sll	t0, a0, a7	# 0x2d8: sll t0, a0, a7 *)
  ; RTYPE A5 A1 T1 RISCV_SRL   (* srl	t1, a1, a5	# 0x2dc: srl t1, a1, a5 *)
  ; RTYPE T1 T0 T0 RISCV_OR   (* or	t0, t0, t1	# 0x2e0: or t0, t0, t1 *)
  ; RTYPE A2 T0 T1 RISCV_SUB   (* sub	t1, t0, a2	# 0x2e4: sub t1, t0, a2 *)
  ; RTYPE A2 T0 T0 RISCV_XOR   (* xor	t0, t0, a2	# 0x2e8: xor t0, t0, a2 *)
  ; RTYPE A2 T1 T2 RISCV_XOR   (* xor	t2, t1, a2	# 0x2ec: xor t2, t1, a2 *)
  ; RTYPE T0 T2 T0 RISCV_AND   (* and	t0, t2, t0	# 0x2f0: and t0, t2, t0 *)
  ; RTYPE T1 T0 T0 RISCV_XOR   (* xor	t0, t0, t1	# 0x2f4: xor t0, t0, t1 *)
  ; ITYPE (bv.of_Z (-1)) T0 T0 RISCV_XORI   (* not	t0, t0	# 0x2f8: not t0, t0 *)
  ; SHIFTIOP (bv.of_Z 31) T0 T0 RISCV_SRLI   (* srli	t0, t0, 31	# 0x2fc: srli t0, t0, 0x1f *)
  ; RTYPE A5 A0 T2 RISCV_SRL   (* srl	t2, a0, a5	# 0x300: srl t2, a0, a5 *)
  ; RTYPE T0 T2 T0 RISCV_OR   (* or	t0, t2, t0	# 0x304: or t0, t2, t0 *)
  ; RTYPE A7 T1 T1 RISCV_SRL   (* srl	t1, t1, a7	# 0x308: srl t1, t1, a7 *)
  ; RTYPE A5 A2 T2 RISCV_SLL   (* sll	t2, a2, a5	# 0x30c: sll t2, a2, a5 *)
  ; RTYPE T2 A1 T2 RISCV_SUB   (* sub	t2, a1, t2	# 0x310: sub t2, a1, t2 *)
  ; RTYPE T0 X0 T3 RISCV_SUB   (* neg	t3, t0	# 0x314: neg t3, t0 *)
  ; RTYPE A0 T1 T1 RISCV_XOR   (* xor	t1, t1, a0	# 0x318: xor t1, t1, a0 *)
  ; RTYPE T3 T1 T1 RISCV_AND   (* and	t1, t1, t3	# 0x31c: and t1, t1, t3 *)
  ; RTYPE A0 T1 A0 RISCV_XOR   (* xor	a0, t1, a0	# 0x320: xor a0, t1, a0 *)
  ; RTYPE A1 T2 T1 RISCV_XOR   (* xor	t1, t2, a1	# 0x324: xor t1, t2, a1 *)
  ; RTYPE T3 T1 T1 RISCV_AND   (* and	t1, t1, t3	# 0x328: and t1, t1, t3 *)
  ; RTYPE A1 T1 A1 RISCV_XOR   (* xor	a1, t1, a1	# 0x32c: xor a1, t1, a1 *)
  ; RTYPE A5 T0 T0 RISCV_SLL   (* sll	t0, t0, a5	# 0x330: sll t0, t0, a5 *)
  ; RTYPE A4 T0 A4 RISCV_OR   (* or	a4, t0, a4	# 0x334: or a4, t0, a4 *)
  ; ITYPE (bv.of_Z 1) A7 A7 RISCV_ADDI   (* addi	a7, a7, 1	# 0x338: addi a7, a7, 0x1 *)
  ; BTYPE (bv.of_Z (-104)) A5 A6 RISCV_BLTU   (* bltu	a6, a5, L_2d4	# 0x33c: bltu a6, a5, 0x2d4 <.LBB0_1> *)
  ; RTYPE A2 A1 A5 RISCV_SUB   (* sub	a5, a1, a2	# 0x340: sub a5, a1, a2 *)
  ; RTYPE A2 A1 A6 RISCV_XOR   (* xor	a6, a1, a2	# 0x344: xor a6, a1, a2 *)
  ; RTYPE A2 A5 A2 RISCV_XOR   (* xor	a2, a5, a2	# 0x348: xor a2, a5, a2 *)
  ; RTYPE A6 A2 A2 RISCV_AND   (* and	a2, a2, a6	# 0x34c: and a2, a2, a6 *)
  ; RTYPE A5 A2 A2 RISCV_XOR   (* xor	a2, a2, a5	# 0x350: xor a2, a2, a5 *)
  ; ITYPE (bv.of_Z (-1)) A2 A2 RISCV_XORI   (* not	a2, a2	# 0x354: not a2, a2 *)
  ; SHIFTIOP (bv.of_Z 31) A2 A2 RISCV_SRLI   (* srli	a2, a2, 31	# 0x358: srli a2, a2, 0x1f *)
  ; RTYPE A2 A0 A2 RISCV_OR   (* or	a2, a0, a2	# 0x35c: or a2, a0, a2 *)
  ; RTYPE A4 A2 A0 RISCV_OR   (* or	a0, a2, a4	# 0x360: or a0, a2, a4 *)
  ; RTYPE A2 X0 A2 RISCV_SUB   (* neg	a2, a2	# 0x364: neg a2, a2 *)
  ; RTYPE A1 A5 A5 RISCV_XOR   (* xor	a5, a5, a1	# 0x368: xor a5, a5, a1 *)
  ; RTYPE A2 A5 A2 RISCV_AND   (* and	a2, a5, a2	# 0x36c: and a2, a5, a2 *)
  ; RTYPE A1 A2 A1 RISCV_XOR   (* xor	a1, a2, a1	# 0x370: xor a1, a2, a1 *)
  ; STORE (bv.of_Z 0) A1 A3 WORD   (* sw	a1, 0(a3)	# 0x374: sw a1, 0x0(a3) *)
  ; RISCV_JALR (bv.of_Z 0) X1 X0   (* ret		# 0x378: ret *)
  ; BTYPE (bv.of_Z 52) X0 A2 RISCV_BEQ   (* beqz	a2, L_3b0	# 0x37c: beqz a2, 0x3b0 <.Ldone> *)
  ; ITYPE (bv.of_Z 0) A0 A4 RISCV_ADDI   (* mv	a4, a0	# 0x380: mv a4, a0 *)
  ; ITYPE (bv.of_Z 1) X0 A3 RISCV_ADDI   (* li	a3, 1	# 0x384: li a3, 0x1 *)
  ; BTYPE (bv.of_Z 24) A1 A0 RISCV_BLTU   (* bltu	a0, a1, L_3a0	# 0x388: bltu a0, a1, 0x3a0 <.Lcopy> *)
  ; ITYPE (bv.of_Z (-1)) X0 A3 RISCV_ADDI   (* li	a3, -1	# 0x38c: li a3, -0x1 *)
  ; RTYPE A2 A4 A4 RISCV_ADD   (* add	a4, a4, a2	# 0x390: add a4, a4, a2 *)
  ; RTYPE A2 A1 A1 RISCV_ADD   (* add	a1, a1, a2	# 0x394: add a1, a1, a2 *)
  ; RTYPE A3 A4 A4 RISCV_ADD   (* add	a4, a4, a3	# 0x398: add a4, a4, a3 *)
  ; RTYPE A3 A1 A1 RISCV_ADD   (* add	a1, a1, a3	# 0x39c: add a1, a1, a3 *)
  ; LOAD (bv.of_Z 0) A1 A5 true BYTE   (* lbu	a5, 0(a1)	# 0x3a0: lbu a5, 0x0(a1) *)
  ; ITYPE (bv.of_Z (-1)) A2 A2 RISCV_ADDI   (* addi	a2, a2, -1	# 0x3a4: addi a2, a2, -0x1 *)
  ; STORE (bv.of_Z 0) A5 A4 BYTE   (* sb	a5, 0(a4)	# 0x3a8: sb a5, 0x0(a4) *)
  ; BTYPE (bv.of_Z (-20)) X0 A2 RISCV_BNE   (* bnez	a2, L_398	# 0x3ac: bnez a2, 0x398 <.Lincrement> *)
  ; RISCV_JALR (bv.of_Z 0) X1 X0   (* ret		# 0x3b0: ret *)
  ; ITYPE (bv.of_Z 0) A0 A3 RISCV_ADDI   (* mv	a3, a0	# 0x3b4: mv a3, a0 *)
  ; LOAD (bv.of_Z 0) A0 A0 false WORD   (* lw	a0, 0(a0)	# 0x3b8: lw a0, 0x0(a0) *)
  ; ITYPE (bv.of_Z 63) A0 A4 RISCV_ADDI   (* addi	a4, a0, 63	# 0x3bc: addi a4, a0, 0x3f *)
  ; ITYPE (bv.of_Z 64) X0 A0 RISCV_ADDI   (* li	a0, 64	# 0x3c0: li a0, 0x40 *)
  ; BTYPE (bv.of_Z 92) A0 A4 RISCV_BLTU   (* bltu	a4, a0, L_420	# 0x3c4: bltu a4, a0, 0x420 <.LBB0_4> *)
  ; ITYPE (bv.of_Z 0) X0 A0 RISCV_ADDI   (* li	a0, 0	# 0x3c8: li a0, 0x0 *)
  ; SHIFTIOP (bv.of_Z 5) A4 A5 RISCV_SRLI   (* srli	a5, a4, 5	# 0x3cc: srli a5, a4, 0x5 *)
  ; RTYPE A2 X0 A2 RISCV_SUB   (* neg	a2, a2	# 0x3d0: neg a2, a2 *)
  ; ITYPE (bv.of_Z 4) A1 A4 RISCV_ADDI   (* addi	a4, a1, 4	# 0x3d4: addi a4, a1, 0x4 *)
  ; ITYPE (bv.of_Z 4) A3 A3 RISCV_ADDI   (* addi	a3, a3, 4	# 0x3d8: addi a3, a3, 0x4 *)
  ; SHIFTIOP (bv.of_Z 2) A5 A5 RISCV_SLLI   (* slli	a5, a5, 2	# 0x3dc: slli a5, a5, 0x2 *)
  ; RTYPE A5 A1 A1 RISCV_ADD   (* add	a1, a1, a5	# 0x3e0: add a1, a1, a5 *)
  ; LOAD (bv.of_Z 0) A3 A5 false WORD   (* lw	a5, 0(a3)	# 0x3e4: lw a5, 0x0(a3) *)
  ; LOAD (bv.of_Z 0) A4 A6 false WORD   (* lw	a6, 0(a4)	# 0x3e8: lw a6, 0x0(a4) *)
  ; RTYPE A0 A5 A0 RISCV_ADD   (* add	a0, a5, a0	# 0x3ec: add a0, a5, a0 *)
  ; RTYPE A6 A0 A6 RISCV_ADD   (* add	a6, a0, a6	# 0x3f0: add a6, a0, a6 *)
  ; SHIFTIOP (bv.of_Z 31) A6 A0 RISCV_SRLI   (* srli	a0, a6, 31	# 0x3f4: srli a0, a6, 0x1f *)
  ; SHIFTIOP (bv.of_Z 1) A6 A6 RISCV_SLLI   (* slli	a6, a6, 1	# 0x3f8: slli a6, a6, 0x1 *)
  ; SHIFTIOP (bv.of_Z 1) A6 A6 RISCV_SRLI   (* srli	a6, a6, 1	# 0x3fc: srli a6, a6, 0x1 *)
  ; RTYPE A5 A6 A6 RISCV_XOR   (* xor	a6, a6, a5	# 0x400: xor a6, a6, a5 *)
  ; RTYPE A2 A6 A6 RISCV_AND   (* and	a6, a6, a2	# 0x404: and a6, a6, a2 *)
  ; RTYPE A5 A6 A5 RISCV_XOR   (* xor	a5, a6, a5	# 0x408: xor a5, a6, a5 *)
  ; STORE (bv.of_Z 0) A5 A3 WORD   (* sw	a5, 0(a3)	# 0x40c: sw a5, 0x0(a3) *)
  ; ITYPE (bv.of_Z 4) A4 A4 RISCV_ADDI   (* addi	a4, a4, 4	# 0x410: addi a4, a4, 0x4 *)
  ; ITYPE (bv.of_Z 4) A3 A3 RISCV_ADDI   (* addi	a3, a3, 4	# 0x414: addi a3, a3, 0x4 *)
  ; BTYPE (bv.of_Z (-52)) A1 A4 RISCV_BNE   (* bne	a4, a1, L_3e4	# 0x418: bne a4, a1, 0x3e4 <.LBB0_2> *)
  ; RISCV_JALR (bv.of_Z 0) X1 X0   (* ret		# 0x41c: ret *)
  ; ITYPE (bv.of_Z 0) X0 A0 RISCV_ADDI   (* li	a0, 0	# 0x420: li a0, 0x0 *)
  ; RISCV_JALR (bv.of_Z 0) X1 X0   (* ret		# 0x424: ret *)
  ; LOAD (bv.of_Z 0) A0 A3 false WORD   (* lw	a3, 0(a0)	# 0x428: lw a3, 0x0(a0) *)
  ; ITYPE (bv.of_Z 63) A3 A4 RISCV_ADDI   (* addi	a4, a3, 63	# 0x42c: addi a4, a3, 0x3f *)
  ; ITYPE (bv.of_Z 64) X0 A3 RISCV_ADDI   (* li	a3, 64	# 0x430: li a3, 0x40 *)
  ; BTYPE (bv.of_Z 96) A3 A4 RISCV_BLTU   (* bltu	a4, a3, L_494	# 0x434: bltu a4, a3, 0x494 <.LBB0_4> *)
  ; ITYPE (bv.of_Z 0) X0 A3 RISCV_ADDI   (* li	a3, 0	# 0x438: li a3, 0x0 *)
  ; SHIFTIOP (bv.of_Z 5) A4 A5 RISCV_SRLI   (* srli	a5, a4, 5	# 0x43c: srli a5, a4, 0x5 *)
  ; RTYPE A2 X0 A2 RISCV_SUB   (* neg	a2, a2	# 0x440: neg a2, a2 *)
  ; ITYPE (bv.of_Z 4) A1 A4 RISCV_ADDI   (* addi	a4, a1, 4	# 0x444: addi a4, a1, 0x4 *)
  ; ITYPE (bv.of_Z 4) A0 A0 RISCV_ADDI   (* addi	a0, a0, 4	# 0x448: addi a0, a0, 0x4 *)
  ; SHIFTIOP (bv.of_Z 2) A5 A5 RISCV_SLLI   (* slli	a5, a5, 2	# 0x44c: slli a5, a5, 0x2 *)
  ; RTYPE A5 A1 A1 RISCV_ADD   (* add	a1, a1, a5	# 0x450: add a1, a1, a5 *)
  ; LOAD (bv.of_Z 0) A0 A6 false WORD   (* lw	a6, 0(a0)	# 0x454: lw a6, 0x0(a0) *)
  ; LOAD (bv.of_Z 0) A4 A5 false WORD   (* lw	a5, 0(a4)	# 0x458: lw a5, 0x0(a4) *)
  ; RTYPE A3 A6 A3 RISCV_ADD   (* add	a3, a6, a3	# 0x45c: add a3, a6, a3 *)
  ; RTYPE A5 A3 A5 RISCV_SUB   (* sub	a5, a3, a5	# 0x460: sub a5, a3, a5 *)
  ; SHIFTIOP (bv.of_Z 31) A5 A3 RISCV_SRAI   (* srai	a3, a5, 31	# 0x464: srai a3, a5, 0x1f *)
  ; SHIFTIOP (bv.of_Z 1) A5 A7 RISCV_SLLI   (* slli	a7, a5, 1	# 0x468: slli a7, a5, 0x1 *)
  ; SHIFTIOP (bv.of_Z 1) A7 A7 RISCV_SRLI   (* srli	a7, a7, 1	# 0x46c: srli a7, a7, 0x1 *)
  ; RTYPE A6 A7 A7 RISCV_XOR   (* xor	a7, a7, a6	# 0x470: xor a7, a7, a6 *)
  ; RTYPE A2 A7 A7 RISCV_AND   (* and	a7, a7, a2	# 0x474: and a7, a7, a2 *)
  ; RTYPE A6 A7 A6 RISCV_XOR   (* xor	a6, a7, a6	# 0x478: xor a6, a7, a6 *)
  ; STORE (bv.of_Z 0) A6 A0 WORD   (* sw	a6, 0(a0)	# 0x47c: sw a6, 0x0(a0) *)
  ; ITYPE (bv.of_Z 4) A4 A4 RISCV_ADDI   (* addi	a4, a4, 4	# 0x480: addi a4, a4, 0x4 *)
  ; ITYPE (bv.of_Z 4) A0 A0 RISCV_ADDI   (* addi	a0, a0, 4	# 0x484: addi a0, a0, 0x4 *)
  ; BTYPE (bv.of_Z (-52)) A1 A4 RISCV_BNE   (* bne	a4, a1, L_454	# 0x488: bne a4, a1, 0x454 <.LBB0_2> *)
  ; SHIFTIOP (bv.of_Z 31) A5 A0 RISCV_SRLI   (* srli	a0, a5, 31	# 0x48c: srli a0, a5, 0x1f *)
  ; RISCV_JALR (bv.of_Z 0) X1 X0   (* ret		# 0x490: ret *)
  ; ITYPE (bv.of_Z 0) X0 A0 RISCV_ADDI   (* li	a0, 0	# 0x494: li a0, 0x0 *)
  ; RISCV_JALR (bv.of_Z 0) X1 X0   (* ret		# 0x498: ret *)
  ].

Definition ms_instrs : list AST := List.skipn 2 msm_instrs.

(* the callee blocks' code is the linked code at their indices *)
Example ms_slice_divrem : List.firstn (length divrem_instrs) (List.skipn 171 ms_instrs) = divrem_instrs
  := eq_refl.
Example ms_slice_memmove : List.firstn (length memmove_instrs) (List.skipn 221 ms_instrs) = memmove_instrs
  := eq_refl.
Example ms_slice_add : List.firstn (length add_instrs) (List.skipn 235 ms_instrs) = add_instrs
  := eq_refl.
Example ms_slice_sub : List.skipn 264 ms_instrs = sub_instrs := eq_refl.

(* ------------------------------------------------------------------------ *)
(* 1. THE Q-LOOP (105..133) -- muladd's loop I, as compiled here: x pointer *)
(*    S2 (private), m pointer A3, latch S6 = the end of x, exit +116.       *)
(*    Each trip: x[i] := (x[i] - (q*m[i] + cc)) & 0x7FFFFFFF, and tb, the   *)
(*    branch-free comparison x[i] vs m[i] (the unmodified build branches   *)
(*    here: `beq a4, a7`, D7).                                               *)
(* ------------------------------------------------------------------------ *)
Definition q_loop_instrs : list AST := List.firstn 29 (List.skipn 105 ms_instrs).

(* the q (A2), the carry cc (A1), tb (A0), the mask (S5), temporaries A4..A7
   -- all secret *)
Definition q_scratch {Σ} : Assertion Σ :=
  ( asn.exist "v1" ty_xlenbits (A0 ↦ᵣ term_var "v1")
    ∗ asn.exist "v2" ty_xlenbits (A1 ↦ᵣ term_var "v2")
    ∗ asn.exist "v3" ty_xlenbits (A2 ↦ᵣ term_var "v3")
    ∗ asn.exist "v4" ty_xlenbits (A4 ↦ᵣ term_var "v4")
    ∗ asn.exist "v5" ty_xlenbits (A5 ↦ᵣ term_var "v5")
    ∗ asn.exist "v6" ty_xlenbits (A6 ↦ᵣ term_var "v6")
    ∗ asn.exist "v7" ty_xlenbits (A7 ↦ᵣ term_var "v7")
    ∗ asn.exist "v8" ty_xlenbits (S5 ↦ᵣ term_var "v8") )%asn.

Definition lnQ (ta tb : string) : LoopN :=
  MkLoopN S2 A3 S6 true q_loop_instrs 116 35 tb ta.

Lemma valid_q_loop : cfg_vc_loop (lnBlk (lnQ "va" "vb") (@q_scratch)) (ln_annot (lnQ "va" "vb")).
Proof. Time solve_mb_vc. Qed.

(* ------------------------------------------------------------------------ *)
(* 2. SHARED VOCABULARY FOR THE SEGMENTS                                    *)
(* ------------------------------------------------------------------------ *)
(* x's limbs (tag "va") and m's (tag "vb") in muladd's OWN spelling:        *)
(* mlen = (h+31)>>5 words from p+4 to p+4+(mlen<<2), so a top limb taken    *)
(* by take_last sits at p+(mlen<<2), the address the code loads             *)
(* (s11 = x + s6, s1 + s6).  add/sub's spelling (t_limbs/t_end, (h+63)>>5)  *)
(* differs by a non-ring fact; their block consumes in T leave it to       *)
(* bv_lin.                                                                  *)
Definition ms_mlen {Σ} (h : Term Σ ty_xlenbits) : Term Σ ty_xlenbits :=
  term_binop bop.shiftr
    (term_binop bop.bvadd h (term_val ty_xlenbits (bv.of_N 31)))
    (term_val (ty.bvec 5) (bv.of_N 5)).
Definition ms_mlen4 {Σ} (h : Term Σ ty_xlenbits) : Term Σ ty_xlenbits :=
  term_binop bop.shiftl (ms_mlen h) (term_val (ty.bvec 5) (bv.of_N 2)).
Definition ms_limbs {Σ} (t : string) (p h : Term Σ ty_xlenbits) (v : Term Σ (clemv_ty 4))
    : Assertion Σ :=
  clem_arrv 4 4 t (t_off4 p) (ms_mlen h) (term_binop bop.bvadd (t_off4 p) (ms_mlen4 h)) v.

(* a frame cell at sp + k, any value, in range (gen_data_at's cell form) *)
Definition ms_cell {Σ} (sp : Term Σ ty_xlenbits) (k : Z) : Assertion Σ :=
  let a' : Term (Σ ▻ "mv"∷ty_xlenbits) ty_xlenbits :=
    subst (t_add sp k) (sub_wk1 (b := "mv"∷ty_xlenbits)) in
  ( asn.exist "mv" ty_xlenbits (a' ↦ₘ term_var "mv")
    ∗ asn_in_range_at (t_add sp k) )%asn.

(* ------------------------------------------------------------------------ *)
(* 3. SEGMENT S (20..29, exit 156): h <= 31, x one limb.                    *)
(*    x[1] := br_divrem(x[1] >> 1, (x[1] << 31) | z, m[1], sp+20) rem.      *)
(*    Auto-open takes x[1] and m[1]; auto-close folds them back.           *)
(* ------------------------------------------------------------------------ *)
(* Truncated to the reachable code plus divrem's (function 20..220): every
   table entry costs, executed or not (diagnostics/table-entry-cost.md), and
   blk_code_in only needs the block's own code in the table. *)
Definition msS_instrs : list AST := List.firstn 201 (List.skipn 20 ms_instrs).

Definition msSCtx : LCtx :=
  ["q"∷ty_xlenbits; "sp"∷ty_xlenbits; "x"∷ty_xlenbits; "m"∷ty_xlenbits;
   "h"∷ty_xlenbits; "VX"∷clemv_ty 4; "VM"∷clemv_ty 4].

(* z (A1), the return-address register and the scratch S and divrem write *)
Definition msS_regs : list reg_spec_rel :=
  [ (X1, Secret); (A0, Secret); (A1, Secret); (A2, Secret); (A3, Secret)
  ; (A4, Secret); (A5, Secret); (A6, Secret); (A7, Secret)
  ; (T0, Secret); (T1, Secret); (T2, Secret); (T3, Secret) ].

Definition msS_pre : Assertion (msSCtx ▻ "a"∷ty_xlenbits) :=
  ( X2 ↦ᵣ term_var "sp" ∗ secLeakvar "sp"
    ∗ S0 ↦ᵣ term_var "x" ∗ secLeakvar "x"
    ∗ S1 ↦ᵣ term_var "m" ∗ secLeakvar "m"
    ∗ ms_cell (term_var "sp") 20
    ∗ ms_limbs "va" (term_var "x") (term_var "h") (term_var "VX")
    ∗ ms_limbs "vb" (term_var "m") (term_var "h") (term_var "VM")
    ∗ secLeakvar "h"
    ∗ asn.formula (formula_relop bop.bvult (term_val ty_xlenbits bv.zero) (term_var "h"))
    ∗ asn.formula (formula_relop bop.bvult (term_var "h") (term_val ty_xlenbits (bv.of_N 32))) )%asn.

Definition msS_post : Assertion (msSCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( X2 ↦ᵣ term_var "sp" ∗ S0 ↦ᵣ term_var "x" ∗ S1 ↦ᵣ term_var "m"
    ∗ ms_cell (term_var "sp") 20
    ∗ asn.exist "VX'" (clemv_ty 4)
        (ms_limbs "va" (term_var "x") (term_var "h") (term_var "VX'"))
    ∗ ms_limbs "vb" (term_var "m") (term_var "h") (term_var "VM")
    (* the scratch back, any value: the caller (RsaMuladdFn) keeps it *)
    ∗ gen_regs_at (term_var "a") msS_regs )%asn.

Definition msSSpec : SegSpec msSCtx [ctx] :=
  MkSegSpec "q" (ExitOff 544) msS_instrs 20 msS_regs msS_pre msS_post.
Definition msSRec : @CFGVerifierContract msSCtx := ss_contract msSSpec.
Definition msSBlk : BlkAnnot := ss_blk msSSpec.

Definition msS_annot : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before := nil ; ai_instr := ins ; ai_ghost_after := nil
               ; ai_block := if Nat.eqb i 151 then Some divremBlk else None |})
    (List.combine (List.seq 0 (length msS_instrs)) msS_instrs).

Example msS_lint : (unbare_exists msS_pre, unbare_exists msS_post) = ([], []) := eq_refl.

Lemma valid_msS : cfg_vc_loop (selfBlk msSRec) msS_annot.
Proof. Time solve_mb_vc. Qed.

(* ------------------------------------------------------------------------ *)
(* 4. SEGMENT T (134..155, exit 156): the correction.                       *)
(*    tb (A0) and cc (A1) from the q-loop, hi from 16(sp); then             *)
(*    br_i31_add(x, m, under) and br_i31_sub(x, m, over).  The code runs    *)
(*    to the function's end: add (235..263) and sub (264..294) are blocks   *)
(*    whose code must be in this table.                                     *)
(* ------------------------------------------------------------------------ *)
Definition msT_instrs : list AST := List.skipn 134 ms_instrs.

Definition msTCtx : LCtx :=
  ["q"∷ty_xlenbits; "sp"∷ty_xlenbits; "x"∷ty_xlenbits; "m"∷ty_xlenbits;
   "h"∷ty_xlenbits; "VX"∷clemv_ty 4; "VM"∷clemv_ty 4].

(* tb (A0), cc (A1); the return-address register; the scratch add/sub
   write; S2 (over) *)
Definition msT_regs : list reg_spec_rel :=
  [ (X1, Secret); (A0, Secret); (A1, Secret); (A2, Secret); (A3, Secret)
  ; (A4, Secret); (A5, Secret); (A6, Secret); (A7, Secret); (S2, Secret) ].

Definition msT_pre : Assertion (msTCtx ▻ "a"∷ty_xlenbits) :=
  ( X2 ↦ᵣ term_var "sp" ∗ secLeakvar "sp"
    ∗ S0 ↦ᵣ term_var "x" ∗ secLeakvar "x"
    ∗ S1 ↦ᵣ term_var "m" ∗ secLeakvar "m"
    ∗ ms_cell (term_var "sp") 16
    ∗ term_var "x" ↦ₘ term_var "h"
    ∗ ms_limbs "va" (term_var "x") (term_var "h") (term_var "VX")
    ∗ ms_limbs "vb" (term_var "m") (term_var "h") (term_var "VM")
    ∗ secLeakvar "h"
    ∗ asn.formula (formula_relop bop.bvult (term_val ty_xlenbits bv.zero) (term_var "h"))
    ∗ asn.formula (formula_relop bop.bvult (term_var "h") (term_val ty_xlenbits (bv.of_N 65536)))
    ∗ asn.formula (formula_relop bop.le
        (term_binop bop.plus (term_unop uop.unsigned (term_var "x")) (term_val ty.int 4%Z))
        (term_val ty.int (Z.of_N maxAddr))) )%asn.

Definition msT_post : Assertion (msTCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( X2 ↦ᵣ term_var "sp" ∗ S0 ↦ᵣ term_var "x" ∗ S1 ↦ᵣ term_var "m"
    ∗ ms_cell (term_var "sp") 16
    ∗ term_var "x" ↦ₘ term_var "h"
    ∗ asn.exist "VX'" (clemv_ty 4)
        (ms_limbs "va" (term_var "x") (term_var "h") (term_var "VX'"))
    ∗ ms_limbs "vb" (term_var "m") (term_var "h") (term_var "VM")
    ∗ gen_regs_at (term_var "a") msT_regs )%asn.

Definition msTSpec : SegSpec msTCtx [ctx] :=
  MkSegSpec "q" (ExitOff 88) msT_instrs 30 msT_regs msT_pre msT_post.
Definition msTRec : @CFGVerifierContract msTCtx := ss_contract msTSpec.
Definition msTBlk : BlkAnnot := ss_blk msTSpec.

Definition msT_annot : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before := nil ; ai_instr := ins ; ai_ghost_after := nil
               ; ai_block := if Nat.eqb i 101 then Some (addBlk "va" "vb")
                             else if Nat.eqb i 130 then Some (subBlk "va" "vb")
                             else None |})
    (List.combine (List.seq 0 (length msT_instrs)) msT_instrs).

Example msT_lint : (unbare_exists msT_pre, unbare_exists msT_post) = ([], []) := eq_refl.

Lemma valid_msT : cfg_vc_loop (selfBlk msTRec) msT_annot.
Proof. Time solve_mb_vc. Qed.

(* NEGATIVE CONTROL: a post claiming x's limbs UNCHANGED (VX) is rejected --
   the add/sub blocks' writes are tracked, the post is not vacuous (13.6 s). *)
Definition msT_post_same : Assertion (msTCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( X2 ↦ᵣ term_var "sp" ∗ S0 ↦ᵣ term_var "x" ∗ S1 ↦ᵣ term_var "m"
    ∗ ms_cell (term_var "sp") 16
    ∗ term_var "x" ↦ₘ term_var "h"
    ∗ ms_limbs "va" (term_var "x") (term_var "h") (term_var "VX")
    ∗ ms_limbs "vb" (term_var "m") (term_var "h") (term_var "VM")
    ∗ gen_regs_at (term_var "a") msT_regs )%asn.
Definition msTSameSpec : SegSpec msTCtx [ctx] :=
  MkSegSpec "q" (ExitOff 88) msT_instrs 30 msT_regs msT_pre msT_post_same.

Goal cfg_vc_loop (selfBlk (ss_contract msTSameSpec)) msT_annot.
Proof. Fail solve_mb_vc. Abort.
