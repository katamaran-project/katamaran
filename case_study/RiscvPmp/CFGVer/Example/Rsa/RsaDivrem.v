(* ========================================================================= *)
(* Example/Rsa/RsaDivrem.v -- PLAN-rsa.md Phase 4a: BearSSL's br_divrem     *)
(* (src/int/i32_div32.c) as a FUNCTION contract.  LIGHT, VCs only.          *)
(*                                                                           *)
(*   0:  jal ra, br_divrem       the harness: call once,                     *)
(*   4:  j   _etext              then leave at the fall-through end (208)    *)
(*   8:  br_divrem               hi = MUX(EQ(hi,d), 0, hi); its k-loop at    *)
(*                               +32..+136 (31 trips, branch-free body);     *)
(*                               the last bit; *r = remainder; ret           *)
(*                                                                           *)
(* The loop is muladd's loop G (Muladd/MuladdParamLoopG.v, the LTO build's   *)
(* inlined copy) under a register renaming: k = A5, j = A7, the pinned 1 =  *)
(* A6, d = A2, q = A4, hi = A0, lo = A1, scratch T0..T3.  ONE difference:  *)
(* G had d PUBLIC (m was public there); in RSA d is the secret prime's top  *)
(* limb, and nothing branches on it, so here d is secret.                    *)
(*                                                                           *)
(* Identical in the unmodified and hardened builds.                         *)
(* Instructions: listings/hardened/i32_div32.s assembled (clang -c, rv32im) *)
(* + tools/bearssl/spike/harness_divrem.s, `ld.lld --relax -Ttext=0`,       *)
(* `llvm-objdump-18 -d --no-show-raw-insn`, `asm_to_ast.py --objdump        *)
(* --tables-aliases --name drf`.  Regenerate, do not edit.                  *)
(* ========================================================================= *)
From Katamaran Require Import RiscvPmp.CFGVer.Example.Prelude.
From Katamaran Require Import RiscvPmp.CFGVer.GenSegment.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamClose.

Definition drf_instrs : list AST :=
  [ RISCV_JAL (bv.of_Z 8) X1   (* jal	L_8	# 0x0: jal 0x8 <br_divrem> *)
  ; RISCV_JAL (bv.of_Z 204) X0   (* j	L_d0	# 0x4: j 0xd0 <_etext> *)
  ; ITYPE (bv.of_Z 0) X0 A4 RISCV_ADDI   (* li	a4, 0	# 0x8: li a4, 0x0 *)
  ; RTYPE A2 A0 A5 RISCV_XOR   (* xor	a5, a0, a2	# 0xc: xor a5, a0, a2 *)
  ; ITYPE (bv.of_Z 1) A5 A5 RISCV_SLTIU   (* seqz	a5, a5	# 0x10: seqz a5, a5 *)
  ; ITYPE (bv.of_Z (-1)) A5 A5 RISCV_ADDI   (* addi	a5, a5, -1	# 0x14: addi a5, a5, -0x1 *)
  ; RTYPE A0 A5 A0 RISCV_AND   (* and	a0, a5, a0	# 0x18: and a0, a5, a0 *)
  ; ITYPE (bv.of_Z 32) X0 A5 RISCV_ADDI   (* li	a5, 32	# 0x1c: li a5, 0x20 *)
  ; ITYPE (bv.of_Z 1) X0 A6 RISCV_ADDI   (* li	a6, 1	# 0x20: li a6, 0x1 *)
  ; ITYPE (bv.of_Z 1) X0 A7 RISCV_ADDI   (* li	a7, 1	# 0x24: li a7, 0x1 *)
  ; ITYPE (bv.of_Z (-1)) A5 A5 RISCV_ADDI   (* addi	a5, a5, -1	# 0x28: addi a5, a5, -0x1 *)
  ; RTYPE A7 A0 T0 RISCV_SLL   (* sll	t0, a0, a7	# 0x2c: sll t0, a0, a7 *)
  ; RTYPE A5 A1 T1 RISCV_SRL   (* srl	t1, a1, a5	# 0x30: srl t1, a1, a5 *)
  ; RTYPE T1 T0 T0 RISCV_OR   (* or	t0, t0, t1	# 0x34: or t0, t0, t1 *)
  ; RTYPE A2 T0 T1 RISCV_SUB   (* sub	t1, t0, a2	# 0x38: sub t1, t0, a2 *)
  ; RTYPE A2 T0 T0 RISCV_XOR   (* xor	t0, t0, a2	# 0x3c: xor t0, t0, a2 *)
  ; RTYPE A2 T1 T2 RISCV_XOR   (* xor	t2, t1, a2	# 0x40: xor t2, t1, a2 *)
  ; RTYPE T0 T2 T0 RISCV_AND   (* and	t0, t2, t0	# 0x44: and t0, t2, t0 *)
  ; RTYPE T1 T0 T0 RISCV_XOR   (* xor	t0, t0, t1	# 0x48: xor t0, t0, t1 *)
  ; ITYPE (bv.of_Z (-1)) T0 T0 RISCV_XORI   (* not	t0, t0	# 0x4c: not t0, t0 *)
  ; SHIFTIOP (bv.of_Z 31) T0 T0 RISCV_SRLI   (* srli	t0, t0, 31	# 0x50: srli t0, t0, 0x1f *)
  ; RTYPE A5 A0 T2 RISCV_SRL   (* srl	t2, a0, a5	# 0x54: srl t2, a0, a5 *)
  ; RTYPE T0 T2 T0 RISCV_OR   (* or	t0, t2, t0	# 0x58: or t0, t2, t0 *)
  ; RTYPE A7 T1 T1 RISCV_SRL   (* srl	t1, t1, a7	# 0x5c: srl t1, t1, a7 *)
  ; RTYPE A5 A2 T2 RISCV_SLL   (* sll	t2, a2, a5	# 0x60: sll t2, a2, a5 *)
  ; RTYPE T2 A1 T2 RISCV_SUB   (* sub	t2, a1, t2	# 0x64: sub t2, a1, t2 *)
  ; RTYPE T0 X0 T3 RISCV_SUB   (* neg	t3, t0	# 0x68: neg t3, t0 *)
  ; RTYPE A0 T1 T1 RISCV_XOR   (* xor	t1, t1, a0	# 0x6c: xor t1, t1, a0 *)
  ; RTYPE T3 T1 T1 RISCV_AND   (* and	t1, t1, t3	# 0x70: and t1, t1, t3 *)
  ; RTYPE A0 T1 A0 RISCV_XOR   (* xor	a0, t1, a0	# 0x74: xor a0, t1, a0 *)
  ; RTYPE A1 T2 T1 RISCV_XOR   (* xor	t1, t2, a1	# 0x78: xor t1, t2, a1 *)
  ; RTYPE T3 T1 T1 RISCV_AND   (* and	t1, t1, t3	# 0x7c: and t1, t1, t3 *)
  ; RTYPE A1 T1 A1 RISCV_XOR   (* xor	a1, t1, a1	# 0x80: xor a1, t1, a1 *)
  ; RTYPE A5 T0 T0 RISCV_SLL   (* sll	t0, t0, a5	# 0x84: sll t0, t0, a5 *)
  ; RTYPE A4 T0 A4 RISCV_OR   (* or	a4, t0, a4	# 0x88: or a4, t0, a4 *)
  ; ITYPE (bv.of_Z 1) A7 A7 RISCV_ADDI   (* addi	a7, a7, 1	# 0x8c: addi a7, a7, 0x1 *)
  ; BTYPE (bv.of_Z (-104)) A5 A6 RISCV_BLTU   (* bltu	a6, a5, L_28	# 0x90: bltu a6, a5, 0x28 <.LBB0_1> *)
  ; RTYPE A2 A1 A5 RISCV_SUB   (* sub	a5, a1, a2	# 0x94: sub a5, a1, a2 *)
  ; RTYPE A2 A1 A6 RISCV_XOR   (* xor	a6, a1, a2	# 0x98: xor a6, a1, a2 *)
  ; RTYPE A2 A5 A2 RISCV_XOR   (* xor	a2, a5, a2	# 0x9c: xor a2, a5, a2 *)
  ; RTYPE A6 A2 A2 RISCV_AND   (* and	a2, a2, a6	# 0xa0: and a2, a2, a6 *)
  ; RTYPE A5 A2 A2 RISCV_XOR   (* xor	a2, a2, a5	# 0xa4: xor a2, a2, a5 *)
  ; ITYPE (bv.of_Z (-1)) A2 A2 RISCV_XORI   (* not	a2, a2	# 0xa8: not a2, a2 *)
  ; SHIFTIOP (bv.of_Z 31) A2 A2 RISCV_SRLI   (* srli	a2, a2, 31	# 0xac: srli a2, a2, 0x1f *)
  ; RTYPE A2 A0 A2 RISCV_OR   (* or	a2, a0, a2	# 0xb0: or a2, a0, a2 *)
  ; RTYPE A4 A2 A0 RISCV_OR   (* or	a0, a2, a4	# 0xb4: or a0, a2, a4 *)
  ; RTYPE A2 X0 A2 RISCV_SUB   (* neg	a2, a2	# 0xb8: neg a2, a2 *)
  ; RTYPE A1 A5 A5 RISCV_XOR   (* xor	a5, a5, a1	# 0xbc: xor a5, a5, a1 *)
  ; RTYPE A2 A5 A2 RISCV_AND   (* and	a2, a5, a2	# 0xc0: and a2, a5, a2 *)
  ; RTYPE A1 A2 A1 RISCV_XOR   (* xor	a1, a2, a1	# 0xc4: xor a1, a2, a1 *)
  ; STORE (bv.of_Z 0) A1 A3 WORD   (* sw	a1, 0(a3)	# 0xc8: sw a1, 0x0(a3) *)
  ; RISCV_JALR (bv.of_Z 0) X1 X0   (* ret		# 0xcc: ret *)
  ].

(* br_divrem's own code, from its first instruction (byte offset 8) *)
Definition divrem_instrs : list AST := List.skipn 2 drf_instrs.
(* its k-loop: instructions 8..34 of divrem_instrs (+32..+136) *)
Definition drl_instrs : list AST := List.firstn 27 (List.skipn 8 divrem_instrs).

(* ------------------------------------------------------------------------ *)
(* 1. THE k-LOOP (register-only, as loop G)                                  *)
(* ------------------------------------------------------------------------ *)
(* Only the code base is fixed.  The counter k (A5) changes, so it is       *)
(* existential and public; A6 is pinned to 1 (the latch bltu A6, A5); j     *)
(* (A7, a shift amount) public; d, q, hi, lo and the scratch secret.        *)
Definition drlCtx : LCtx := ["q"∷ty_xlenbits].

Definition drl_regs_with {Σ} (t7 : Assertion Σ) : Assertion Σ :=
  ( asn.exist "d" ty_xlenbits (A2 ↦ᵣ term_var "d")
    ∗ asn.exist "vq" ty_xlenbits (A4 ↦ᵣ term_var "vq")
    ∗ asn.exist "hi" ty_xlenbits (A0 ↦ᵣ term_var "hi")
    ∗ asn.exist "lo" ty_xlenbits (A1 ↦ᵣ term_var "lo")
    ∗ A6 ↦ᵣ term_val ty_xlenbits (bv.of_N 1)
    ∗ t7
    ∗ asn.exist "t0" ty_xlenbits (T0 ↦ᵣ term_var "t0")
    ∗ asn.exist "t1" ty_xlenbits (T1 ↦ᵣ term_var "t1")
    ∗ asn.exist "t2" ty_xlenbits (T2 ↦ᵣ term_var "t2")
    ∗ asn.exist "t3" ty_xlenbits (T3 ↦ᵣ term_var "t3") )%asn.

Definition drl_j_pub {Σ} : Assertion Σ :=
  asn.exist "j" ty_xlenbits (A7 ↦ᵣ term_var "j" ∗ secLeakvar "j")%asn.

Definition drl_inv_with (t7 : Assertion (drlCtx ▻ "a"∷ty_xlenbits ▻ "k"∷ty_xlenbits))
    : Assertion (drlCtx ▻ "a"∷ty_xlenbits) :=
  asn.exist "k" ty_xlenbits
  ( A5 ↦ᵣ term_var "k" ∗ secLeakvar "k" ∗ drl_regs_with t7 )%asn.

Definition drl_inv := drl_inv_with drl_j_pub.

Definition drl_post : Assertion (drlCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( asn.exist "kf" ty_xlenbits (A5 ↦ᵣ term_var "kf" ∗ secLeakvar "kf")
    ∗ drl_regs_with drl_j_pub )%asn.

Definition drlSpec_with (inv : Assertion (drlCtx ▻ "a"∷ty_xlenbits)) : SegSpec drlCtx [ctx] :=
  MkSegSpec "q" (ExitOff 108) drl_instrs 35 [] inv drl_post.
Definition drlSpec : SegSpec drlCtx [ctx] := drlSpec_with drl_inv.
Definition drlRec : @CFGVerifierContract drlCtx := ss_contract drlSpec.
Definition drlBlk : BlkAnnot := ss_blk drlSpec.

Definition drl_annot : list AnnotInstr := List.map AST_AnnotInstr drl_instrs.

Lemma valid_drl_loop : cfg_vc_loop (selfBlk drlRec) drl_annot.
Proof. Time solve_param_vc. Qed.

(* NEGATIVE CONTROL: j pinned to 1, but the body increments it *)
Goal cfg_vc_loop
  (selfBlk (ss_contract (drlSpec_with
     (drl_inv_with (A7 ↦ᵣ term_val ty_xlenbits (bv.of_N 1))%asn))))
  drl_annot.
Proof. Fail solve_param_vc. Abort.

(* ------------------------------------------------------------------------ *)
(* 2. br_divrem, ITS EXIT THE RETURN ADDRESS                                *)
(* ------------------------------------------------------------------------ *)
(* q: the code base; r: the return address; o: the remainder's out-pointer  *)
(* (A3, public); o0: the out-cell's old value.  hi, lo, d are secret and    *)
(* unnamed: the post names neither the quotient nor the remainder.          *)
Definition drfnCtx : LCtx :=
  ["q"∷ty_xlenbits; "r"∷ty_xlenbits; "o"∷ty_xlenbits; "o0"∷ty_xlenbits].

Definition drfn_pre_with (opub : bool) : Assertion (drfnCtx ▻ "a"∷ty_xlenbits) :=
  ( X1 ↦ᵣ term_var "r"
    ∗ asn.exist "hi" ty_xlenbits (A0 ↦ᵣ term_var "hi")
    ∗ asn.exist "lo" ty_xlenbits (A1 ↦ᵣ term_var "lo")
    ∗ asn.exist "d" ty_xlenbits (A2 ↦ᵣ term_var "d")
    ∗ A3 ↦ᵣ term_var "o"
    ∗ (if opub then secLeakvar "o" else ⊤%asn)
    ∗ term_var "o" ↦ₘ term_var "o0" ∗ asn_in_range_at (term_var "o") )%asn.

(* X1 and A3 unchanged, the out-cell holding SOME value (the remainder,
   secret), A0 (the quotient) and the scratch with any value *)
Definition drfn_post : Assertion (drfnCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( X1 ↦ᵣ term_var "r" ∗ A3 ↦ᵣ term_var "o"
    ∗ asn.exist "rem" ty_xlenbits (term_var "o" ↦ₘ term_var "rem")
    ∗ asn.exist "w0" ty_xlenbits (A0 ↦ᵣ term_var "w0")
    ∗ asn.exist "w1" ty_xlenbits (A1 ↦ᵣ term_var "w1")
    ∗ asn.exist "w2" ty_xlenbits (A2 ↦ᵣ term_var "w2")
    ∗ asn.exist "w4" ty_xlenbits (A4 ↦ᵣ term_var "w4")
    ∗ asn.exist "w5" ty_xlenbits (A5 ↦ᵣ term_var "w5")
    ∗ asn.exist "w6" ty_xlenbits (A6 ↦ᵣ term_var "w6")
    ∗ asn.exist "w7" ty_xlenbits (A7 ↦ᵣ term_var "w7")
    ∗ asn.exist "u0" ty_xlenbits (T0 ↦ᵣ term_var "u0")
    ∗ asn.exist "u1" ty_xlenbits (T1 ↦ᵣ term_var "u1")
    ∗ asn.exist "u2" ty_xlenbits (T2 ↦ᵣ term_var "u2")
    ∗ asn.exist "u3" ty_xlenbits (T3 ↦ᵣ term_var "u3") )%asn.

Definition drfn_regs : list reg_spec_rel :=
  [ (A4, Secret); (A5, Secret); (A6, Secret); (A7, Secret)
  ; (T0, Secret); (T1, Secret); (T2, Secret); (T3, Secret) ].

Definition drfnSpec_with (opub : bool) : SegSpec drfnCtx [ctx] :=
  MkSegSpec "q" (ExitRet "r") divrem_instrs 40 drfn_regs (drfn_pre_with opub) drfn_post.
Definition drfnSpec := drfnSpec_with true.
Definition drfnRec : @CFGVerifierContract drfnCtx := ss_contract drfnSpec.
Definition divremBlk : BlkAnnot := ss_blk drfnSpec.

(* the loop block on instruction 8 *)
Definition drfn_annot : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before := nil ; ai_instr := ins ; ai_ghost_after := nil
               ; ai_block := if Nat.eqb i 8 then Some drlBlk else None |})
    (List.combine (List.seq 0 (length divrem_instrs)) divrem_instrs).

Lemma valid_divrem : cfg_vc_loop (selfBlk drfnRec) drfn_annot.
Proof. Time solve_mb_vc. Qed.

(* NEGATIVE CONTROL: a SECRET out-pointer -- the store's address leaks *)
Goal cfg_vc_loop (selfBlk (ss_contract (drfnSpec_with false))) drfn_annot.
Proof. Fail solve_mb_vc. Abort.
