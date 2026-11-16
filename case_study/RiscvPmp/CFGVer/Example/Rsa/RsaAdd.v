(* ========================================================================= *)
(* Example/Rsa/RsaAdd.v -- PLAN-rsa.md Phase 4b: BearSSL's br_i31_add       *)
(* (src/int/i31_add.c) as a FUNCTION contract.  LIGHT, VCs only.            *)
(*                                                                           *)
(*   0:  jal ra, br_i31_add      the harness: call once,                     *)
(*   4:  j   _etext              then leave at the fall-through end (124)    *)
(*   8:  br_i31_add              (29 instrs; its word loop at +48..+100 is  *)
(*                               muladd's loop K)                            *)
(*                                                                           *)
(* The twin of RsaSpikeSub.v's br_i31_sub, tag-parametric the same way, but *)
(* compiled with another register allocation: a's pointer is copied to A3   *)
(* (A0 becomes the carry), and the carry is extracted INSIDE the loop.  So  *)
(* the loop is LoopN with x pointer A3 (sub: A0), and add never touches A7. *)
(*                                                                           *)
(* Identical in the unmodified and hardened builds (up to empty #APP).      *)
(* Instructions: listings/hardened/i31_add.s assembled (clang -c, rv32im)   *)
(* + tools/bearssl/spike/harness_add.s, `ld.lld --relax -Ttext=0`,          *)
(* `llvm-objdump-18 -d --no-show-raw-insn`, `asm_to_ast.py --objdump        *)
(* --tables-aliases --name a4b`.  Regenerate, do not edit.                  *)
(* ========================================================================= *)
From Katamaran Require Import RiscvPmp.CFGVer.Example.Prelude.
From Katamaran Require Import RiscvPmp.CFGVer.GenSegment.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamClose.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamLoopN.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaSpikeSub.

Definition a4b_instrs : list AST :=
  [ RISCV_JAL (bv.of_Z 8) X1   (* jal	L_8	# 0x0: jal 0x8 <br_i31_add> *)
  ; RISCV_JAL (bv.of_Z 120) X0   (* j	L_7c	# 0x4: j 0x7c <_etext> *)
  ; ITYPE (bv.of_Z 0) A0 A3 RISCV_ADDI   (* mv	a3, a0	# 0x8: mv a3, a0 *)
  ; LOAD (bv.of_Z 0) A0 A0 false WORD   (* lw	a0, 0(a0)	# 0xc: lw a0, 0x0(a0) *)
  ; ITYPE (bv.of_Z 63) A0 A4 RISCV_ADDI   (* addi	a4, a0, 63	# 0x10: addi a4, a0, 0x3f *)
  ; ITYPE (bv.of_Z 64) X0 A0 RISCV_ADDI   (* li	a0, 64	# 0x14: li a0, 0x40 *)
  ; BTYPE (bv.of_Z 92) A0 A4 RISCV_BLTU   (* bltu	a4, a0, L_74	# 0x18: bltu a4, a0, 0x74 <.LBB0_4> *)
  ; ITYPE (bv.of_Z 0) X0 A0 RISCV_ADDI   (* li	a0, 0	# 0x1c: li a0, 0x0 *)
  ; SHIFTIOP (bv.of_Z 5) A4 A5 RISCV_SRLI   (* srli	a5, a4, 5	# 0x20: srli a5, a4, 0x5 *)
  ; RTYPE A2 X0 A2 RISCV_SUB   (* neg	a2, a2	# 0x24: neg a2, a2 *)
  ; ITYPE (bv.of_Z 4) A1 A4 RISCV_ADDI   (* addi	a4, a1, 4	# 0x28: addi a4, a1, 0x4 *)
  ; ITYPE (bv.of_Z 4) A3 A3 RISCV_ADDI   (* addi	a3, a3, 4	# 0x2c: addi a3, a3, 0x4 *)
  ; SHIFTIOP (bv.of_Z 2) A5 A5 RISCV_SLLI   (* slli	a5, a5, 2	# 0x30: slli a5, a5, 0x2 *)
  ; RTYPE A5 A1 A1 RISCV_ADD   (* add	a1, a1, a5	# 0x34: add a1, a1, a5 *)
  ; LOAD (bv.of_Z 0) A3 A5 false WORD   (* lw	a5, 0(a3)	# 0x38: lw a5, 0x0(a3) *)
  ; LOAD (bv.of_Z 0) A4 A6 false WORD   (* lw	a6, 0(a4)	# 0x3c: lw a6, 0x0(a4) *)
  ; RTYPE A0 A5 A0 RISCV_ADD   (* add	a0, a5, a0	# 0x40: add a0, a5, a0 *)
  ; RTYPE A6 A0 A6 RISCV_ADD   (* add	a6, a0, a6	# 0x44: add a6, a0, a6 *)
  ; SHIFTIOP (bv.of_Z 31) A6 A0 RISCV_SRLI   (* srli	a0, a6, 31	# 0x48: srli a0, a6, 0x1f *)
  ; SHIFTIOP (bv.of_Z 1) A6 A6 RISCV_SLLI   (* slli	a6, a6, 1	# 0x4c: slli a6, a6, 0x1 *)
  ; SHIFTIOP (bv.of_Z 1) A6 A6 RISCV_SRLI   (* srli	a6, a6, 1	# 0x50: srli a6, a6, 0x1 *)
  ; RTYPE A5 A6 A6 RISCV_XOR   (* xor	a6, a6, a5	# 0x54: xor a6, a6, a5 *)
  ; RTYPE A2 A6 A6 RISCV_AND   (* and	a6, a6, a2	# 0x58: and a6, a6, a2 *)
  ; RTYPE A5 A6 A5 RISCV_XOR   (* xor	a5, a6, a5	# 0x5c: xor a5, a6, a5 *)
  ; STORE (bv.of_Z 0) A5 A3 WORD   (* sw	a5, 0(a3)	# 0x60: sw a5, 0x0(a3) *)
  ; ITYPE (bv.of_Z 4) A4 A4 RISCV_ADDI   (* addi	a4, a4, 4	# 0x64: addi a4, a4, 0x4 *)
  ; ITYPE (bv.of_Z 4) A3 A3 RISCV_ADDI   (* addi	a3, a3, 4	# 0x68: addi a3, a3, 0x4 *)
  ; BTYPE (bv.of_Z (-52)) A1 A4 RISCV_BNE   (* bne	a4, a1, L_38	# 0x6c: bne a4, a1, 0x38 <.LBB0_2> *)
  ; RISCV_JALR (bv.of_Z 0) X1 X0   (* ret		# 0x70: ret *)
  ; ITYPE (bv.of_Z 0) X0 A0 RISCV_ADDI   (* li	a0, 0	# 0x74: li a0, 0x0 *)
  ; RISCV_JALR (bv.of_Z 0) X1 X0   (* ret		# 0x78: ret *)
  ].

(* br_i31_add's own code, from its first instruction (byte offset 8) *)
Definition add_instrs : list AST := List.skipn 2 a4b_instrs.
(* its word loop: instructions 12..25 of add_instrs (+48..+100) *)
Definition add_loop_instrs : list AST := List.firstn 14 (List.skipn 12 add_instrs).

(* ------------------------------------------------------------------------ *)
(* 1. THE WORD LOOP -- muladd's loop K, as compiled here: x pointer A3      *)
(*    (private), m pointer A4 (public), latch A1 = the end of m, exit +56.  *)
(* ------------------------------------------------------------------------ *)

(* what the body uses besides the two arrays and three pointers: the carry
   (A0), the mask -ctl (A2), temporaries A5 A6 -- all secret *)
Definition add_scratch {Σ} : Assertion Σ :=
  ( asn.exist "v1" ty_xlenbits (A0 ↦ᵣ term_var "v1")
    ∗ asn.exist "v2" ty_xlenbits (A2 ↦ᵣ term_var "v2")
    ∗ asn.exist "v3" ty_xlenbits (A5 ↦ᵣ term_var "v3")
    ∗ asn.exist "v4" ty_xlenbits (A6 ↦ᵣ term_var "v4") )%asn.

(* ta, tb: the tags of a's and b's limb arrays, a caller's choice, as for
   RsaSpikeSub.lnSub *)
Definition lnAdd (ta tb : string) : LoopN :=
  MkLoopN A3 A4 A1 false add_loop_instrs 56 20 tb ta.

Lemma valid_add_loop : cfg_vc_loop (lnBlk (lnAdd "va" "vb") (@add_scratch)) (ln_annot (lnAdd "va" "vb")).
Proof. Time solve_mb_vc. Qed.

(* ------------------------------------------------------------------------ *)
(* 2. br_i31_add, ITS EXIT THE RETURN ADDRESS                              *)
(* ------------------------------------------------------------------------ *)

(* the context, memory and arithmetic of RsaSpikeSub: subCtx, sub_mem,
   sub_mem_out, t_limbs/t_end/t_off4 -- the two functions take the same
   arguments (a, b, ctl) and walk the same limbs *)

(* add never touches A7 (sub does), so a caller keeps it by framing *)
Definition add_regs : list reg_spec_rel :=
  [ (A2, Secret); (A3, Secret); (A4, Secret); (A5, Secret); (A6, Secret) ].

Definition add_pre (ta tb : string) : Assertion (subCtx ▻ "a"∷ty_xlenbits) :=
  ( X1 ↦ᵣ term_var "r"
    ∗ A0 ↦ᵣ term_var "xa" ∗ secLeakvar "xa"
    ∗ A1 ↦ᵣ term_var "xb" ∗ secLeakvar "xb"
    ∗ sub_mem ta tb (term_var "xa") (term_var "xb") (term_var "h") (term_var "va") (term_var "vb")
    ∗ secLeakvar "h"
    (* 0 < h < 2^16: at least one limb, and nothing wraps *)
    ∗ asn.formula (formula_relop bop.bvult (term_val ty_xlenbits bv.zero) (term_var "h"))
    ∗ asn.formula (formula_relop bop.bvult (term_var "h") (term_val ty_xlenbits (bv.of_N 65536)))
    ∗ asn.formula (formula_relop bop.le
        (term_binop bop.plus (term_unop uop.unsigned (term_var "xa")) (term_val ty.int 4%Z))
        (term_val ty.int (Z.of_N maxAddr))) )%asn.

(* the same memory back, X1 unchanged: b with its value vb (it is only
   read), a with new limbs; A0 (the carry) and the scratch with any value *)
Definition add_post_with (mem : Assertion (subCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits))
    : Assertion (subCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( X1 ↦ᵣ term_var "r"
    ∗ mem
    ∗ asn.exist "w0" ty_xlenbits (A0 ↦ᵣ term_var "w0")
    ∗ asn.exist "w1" ty_xlenbits (A1 ↦ᵣ term_var "w1")
    ∗ asn.exist "w2" ty_xlenbits (A2 ↦ᵣ term_var "w2")
    ∗ asn.exist "w3" ty_xlenbits (A3 ↦ᵣ term_var "w3")
    ∗ asn.exist "w4" ty_xlenbits (A4 ↦ᵣ term_var "w4")
    ∗ asn.exist "w5" ty_xlenbits (A5 ↦ᵣ term_var "w5")
    ∗ asn.exist "w6" ty_xlenbits (A6 ↦ᵣ term_var "w6") )%asn.

Definition add_post (ta tb : string) : Assertion (subCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  add_post_with (sub_mem_out ta tb (term_var "xa") (term_var "xb") (term_var "h") (term_var "vb")).

Definition addSpec_with (ta tb : string)
    (post : Assertion (subCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits)) : SegSpec subCtx [ctx] :=
  MkSegSpec "q" (ExitRet "r") add_instrs 30 add_regs (add_pre ta tb) post.

Definition addSpec (ta tb : string) : SegSpec subCtx [ctx] := addSpec_with ta tb (add_post ta tb).
Definition addRec (ta tb : string) : @CFGVerifierContract subCtx := ss_contract (addSpec ta tb).
Definition addBlk (ta tb : string) : BlkAnnot := ss_blk (addSpec ta tb).

(* No ghosts around the loop (suffix-form self-call, as for sub) *)
Definition add_annot (ta tb : string) : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before := nil
               ; ai_instr := ins
               ; ai_ghost_after := nil
               ; ai_block := if Nat.eqb i 12 then Some (lnBlk (lnAdd ta tb) (@add_scratch))
                             else None |})
    (List.combine (List.seq 0 (length add_instrs)) add_instrs).

Lemma valid_add : cfg_vc_loop (selfBlk (addRec "va" "vb")) (add_annot "va" "vb").
Proof. Time solve_mb_vc. Qed.

(* NEGATIVE CONTROL: a post claiming a UNCHANGED (its pre value va) is
   rejected -- the value tracking is not vacuous. *)
Goal cfg_vc_loop
  (selfBlk (ss_contract (addSpec_with "va" "vb"
     (add_post_with
        ( term_var "xa" ↦ₘ term_var "h"
          ∗ clem_arrv 4 4 "va" (t_off4 (term_var "xa")) (t_limbs (term_var "h"))
              (t_end (term_var "xa") (term_var "h")) (term_var "va")
          ∗ clem_arrv 4 4 "vb" (t_off4 (term_var "xb")) (t_limbs (term_var "h"))
              (t_end (term_var "xb") (term_var "h")) (term_var "vb") )%asn))))
  (add_annot "va" "vb").
Proof. Fail solve_mb_vc. Abort.
