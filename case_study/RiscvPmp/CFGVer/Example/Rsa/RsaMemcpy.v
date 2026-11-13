(* ========================================================================= *)
(* Example/Rsa/RsaMemcpy.v -- PLAN-rsa.md Phase 2 (D5): picolibc 1.8.12's   *)
(* size-optimised memcpy as a FUNCTION contract.  LIGHT, VCs only.           *)
(*                                                                           *)
(*   0:  jal ra, memcpy          the harness: call once,                     *)
(*   4:  j   _etext              then leave at the fall-through end (44)     *)
(*   8:  memcpy                  mv a3,a0; beqz a2,ret; then the byte loop   *)
(*                               (RsaSpikeArrv's mc loop) at +16..+36; ret   *)
(*                                                                           *)
(* The post names the copied value: the destination holds EXACTLY the       *)
(* source's value vs, so a caller's facts about vs (publicness) carry over   *)
(* to the destination by framing (memory feedback-framing-keeps-info).       *)
(*                                                                           *)
(* Tags (PLAN-arrv D14-D17): the contracts take the caller's two tags ts,   *)
(* td as Coq parameters.  Since PLAN-arrv-auto P3 the loop is a non-tail    *)
(* self-call over the SUFFIXES: no done arrays and no ghosts; auto-open     *)
(* and auto-close (cfgver-arrays) take and fold the cursor cells.           *)
(*                                                                           *)
(* Instructions: tools/bearssl/picolibc.sh (memcpy-asm.o) +                 *)
(* tools/bearssl/spike/harness_memcpy.s, `ld.lld --relax -Ttext=0`,         *)
(* `llvm-objdump -d --no-show-raw-insn`, `asm_to_ast.py --objdump           *)
(* --tables-aliases --name mcf`.  Regenerate, do not edit.                  *)
(* ========================================================================= *)
From Katamaran Require Import RiscvPmp.CFGVer.Example.Prelude.
From Katamaran Require Import RiscvPmp.CFGVer.GenSegment.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamClose.

Definition mcf_instrs : list AST :=
  [ RISCV_JAL (bv.of_Z 8) X1   (* jal	L_8	# 0x0: jal 0x8 <memcpy> *)
  ; RISCV_JAL (bv.of_Z 40) X0   (* j	L_2c	# 0x4: j 0x2c <_etext> *)
  ; ITYPE (bv.of_Z 0) A0 A3 RISCV_ADDI   (* mv	a3, a0	# 0x8: mv a3, a0 *)
  ; BTYPE (bv.of_Z 28) X0 A2 RISCV_BEQ   (* beqz	a2, L_28	# 0xc: beqz a2, 0x28 <.Ltmp0> *)
  ; LOAD (bv.of_Z 0) A1 A4 true BYTE   (* lbu	a4, 0(a1)	# 0x10: lbu a4, 0x0(a1) *)
  ; STORE (bv.of_Z 0) A4 A3 BYTE   (* sb	a4, 0(a3)	# 0x14: sb a4, 0x0(a3) *)
  ; ITYPE (bv.of_Z (-1)) A2 A2 RISCV_ADDI   (* addi	a2, a2, -1	# 0x18: addi a2, a2, -0x1 *)
  ; ITYPE (bv.of_Z 1) A3 A3 RISCV_ADDI   (* addi	a3, a3, 1	# 0x1c: addi a3, a3, 0x1 *)
  ; ITYPE (bv.of_Z 1) A1 A1 RISCV_ADDI   (* addi	a1, a1, 1	# 0x20: addi a1, a1, 0x1 *)
  ; BTYPE (bv.of_Z (-20)) X0 A2 RISCV_BNE   (* bnez	a2, L_10	# 0x24: bnez a2, 0x10 <.Ltmp1> *)
  ; RISCV_JALR (bv.of_Z 0) X1 X0   (* ret		# 0x28: ret *)
  ].

(* memcpy's own code, from its first instruction (byte offset 8) *)
Definition memcpy_instrs : list AST := List.skipn 2 mcf_instrs.
(* its byte loop: instructions 2..7 of memcpy_instrs (+8..+28) *)
Definition mcl_instrs : list AST := List.firstn 6 (List.skipn 2 memcpy_instrs).

Definition t_end {Σ} (a n : Term Σ ty_xlenbits) : Term Σ ty_xlenbits :=
  term_binop bop.bvadd a n.

(* ------------------------------------------------------------------------ *)
(* 1. THE BYTE LOOP (PLAN-arrv-auto P3: a non-tail self-call)                *)
(* ------------------------------------------------------------------------ *)
(* The contract states only the unprocessed SUFFIX.  FIXED: the code base q *)
(* and the two arrays' ends e, f.  ENTRY: the cursors p (source), r (dest),  *)
(* the count c and the two suffix values.  No ghosts: auto-open takes the   *)
(* cell at each cursor, the back edge calls the loop on the rest, and       *)
(* auto-close folds the two cells onto the arrays the call returned.  The   *)
(* do-while shape (the guard is memcpy's beqz, outside the loop) puts       *)
(* c <> 0 in the precondition.                                              *)
Definition mlF : LCtx := ["q"∷ty_xlenbits; "e"∷ty_xlenbits; "f"∷ty_xlenbits].
Definition mlE : LCtx :=
  ["p"∷ty_xlenbits; "r"∷ty_xlenbits; "c"∷ty_xlenbits;
   "rest"∷clemv_ty 1; "drest"∷clemv_ty 1].
Definition mlCtx : LCtx := mlF ▻▻ mlE.

Definition ml_pre (ts td : string) : Assertion (mlCtx ▻ "a"∷ty_xlenbits) :=
  ( A1 ↦ᵣ term_var "p" ∗ A3 ↦ᵣ term_var "r" ∗ A2 ↦ᵣ term_var "c"
    ∗ asn.exist "v4" ty_xlenbits (A4 ↦ᵣ term_var "v4")
    ∗ secLeakvar "p" ∗ secLeakvar "r" ∗ secLeakvar "c"
    ∗ clem_nonzero (term_var "c")
    ∗ clem_arrv_angelic 1 1 ts (term_var "p") (term_var "c") (term_var "e") (term_var "rest")
    ∗ clem_arrv_angelic 1 1 td (term_var "r") (term_var "c") (term_var "f") (term_var "drest") )%asn.

(* the source suffix unchanged, the destination suffix holding it *)
Definition ml_post (ts td : string) : Assertion (mlCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( clem_arrv_angelic 1 1 ts (term_var "p") (term_var "c") (term_var "e") (term_var "rest")
    ∗ clem_arrv_angelic 1 1 td (term_var "r") (term_var "c") (term_var "f") (term_var "rest")
    ∗ asn.exist "w1" ty_xlenbits (A1 ↦ᵣ term_var "w1")
    ∗ asn.exist "w2" ty_xlenbits (A2 ↦ᵣ term_var "w2")
    ∗ asn.exist "w3" ty_xlenbits (A3 ↦ᵣ term_var "w3")
    ∗ asn.exist "w4" ty_xlenbits (A4 ↦ᵣ term_var "w4") )%asn.

Definition mlSpec (ts td : string) : SegSpec mlF mlE :=
  MkSegSpec "q" (ExitOff 24) mcl_instrs 16 [] (ml_pre ts td) (ml_post ts td).
Definition mlRec (ts td : string) : @CFGVerifierContract mlCtx := ss_contract (mlSpec ts td).
Definition mlBlk (ts td : string) : BlkAnnot := ss_blk (mlSpec ts td).

Definition ml_annot : list AnnotInstr := List.map AST_AnnotInstr mcl_instrs.

Lemma valid_ml_loop : cfg_vc_loop (mlBlk "vs" "dv") ml_annot.
Proof. Time solve_mb_vc. Qed.

(* NEGATIVE CONTROLS for the ghost-free loop (each must FAIL) *)
Definition ml_blk_with (pre : Assertion (mlCtx ▻ "a"∷ty_xlenbits))
    (post : Assertion (mlCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits)) : BlkAnnot :=
  {| blk_fixed := mlF; blk_entry := mlE;
     blk_contract := gen_seg_contract (term_var "q") (term_var "q") mcl_instrs 24 16 [] pre post |}.
Definition mlP : LCtx := mlCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits.
Definition ml_post_vals (sv dv : Term mlP (clemv_ty 1)) : Assertion mlP :=
  ( clem_arrv_angelic 1 1 "vs" (term_var "p") (term_var "c") (term_var "e") sv
    ∗ clem_arrv_angelic 1 1 "dv" (term_var "r") (term_var "c") (term_var "f") dv
    ∗ asn.exist "w1" ty_xlenbits (A1 ↦ᵣ term_var "w1")
    ∗ asn.exist "w2" ty_xlenbits (A2 ↦ᵣ term_var "w2")
    ∗ asn.exist "w3" ty_xlenbits (A3 ↦ᵣ term_var "w3")
    ∗ asn.exist "w4" ty_xlenbits (A4 ↦ᵣ term_var "w4") )%asn.
Definition rest_ : Term mlP (clemv_ty 1) := term_var "rest".
Definition drest_ : Term mlP (clemv_ty 1) := term_var "drest".

(* (c1) the destination keeps its old value *)
Goal cfg_vc_loop (ml_blk_with (ml_pre "vs" "dv") (ml_post_vals rest_ drest_)) ml_annot.
Proof. Fail solve [solve_mb_vc]. Abort.
(* (c2) the source claimed to hold the destination's old value *)
Goal cfg_vc_loop (ml_blk_with (ml_pre "vs" "dv") (ml_post_vals drest_ rest_)) ml_annot.
Proof. Fail solve [solve_mb_vc]. Abort.
(* (c3) no `c <> 0`: auto-open's take_first cannot fire *)
Goal cfg_vc_loop (ml_blk_with
  ( A1 ↦ᵣ term_var "p" ∗ A3 ↦ᵣ term_var "r" ∗ A2 ↦ᵣ term_var "c"
    ∗ asn.exist "v4" ty_xlenbits (A4 ↦ᵣ term_var "v4")
    ∗ secLeakvar "p" ∗ secLeakvar "r" ∗ secLeakvar "c"
    ∗ clem_arrv_angelic 1 1 "vs" (term_var "p") (term_var "c") (term_var "e") (term_var "rest")
    ∗ clem_arrv_angelic 1 1 "dv" (term_var "r") (term_var "c") (term_var "f") (term_var "drest") )%asn
  (ml_post "vs" "dv")) ml_annot.
Proof. Fail solve [solve_mb_vc]. Abort.

(* ------------------------------------------------------------------------ *)
(* 2. memcpy, ITS EXIT THE RETURN ADDRESS                                   *)
(* ------------------------------------------------------------------------ *)
(* q: the code base; r: the return address; s, d: source and destination   *)
(* (A1, A0); n: the byte count (A2); vs: the source's value; dv: the         *)
(* destination's old value.                                                 *)
Definition mfCtx : LCtx :=
  ["q"∷ty_xlenbits; "r"∷ty_xlenbits; "s"∷ty_xlenbits; "d"∷ty_xlenbits;
   "n"∷ty_xlenbits; "vs"∷clemv_ty 1; "dv"∷clemv_ty 1].

Definition mf_pre (ts td : string) : Assertion (mfCtx ▻ "a"∷ty_xlenbits) :=
  ( X1 ↦ᵣ term_var "r"
    ∗ A0 ↦ᵣ term_var "d" ∗ secLeakvar "d"
    ∗ A1 ↦ᵣ term_var "s" ∗ secLeakvar "s"
    ∗ A2 ↦ᵣ term_var "n" ∗ secLeakvar "n"
    ∗ clem_arrv 1 1 ts (term_var "s") (term_var "n") (t_end (term_var "s") (term_var "n")) (term_var "vs")
    ∗ clem_arrv 1 1 td (term_var "d") (term_var "n") (t_end (term_var "d") (term_var "n")) (term_var "dv") )%asn.

(* the source back unchanged, the destination holding vs, A0 = d (memcpy's
   return value), X1 unchanged; A1..A4 with any value *)
Definition mf_post (ts td : string) : Assertion (mfCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( X1 ↦ᵣ term_var "r"
    ∗ A0 ↦ᵣ term_var "d"
    ∗ clem_arrv 1 1 ts (term_var "s") (term_var "n") (t_end (term_var "s") (term_var "n")) (term_var "vs")
    ∗ clem_arrv 1 1 td (term_var "d") (term_var "n") (t_end (term_var "d") (term_var "n")) (term_var "vs")
    ∗ asn.exist "w1" ty_xlenbits (A1 ↦ᵣ term_var "w1")
    ∗ asn.exist "w2" ty_xlenbits (A2 ↦ᵣ term_var "w2")
    ∗ asn.exist "w3" ty_xlenbits (A3 ↦ᵣ term_var "w3")
    ∗ asn.exist "w4" ty_xlenbits (A4 ↦ᵣ term_var "w4") )%asn.

Definition mf_regs : list reg_spec_rel := [ (A3, Secret); (A4, Secret) ].

Definition mfSpec (ts td : string) : SegSpec mfCtx [ctx] :=
  MkSegSpec "q" (ExitRet "r") memcpy_instrs 12 mf_regs (mf_pre ts td) (mf_post ts td).
Definition mfRec (ts td : string) : @CFGVerifierContract mfCtx := ss_contract (mfSpec ts td).
Definition mfBlk (ts td : string) : BlkAnnot := ss_blk (mfSpec ts td).

(* No ghosts: the loop block on instruction 2 takes the whole arrays as its
   suffixes and returns them.  On the n = 0 path (beqz taken) auto-close's
   count0 empties both arrays at the stop (their tags differ, so each shape
   is unique), and vs = [] = dv. *)
Definition mf_annot (ts td : string) : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before := nil ; ai_instr := ins ; ai_ghost_after := nil
               ; ai_block := if Nat.eqb i 2 then Some (mlBlk ts td) else None |})
    (List.combine (List.seq 0 (length memcpy_instrs)) memcpy_instrs).

Lemma valid_mf : cfg_vc_loop (selfBlk (mfRec "vs" "dv")) (mf_annot "vs" "dv").
Proof. Time solve_mb_vc. Qed.

(* ------------------------------------------------------------------------ *)
(* 3. THE WHOLE PROGRAM: the harness calls memcpy                           *)
(* ------------------------------------------------------------------------ *)
Definition mcfCtx : LCtx := ["q"∷ty_xlenbits; "s"∷ty_xlenbits; "d"∷ty_xlenbits; "n"∷ty_xlenbits].

Definition mcf_regs : list (reg_spec_q mcfCtx) :=
  [ (A0, Known (PVVar "d")); (A1, Known (PVVar "s")); (A2, Known (PVVar "n")); (X1, Secret)
  ; (A3, Secret); (A4, Secret) ].

(* a PUBLIC source, a SECRET destination *)
Definition mcf_data (spub : bool) : list (data_spec mcfCtx) :=
  [ DPtr (term_var "s"); DBytes spub (term_var "n") "vs"
  ; DPtr (term_var "d"); DBytes false (term_var "n") "dv" ]%list.

Definition mcfCtxV : LCtx := mcfCtx ▻▻ data_vctx (mcf_data true).

(* the destination holds vs and is therefore PUBLIC -- by framing, no ghost *)
Definition mcf_post : Assertion (mcfCtxV ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( clem_arrv 1 1 "vs" (term_var "s") (term_var "n") (t_end (term_var "s") (term_var "n")) (term_var "vs")
    ∗ clem_arrv 1 1 "dv" (term_var "d") (term_var "n") (t_end (term_var "d") (term_var "n")) (term_var "vs")
    ∗ secLeakvar "vs"
    ∗ asn.exist "w1" ty_xlenbits (X1 ↦ᵣ term_var "w1")
    ∗ asn.exist "w0" ty_xlenbits (A0 ↦ᵣ term_var "w0")
    ∗ asn.exist "w8" ty_xlenbits (A1 ↦ᵣ term_var "w8")
    ∗ asn.exist "w2" ty_xlenbits (A2 ↦ᵣ term_var "w2")
    ∗ asn.exist "w3" ty_xlenbits (A3 ↦ᵣ term_var "w3")
    ∗ asn.exist "w4" ty_xlenbits (A4 ↦ᵣ term_var "w4") )%asn.

(* exit: the fall-through end, +44 = 4 * 11 *)
Definition mcfRec (spub : bool) : @CFGVerifierContract mcfCtxV :=
  gen_prog_contract "q" _ mcf_regs ⊤%asn 44 (mcf_data spub) mcf_instrs 10 mcf_post.

(* memcpy is a block on ITS first instruction, index 2 *)
Definition mcf_annot : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before := nil ; ai_instr := ins ; ai_ghost_after := nil
               ; ai_block := if Nat.eqb i 2 then Some (mfBlk "vs" "dv") else None |})
    (List.combine (List.seq 0 (length mcf_instrs)) mcf_instrs).

Lemma valid_mcf : cfg_vc (mcfRec true) mcf_annot.
Proof. Time solve_mb_vc. Qed.

(* NEGATIVE CONTROLS *)

(* a SECRET source: the destination is not public *)
Goal cfg_vc (mcfRec false) mcf_annot.
Proof. Fail solve_mb_vc. Abort.

(* memcpy really copies: a post keeping the destination's OLD value fails *)
Goal cfg_vc_loop (selfBlk (gen_seg_contract_at (term_var "q") (term_var "q") (term_var "r")
    memcpy_instrs 12 mf_regs (secLeakvar "r" ∗ mf_pre "vs" "dv")%asn
    ( X1 ↦ᵣ term_var "r"
      ∗ clem_arrv 1 1 "dv" (term_var "d") (term_var "n") (t_end (term_var "d") (term_var "n")) (term_var "dv") )%asn))
  (mf_annot "vs" "dv").
Proof. Fail solve_mb_vc. Abort.
