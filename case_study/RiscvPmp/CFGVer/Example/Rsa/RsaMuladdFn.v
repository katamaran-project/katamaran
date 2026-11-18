(* ========================================================================= *)
(* Example/Rsa/RsaMuladdFn.v -- PLAN-rsa.md Phase 4c: br_i31_muladd_small   *)
(* AS A FUNCTION (LIGHT: the VC only; the blocks' validity is the heavy     *)
(* file).  The code and its index map: RsaMuladd.v's header.                *)
(*                                                                           *)
(* Inline: 0..19 (frame, saves, h = m[0], the two dispatch branches),       *)
(* 80..104 (the divrem call, q, the loop's registers), 156..170 (restores). *)
(* Blocks, by function index:                                                *)
(*   20   msSBlk   segment S (h <= 31), exit 156                            *)
(*   30   msMBlk   segment M (31 < h), exit 80                              *)
(*   105  the q-loop, lnBlk (lnQ "va" "vb"), exit 134                       *)
(*   134  msTBlk   segment T, exit 156                                      *)
(*   171  divremBlk, entered from the jal at 85 (out cell sp+24)            *)
(* The callee blocks INSIDE S, M and T (divrem, memmove, add, sub) are      *)
(* those segments' own; this table only has to contain their code.          *)
(* No ghosts.                                                                *)
(* ========================================================================= *)
From Katamaran Require Import RiscvPmp.CFGVer.Example.Prelude.
From Katamaran Require Import RiscvPmp.CFGVer.GenSegment.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamClose.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamLoopN.
From Katamaran Require Import RiscvPmp.CFGVer.Example.InvLint.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaDivrem.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaSpikeSub.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaMuladd.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaMuladdM.

(* q: the code base; r: the return address; sp: the stack pointer on entry; *)
(* v0..v11: s0..s11 on entry; x, m: the pointer arguments (a0, a2); z (a1)  *)
(* is secret and unnamed; h = m[0] = x[0], the encoded bit length; VX, VM:  *)
(* x's limbs (overwritten) and m's (only read).                              *)
Definition fnCtx : LCtx :=
  ["q"∷ty_xlenbits; "r"∷ty_xlenbits; "sp"∷ty_xlenbits;
   "v0"∷ty_xlenbits; "v1"∷ty_xlenbits; "v2"∷ty_xlenbits; "v3"∷ty_xlenbits;
   "v4"∷ty_xlenbits; "v5"∷ty_xlenbits; "v6"∷ty_xlenbits; "v7"∷ty_xlenbits;
   "v8"∷ty_xlenbits; "v9"∷ty_xlenbits; "v10"∷ty_xlenbits; "v11"∷ty_xlenbits;
   "x"∷ty_xlenbits; "m"∷ty_xlenbits; "h"∷ty_xlenbits;
   "VX"∷clemv_ty 4; "VM"∷clemv_ty 4].

(* the frame: the 20 words below sp, any value.  Cells 3..6 (sp-80 + 12,    *)
(* 16, 20, 24) are the spills and the two divrem out cells; 7..19 the saves *)
Definition fn_frame {Σ} (sp : Term Σ ty_xlenbits) : Assertion Σ :=
  gen_data_at (sub_id Σ) (t_add sp (-80))
    [DCell Secret; DCell Secret; DCell Secret; DCell Secret;
     DCell Secret; DCell Secret; DCell Secret; DCell Secret;
     DCell Secret; DCell Secret; DCell Secret; DCell Secret;
     DCell Secret; DCell Secret; DCell Secret; DCell Secret;
     DCell Secret; DCell Secret; DCell Secret; DCell Secret] [env].

Local Notation fn_saved :=
  ( X2 ↦ᵣ term_var "sp" ∗ S0 ↦ᵣ term_var "v0" ∗ S1 ↦ᵣ term_var "v1" ∗ S2 ↦ᵣ term_var "v2"
    ∗ S3 ↦ᵣ term_var "v3" ∗ S4 ↦ᵣ term_var "v4" ∗ S5 ↦ᵣ term_var "v5" ∗ S6 ↦ᵣ term_var "v6"
    ∗ S7 ↦ᵣ term_var "v7" ∗ S8 ↦ᵣ term_var "v8" ∗ S9 ↦ᵣ term_var "v9"
    ∗ S10 ↦ᵣ term_var "v10" ∗ S11 ↦ᵣ term_var "v11" )%asn.

(* z (A1) and the scratch the body, the segments and the callees write *)
Definition fn_regs : list reg_spec_rel :=
  [ (A1, Secret); (A3, Secret); (A4, Secret); (A5, Secret); (A6, Secret); (A7, Secret)
  ; (T0, Secret); (T1, Secret); (T2, Secret); (T3, Secret) ].
(* the caller-saved registers handed back, any value *)
Definition fn_out_regs : list reg_spec_rel :=
  [ (A0, Secret); (A1, Secret); (A2, Secret); (A3, Secret); (A4, Secret)
  ; (A5, Secret); (A6, Secret); (A7, Secret)
  ; (T0, Secret); (T1, Secret); (T2, Secret); (T3, Secret) ].

Definition fn_pre : Assertion (fnCtx ▻ "a"∷ty_xlenbits) :=
  ( X1 ↦ᵣ term_var "r"
    ∗ fn_saved ∗ secLeakvar "sp" ∗ fn_frame (term_var "sp")
    ∗ A0 ↦ᵣ term_var "x" ∗ secLeakvar "x"
    ∗ A2 ↦ᵣ term_var "m" ∗ secLeakvar "m"
    ∗ term_var "x" ↦ₘ term_var "h"
    ∗ ms_limbs "va" (term_var "x") (term_var "h") (term_var "VX")
    (* m[0] is read through the bare pointer (index 15) *)
    ∗ term_var "m" ↦ₘ term_var "h" ∗ asn_in_range_at (term_var "m")
    ∗ ms_limbs "vb" (term_var "m") (term_var "h") (term_var "VM")
    ∗ secLeakvar "h"
    (* 0 < h < 2^16: at least one limb, and nothing wraps *)
    ∗ asn.formula (formula_relop bop.bvult (term_val ty_xlenbits bv.zero) (term_var "h"))
    ∗ asn.formula (formula_relop bop.bvult (term_var "h") (term_val ty_xlenbits (bv.of_N 65536)))
    (* x's first limb does not wrap (segment M's memmove, T's add/sub) *)
    ∗ asn.formula (formula_relop bop.le
        (term_binop bop.plus (term_unop uop.unsigned (term_var "x")) (term_val ty.int 8%Z))
        (term_val ty.int (Z.of_N maxAddr))) )%asn.

(* x: header h and SOME limbs; m with its own; sp, s0..s11, ra restored;
   the frame and the scratch any value *)
Definition fn_post : Assertion (fnCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( X1 ↦ᵣ term_var "r"
    ∗ fn_saved ∗ fn_frame (term_var "sp")
    ∗ term_var "x" ↦ₘ term_var "h"
    ∗ asn.exist "VX'" (clemv_ty 4)
        (ms_limbs "va" (term_var "x") (term_var "h") (term_var "VX'"))
    ∗ term_var "m" ↦ₘ term_var "h"
    ∗ ms_limbs "vb" (term_var "m") (term_var "h") (term_var "VM")
    ∗ gen_regs_at (term_var "a") fn_out_regs )%asn.

Definition fnSpec : SegSpec fnCtx [ctx] :=
  MkSegSpec "q" (ExitRet "r") ms_instrs 80 fn_regs fn_pre fn_post.
Definition fnRec : @CFGVerifierContract fnCtx := ss_contract fnSpec.
Definition fnBlk : BlkAnnot := ss_blk fnSpec.

Example fn_lint : (unbare_exists fn_pre, unbare_exists fn_post) = ([], []) := eq_refl.

Definition fn_block (i : nat) : option BlkAnnot :=
  if Nat.eqb i 20 then Some msSBlk
  else if Nat.eqb i 30 then Some msMBlk
  else if Nat.eqb i 105 then Some (lnBlk (lnQ "va" "vb") (@q_scratch))
  else if Nat.eqb i 134 then Some msTBlk
  else if Nat.eqb i 171 then Some divremBlk
  else None.

Definition fn_annot : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before := nil ; ai_instr := ins ; ai_ghost_after := nil
               ; ai_block := fn_block i |})
    (List.combine (List.seq 0 (length ms_instrs)) ms_instrs).

Lemma valid_fn : cfg_vc_loop (selfBlk fnRec) fn_annot.
Proof. Time solve_mb_vc. Qed.
