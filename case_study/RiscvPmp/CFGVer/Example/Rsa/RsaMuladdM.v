(* ========================================================================= *)
(* Example/Rsa/RsaMuladdM.v -- PLAN-rsa.md Phase 4c: br_i31_muladd_small's *)
(* SEGMENT M (function 30..79, exit 80): both mblr paths of the shift-up,   *)
(* L1 (h&31 /= 0, 42..71) and L0 (h&31 = 0, 72..79), each with             *)
(* memmove(x+8, x+4, 4(mlen-1)) (RsaMemmove contract (b), block at the     *)
(* callee's entry, function 221).  LIGHT, VC only.  Own file so pet loads   *)
(* RsaMuladd.vo instead of replaying its proofs.                            *)
(*                                                                           *)
(* Heap protocol (mlen = (h+31)>>5, A := mlen<<2, n := A - 4 bytes moved):  *)
(*   36 (both)   top limb x[mlen]: take_last "va", add_last back            *)
(*   44 (L1)     x[mlen-1]: take_last x2, add_last x2                        *)
(*   before jal  to_bytes "va"; split at A2 = n into "vs" (x+4, n) and "vg" *)
(*               (x+4+n, 4 bytes) -- memmove (b)'s L and M                  *)
(*   after it    "vg" (x+4, 4) and "vd" (x+8, n) bytes back to words        *)
(*               (of_bytes_al); the store x[1] := z auto-opens "vg";        *)
(*               add_first + join "vg" "vd" into "va" (x+4, 1 + n>>2)       *)
(*   then        the top cells of x ("va") and m ("vb"): take_last/add_last *)
(* ========================================================================= *)
From Katamaran Require Import RiscvPmp.CFGVer.Example.Prelude.
From Katamaran Require Import RiscvPmp.CFGVer.GenSegment.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamClose.
From Katamaran Require Import RiscvPmp.CFGVer.Example.InvLint.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaMemmove.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaSpikeSub.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaMuladd.

(* 30..79 plus memmove's code (221..234), the block's code *)
Definition msM_instrs : list AST := List.firstn 205 (List.skipn 30 ms_instrs).

Definition msMCtx : LCtx :=
  ["q"∷ty_xlenbits; "sp"∷ty_xlenbits; "x"∷ty_xlenbits; "m"∷ty_xlenbits;
   "h"∷ty_xlenbits; "VX"∷clemv_ty 4; "VM"∷clemv_ty 4].

(* z (A1), the scratch, the callee-saved registers M uses only internally,
   and hi/a0/b0 (S8/A1/S3) handed on with any value *)
Definition msM_regs : list reg_spec_rel :=
  [ (X1, Secret); (A0, Secret); (A1, Secret); (A3, Secret); (A4, Secret)
  ; (A5, Secret); (A6, Secret); (A7, Secret)
  ; (S3, Secret); (S7, Secret); (S8, Secret); (S9, Secret); (S10, Secret)
  ; (S11, Secret) ].

Definition msM_pre : Assertion (msMCtx ▻ "a"∷ty_xlenbits) :=
  ( X2 ↦ᵣ term_var "sp" ∗ secLeakvar "sp"
    ∗ S0 ↦ᵣ term_var "x" ∗ secLeakvar "x"
    ∗ S1 ↦ᵣ term_var "m" ∗ secLeakvar "m"
    ∗ A2 ↦ᵣ term_var "h" ∗ secLeakvar "h"
    ∗ asn.exist "w2" ty_xlenbits (S2 ↦ᵣ term_var "w2")
    ∗ asn.exist "w4" ty_xlenbits (S4 ↦ᵣ term_var "w4")
    ∗ asn.exist "w5" ty_xlenbits (S5 ↦ᵣ term_var "w5")
    ∗ asn.exist "w6" ty_xlenbits (S6 ↦ᵣ term_var "w6")
    ∗ ms_cell (term_var "sp") 12 ∗ ms_cell (term_var "sp") 16
    ∗ ms_limbs "va" (term_var "x") (term_var "h") (term_var "VX")
    ∗ ms_limbs "vb" (term_var "m") (term_var "h") (term_var "VM")
    (* 31 < h < 2^16: the multi-limb path *)
    ∗ asn.formula (formula_relop bop.bvult (term_val ty_xlenbits (bv.of_N 31)) (term_var "h"))
    ∗ asn.formula (formula_relop bop.bvult (term_var "h") (term_val ty_xlenbits (bv.of_N 65536)))
    (* memmove's s < s + 4 at s = x + 4 *)
    ∗ asn.formula (formula_relop bop.le
        (term_binop bop.plus (term_unop uop.unsigned (term_var "x")) (term_val ty.int 8%Z))
        (term_val ty.int (Z.of_N maxAddr))) )%asn.

(* what 80.. needs: s2 = x+4, s4 = h+31, s5 = 0x7fffffff, s6 = mlen<<2 *)
Definition msM_post : Assertion (msMCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( X2 ↦ᵣ term_var "sp" ∗ S0 ↦ᵣ term_var "x" ∗ S1 ↦ᵣ term_var "m"
    ∗ asn.exist "w2" ty_xlenbits (A2 ↦ᵣ term_var "w2")
    ∗ S2 ↦ᵣ t_off4 (term_var "x")
    ∗ S4 ↦ᵣ term_binop bop.bvadd (term_var "h") (term_val ty_xlenbits (bv.of_N 31))
    ∗ S5 ↦ᵣ term_val ty_xlenbits (bv.of_N 0x7fffffff)
    ∗ S6 ↦ᵣ ms_mlen4 (term_var "h")
    ∗ ms_cell (term_var "sp") 12 ∗ ms_cell (term_var "sp") 16
    ∗ asn.exist "VX'" (clemv_ty 4)
        (ms_limbs "va" (term_var "x") (term_var "h") (term_var "VX'"))
    ∗ ms_limbs "vb" (term_var "m") (term_var "h") (term_var "VM")
    (* the scratch back, any value: the caller (RsaMuladdFn) keeps it *)
    ∗ gen_regs_at (term_var "a") msM_regs )%asn.

Definition msMSpec : SegSpec msMCtx [ctx] :=
  MkSegSpec "q" (ExitOff 200) msM_instrs 60 msM_regs msM_pre msM_post.
Definition msMRec : @CFGVerifierContract msMCtx := ss_contract msMSpec.
Definition msMBlk : BlkAnnot := ss_blk msMSpec.

(* ghosts, by FUNCTION index (relative + 30) *)
Definition put_last (t : string) : Annot := cl (clem_arrv_add_last 4 4 t).
Definition get_last (t : string) : Annot := cl (clem_arrv_take_last 4 4 t).
Definition to_mm : list Annot :=
  [ cl (clem_arrv_to_bytes "va"); cl (clem_arrv_split 1 1 "va" "vs" "vg" A2) ].
Definition from_mm : list Annot :=
  [ cl (clem_arrv_of_bytes_al "vg"); cl (clem_arrv_of_bytes_al "vd") ].
Definition rejoin : list Annot :=
  [ cl (clem_arrv_add_first 4 4 "vg"); cl (clem_arrv_join 4 4 "vg" "vd" "va") ].

Definition msM_before (i : nat) : list Annot :=
  if Nat.eqb i 36 then [get_last "va"]
  else if Nat.eqb i 44 then [get_last "va"; get_last "va"]
  else if Nat.eqb i 54 then to_mm
  else if Nat.eqb i 55 then from_mm
  else if Nat.eqb i 56 then [get_last "va"]
  else if Nat.eqb i 57 then [get_last "va"]
  else if Nat.eqb i 61 then [get_last "vb"]
  else if Nat.eqb i 63 then [get_last "vb"]
  else if Nat.eqb i 75 then to_mm
  else if Nat.eqb i 76 then from_mm
  else if Nat.eqb i 77 then [get_last "va"]
  else if Nat.eqb i 79 then [get_last "vb"]
  else nil.
Definition msM_after (i : nat) : list Annot :=
  if Nat.eqb i 36 then [put_last "va"]
  else if Nat.eqb i 44 then [put_last "va"; put_last "va"]
  else if Nat.eqb i 55 then rejoin
  else if Nat.eqb i 57 then [put_last "va"; put_last "va"]
  else if Nat.eqb i 63 then [put_last "vb"; put_last "vb"]
  else if Nat.eqb i 76 then rejoin
  else if Nat.eqb i 77 then [put_last "va"]
  else if Nat.eqb i 79 then [put_last "vb"]
  else nil.

Definition msM_annot : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before := msM_before (i + 30) ; ai_instr := ins
               ; ai_ghost_after := msM_after (i + 30)
               ; ai_block := if Nat.eqb i 191 then Some (mwfBlk "vs" "vg" "vd") else None |})
    (List.combine (List.seq 0 (length msM_instrs)) msM_instrs).

Example msM_lint : (unbare_exists msM_pre, unbare_exists msM_post) = ([], []) := eq_refl.

(* solve_mb_vc's pipeline with a CLEARING leaf: the residuals (mlen /= 0,
   n <=u 4mlen, x+4 <u x+8, n&3 = 0, the post count mlen = 1 + n>>2, ...)
   mention only h and x, so the ~30 destructed RelVals (among them the
   6560-bit code word) are cleared before rv_leaf; the stock leaf bounds them
   all and exceeds 8.5 GB here (whole M with this leaf: 18+120 s, 7.8 GB) *)
Ltac solve_msM_vc :=
  intros; vm_compute; solve_vc; try solve_symbase_fetch;
  cbn [Erasure.inst_symprop]; cbn -[Erasure.inst_symprop] in * |-;
  erasure_norm; cbn -[Erasure.inst_symprop ty.SyncVal];
  solve [cbn -[Erasure.inst_symprop] in *;
         repeat match goal with v : RelVal _ |- _ => clear v end; rv_leaf].

Lemma valid_msM : cfg_vc_loop (selfBlk msMRec) msM_annot.
Proof. Time solve_msM_vc. Qed.
