(* ========================================================================= *)
(* Example/Rsa/RsaCcopy.v -- PLAN-rsa.md Phase 2 (O4): BearSSL's br_ccopy   *)
(* (src/codec/ccopy.c, hardened build), `dst[i] = MUX(ctl, src[i], dst[i])` *)
(* byte-wise, as a FUNCTION contract that keeps a SHARED HEADER public under *)
(* a secret ctl.  LIGHT, VCs only.                                          *)
(*                                                                           *)
(*   0:  jal ra, br_ccopy        the harness: call once,                     *)
(*   4:  j   _etext              then leave at the fall-through end (64)     *)
(*   8:  br_ccopy                beqz len,ret; a0 := -ctl; a3 := src + len;  *)
(*                               loop (+20..+56): lbu x,src; lbu y,dst;      *)
(*                               ((y^x) & a0) ^ y; sb; both += 1; until      *)
(*                               src = a3; ret                               *)
(*                                                                           *)
(* The header: both arrays carry their 4 header bytes as the SAME named     *)
(* terms h0..h3 (`h0 :: .. :: h3 :: rest`).  For such a byte the stored     *)
(* value ((h ^ h) & m) ^ h is h itself, per projection, so peval reduces it *)
(* to h even under a secret ctl (RelVal is a pair; under the old tagged     *)
(* model it stayed a NonSyncVal and needed an ad hoc re-synchronisation).   *)
(* The loop invariant tracks the header phase explicitly (one disjunct per  *)
(* header byte, k = 0..3, the cells as cons lists, plus the limb phase), so *)
(* the written header bytes are syntactically h_k.  The ghosts in the loop  *)
(* body are the same in every phase.                                        *)
(*                                                                           *)
(* Instructions: tools/bearssl/build.sh (hardened ccopy.o) +                *)
(* tools/bearssl/spike/harness_ccopy.s, `ld.lld --relax -Ttext=0`,          *)
(* `llvm-objdump -d --no-show-raw-insn`, `asm_to_ast.py --objdump           *)
(* --tables-aliases --name ccf`.  Regenerate, do not edit.                  *)
(* ========================================================================= *)
From Katamaran Require Import RiscvPmp.CFGVer.Example.Prelude.
From Katamaran Require Import RiscvPmp.CFGVer.GenSegment.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamClose.
From Coq Require Import ZArith Lia.

(* ------------------------------------------------------------------------ *)
(* The closer, extended for this file (kept local: MuladdParamClose's       *)
(* closer serves the muladd/check_scalar VCs, whose leaves must not start   *)
(* case-splitting every value).  Two leaf shapes the header phase leaves:  *)
(* `[] ++ v = v` and a ring identity over values that are NOT public (the   *)
(* limb pointers' arithmetic, the remainder's value): both hold for either  *)
(* RelVal case, so split them all.                                          *)
(* ------------------------------------------------------------------------ *)
Lemma rv_app_nil_l {σ} (v : RelVal (ty.list σ)) : v = bop.evalRel bop.append (ty.SyncVal nil) v.
Proof. destruct v; reflexivity. Qed.

Ltac bv_lin_rw_cc :=
  repeat first
    [ rewrite bv.unsigned_add | rewrite bv.unsigned_sub | rewrite bv.unsigned_negate
    | rewrite bv.unsigned_mul | rewrite unsigned_shiftl_c | rewrite unsigned_shiftr_c
    | rewrite sext_id32 ].
Ltac bv_lin_rw_cc_in H :=
  repeat first
    [ rewrite bv.unsigned_add in H | rewrite bv.unsigned_sub in H | rewrite bv.unsigned_negate in H
    | rewrite bv.unsigned_mul in H | rewrite unsigned_shiftl_c in H | rewrite unsigned_shiftr_c in H
    | rewrite sext_id32 in H ].

(* MuladdParamClose.bv_lin with subtraction and negation (the limb phase's
   addresses are END - c) *)
Ltac bv_lin_cc :=
  bv_rel_to_Z;
  try (apply bv.unsigned_inj);
  try (match goal with |- _ <> _ => let E := fresh "E" in intro E; apply (f_equal bv.unsigned) in E end);
  repeat match goal with
  | H : @eq (bv ?n) ?a ?b |- _ =>
      apply (f_equal bv.unsigned) in H; revert H
  | H : @eq (bv ?n) ?a ?b -> False |- _ =>
      let H' := fresh "Hne" in
      pose proof (fun E => H (bv.unsigned_inj a b E)) as H'; clear H; revert H'
  | H : ~ (@eq (bv ?n) ?a ?b) |- _ =>
      let H' := fresh "Hne" in
      pose proof (fun E => H (bv.unsigned_inj a b E)) as H'; clear H; revert H'
  end; intros;
  bv_lin_rw_cc;
  repeat match goal with H : _ |- _ => progress (bv_lin_rw_cc_in H) end;
  unfold bv.truncz, bv.ult, bv.ule in *;
  repeat match goal with x : bv _ |- _ =>
    lazymatch goal with _ : (0 <= bv.unsigned x < _)%Z |- _ => fail
                      | _ => pose proof (bv.unsigned_bounds x) end end;
  unfold bv.unsigned in *; cbn [bv.bin] in *; bv_consts; cbn [Z.of_N] in *;
  Z.to_euclidean_division_equations; lia.

(* MuladdParamClose.rv_leaf with bv_lin_cc, bv.sub/bv.negate kept folded *)
Ltac rv_leaf_core :=
  (* valToRelVal is the eta-reduced SyncVal: cbn leaves it folded *)
  try unfold ty.valToRelVal in *;
  cbn -[Erasure.inst_symprop] in *;
  cbn -[Erasure.inst_symprop bv.add bv.mul bv.sub bv.negate bv.shiftl bv.shiftr bv.land bv.sext
        bv.unsigned bv.of_N bv.ult bv.ule] in *;
  (* a relop/bool hypothesis is pointwise, `P_l /\ P_r` *)
  repeat match goal with H : ?A /\ ?A |- _ => destruct H as [H _]
                       | H : _ /\ _ |- _ => destruct H end;
  (* an equation between two pair literals is one per projection (bv_lin_cc
     reads only `@eq (bv _)` hypotheses) *)
  repeat match goal with H : @eq _ (ty.NonSyncVal _ _) (ty.NonSyncVal _ _) |- _ =>
    let Hl := fresh "Hl" in let Hr := fresh "Hr" in
    pose proof (f_equal ty.projLeftRV H) as Hl; pose proof (f_equal ty.projRightRV H) as Hr;
    cbn in Hl, Hr; clear H end;
  (* and so is a relop/bool goal: one leaf per projection *)
  repeat match goal with |- _ /\ _ => split end;
  first [ exact I
        | assumption | reflexivity | (f_equal; bv_lin_cc) | bv_lin_cc
        | (exfalso; bv_lin_cc) ].

Ltac rv_leaf_cc :=
  first
    [ rv_leaf_core
    | apply rv_app_nil_l
    (* a value fixed by an equation in the context (the loop's `sl = sd ++
       sr`): substitute it first *)
    | (cbn -[Erasure.inst_symprop] in *;
       progress (repeat match goal with H : ?v = _ |- _ => is_var v; subst v end);
       first [ reflexivity | rv_leaf_core ])
    (* only an evar-free equation, splitting only the values IN it: on a
       wrong angelic branch's leaf this would otherwise split every value in
       scope (2^k), measured as a >3x slowdown before this guard *)
    | (cbn -[Erasure.inst_symprop] in *;
       lazymatch goal with |- @eq (RelVal _) ?l ?r =>
         tryif has_evar l then fail else tryif has_evar r then fail else idtac end;
       repeat match goal with |- context [?v] =>
         is_var v; lazymatch type of v with RelVal _ => destruct v end end;
       cbn -[Erasure.inst_symprop bv.add bv.mul bv.sub bv.negate bv.shiftl bv.shiftr bv.land
             bv.sext bv.unsigned bv.of_N bv.ult bv.ule app] in *;
       f_equal;
       first [ bv_lin_cc
             (* a list identity (the remainder's value): associativity *)
             | (repeat rewrite <- List.app_assoc; reflexivity) ]) ].

Ltac mb_search_cc :=
  lazymatch goal with
  | |- exists _, _ =>
      (repeat eexists; repeat split;
       try (lazymatch goal with
            | |- Erasure.inst_eformula' _ _ => cbn -[Erasure.inst_symprop]
            | |- Erasure.inst_eq _ _ => cbn -[Erasure.inst_symprop] end);
       try mb_eq_evar); mb_search_cc
  | |- _ /\ _ => split; mb_search_cc
  | |- True => exact I
  | |- forall _, _ => intro; mb_search_cc
  | |- _ \/ _ => first [ left; mb_search_cc | right; mb_search_cc ]
  | |- _ => solve [ rv_leaf_cc ]
  end.

Ltac solve_cc_vc :=
  intros; vm_compute; solve_vc;
  try solve_symbase_fetch;
  cbn [Erasure.inst_symprop];
  cbn -[Erasure.inst_symprop] in * |- ;
  erasure_norm; cbn -[Erasure.inst_symprop];   (* Contracts.erasure_norm *)
  mb_search_cc.

(* the whole discharge: an angelic step leaves `∃ (_ : P), Q`, and eexists
   SHELVES the obligation P (for the function VC: everything from the loop
   block's entry on) -- bring the shelf back and close it the same way; all
   inside `solve` so that a negative control really fails.  No value evar is
   left to fill: the `_pub` binders keep plain-value witnesses out (2026-11-07) *)
Ltac solve_cc_all :=
  solve [ unshelve solve_cc_vc;
          try (cbn [Erasure.inst_symprop]; cbn -[Erasure.inst_symprop] in * |- ;
               erasure_norm; cbn -[Erasure.inst_symprop];
               unshelve mb_search_cc) ].

Definition ccf_instrs : list AST :=
  [ RISCV_JAL (bv.of_Z 8) X1   (* jal	L_8	# 0x0: jal 0x8 <br_ccopy> *)
  ; RISCV_JAL (bv.of_Z 60) X0   (* j	L_40	# 0x4: j 0x40 <_etext> *)
  ; BTYPE (bv.of_Z 52) X0 A3 RISCV_BEQ   (* beqz	a3, L_3c	# 0x8: beqz a3, 0x3c <.LBB0_3> *)
  ; RTYPE A0 X0 A0 RISCV_SUB   (* neg	a0, a0	# 0xc: neg a0, a0 *)
  ; RTYPE A3 A2 A3 RISCV_ADD   (* add	a3, a2, a3	# 0x10: add a3, a2, a3 *)
  ; LOAD (bv.of_Z 0) A2 A4 true BYTE   (* lbu	a4, 0(a2)	# 0x14: lbu a4, 0x0(a2) *)
  ; LOAD (bv.of_Z 0) A1 A5 true BYTE   (* lbu	a5, 0(a1)	# 0x18: lbu a5, 0x0(a1) *)
  ; ITYPE (bv.of_Z 1) A2 A6 RISCV_ADDI   (* addi	a6, a2, 1	# 0x1c: addi a6, a2, 0x1 *)
  ; RTYPE A4 A5 A4 RISCV_XOR   (* xor	a4, a5, a4	# 0x20: xor a4, a5, a4 *)
  ; RTYPE A0 A4 A4 RISCV_AND   (* and	a4, a4, a0	# 0x24: and a4, a4, a0 *)
  ; RTYPE A5 A4 A4 RISCV_XOR   (* xor	a4, a4, a5	# 0x28: xor a4, a4, a5 *)
  ; STORE (bv.of_Z 0) A4 A1 BYTE   (* sb	a4, 0(a1)	# 0x2c: sb a4, 0x0(a1) *)
  ; ITYPE (bv.of_Z 1) A1 A1 RISCV_ADDI   (* addi	a1, a1, 1	# 0x30: addi a1, a1, 0x1 *)
  ; ITYPE (bv.of_Z 0) A6 A2 RISCV_ADDI   (* mv	a2, a6	# 0x34: mv a2, a6 *)
  ; BTYPE (bv.of_Z (-36)) A3 A6 RISCV_BNE   (* bne	a6, a3, L_14	# 0x38: bne a6, a3, 0x14 <.LBB0_2> *)
  ; RISCV_JALR (bv.of_Z 0) X1 X0   (* ret		# 0x3c: ret *)
  ].

(* br_ccopy's own code, from its first instruction (byte offset 8) *)
Definition ccopy_instrs : list AST := List.skipn 2 ccf_instrs.
(* its loop: instructions 3..12 of ccopy_instrs (+12..+48) *)
Definition ccl_instrs : list AST := List.firstn 10 (List.skipn 3 ccopy_instrs).

Definition t_end {Σ} (a n : Term Σ ty_xlenbits) : Term Σ ty_xlenbits :=
  term_binop bop.bvadd a n.
Definition t_sub {Σ} (a b : Term Σ ty_xlenbits) : Term Σ ty_xlenbits :=
  term_binop bop.bvsub a b.
Definition t_lit {Σ} (k : nat) : Term Σ ty_xlenbits := term_val ty_xlenbits (bv.of_N (N.of_nat k)).

(* `x0 :: .. :: xk :: tl` *)
Fixpoint cons_terms {Σ σ} (xs : list (Term Σ σ)) (tl : Term Σ (ty.list σ)) : Term Σ (ty.list σ) :=
  match xs with
  | nil => tl
  | List.cons x xs => term_binop bop.cons x (cons_terms xs tl)
  end.
Definition lnil {Σ σ} : Term Σ (ty.list σ) := term_val (ty.list σ) nil.
(* the four header bytes *)
Definition hl4 {Σ σ} (a b c d : Term Σ σ) : list (Term Σ σ) :=
  List.cons a (List.cons b (List.cons c (List.cons d nil))).

(* ------------------------------------------------------------------------ *)
(* 1. THE LOOP (PLAN-arrv-auto P3: a non-tail self-call)                    *)
(* ------------------------------------------------------------------------ *)
(* The contract states only the unprocessed SUFFIX.  FIXED: the code base q,*)
(* the source START S and END E (A3), the destination end F, the mask M     *)
(* (A0 = -ctl), the header bytes h0..h3 and the limbs' values sl (src), dl  *)
(* (dst, old).  ENTRY: the cursors p (src), r (dst), the count c and the    *)
(* two suffix values.  The PHASE is the cursor's offset p - S: header byte  *)
(* k (p = S + k) has both suffixes `h_k :: .. :: h3 :: limbs`, so the take's *)
(* equation decomposes, both bytes ARE h_k and the stored ((h ^ h) & M) ^ h  *)
(* pevals to h_k; the limbs (4 <= p - S) are unconstrained.  At a self-call *)
(* p - S is a literal plus one, so the solver folds every wrong phase guard *)
(* to a false constant and prunes it while executing (an angelic phase      *)
(* variable left them to the leaf search: 4x slower).  The limb disjunct   *)
(* comes FIRST so a limb self-call takes it without trying the headers.    *)
(* The post keeps the destination's remaining header bytes under the same  *)
(* guards.  No ghosts: auto-open takes both cells, auto-close folds them    *)
(* back onto what the self-call returned.                                   *)
Definition cclF : LCtx :=
  ["q"∷ty_xlenbits; "S"∷ty_xlenbits; "E"∷ty_xlenbits; "F"∷ty_xlenbits; "M"∷ty_xlenbits;
   "h0"∷clem_cell_ty 1; "h1"∷clem_cell_ty 1; "h2"∷clem_cell_ty 1; "h3"∷clem_cell_ty 1;
   "sl"∷clemv_ty 1; "dl"∷clemv_ty 1].
Definition cclE : LCtx :=
  ["p"∷ty_xlenbits; "r"∷ty_xlenbits; "c"∷ty_xlenbits;
   "srest"∷clemv_ty 1; "drest"∷clemv_ty 1].
Definition cclCtx : LCtx := cclF ▻▻ cclE.

(* header byte k: p = S + k *)
Definition ccl_at {Σ} (p S : Term Σ ty_xlenbits) (k : nat) : Assertion Σ :=
  asn.formula (formula_relop bop.eq p (t_end S (t_lit k))).
(* the limbs: 4 <= p - S *)
Definition ccl_limbs {Σ} (p S : Term Σ ty_xlenbits) : Assertion Σ :=
  asn.formula (formula_relop bop.bvule (t_lit 4) (t_sub p S)).

(* `nz := false` drops `c <> 0` (negative control (c3)) *)
Definition ccl_pre_g (nz : bool) (ts td : string) : Assertion (cclCtx ▻ "a"∷ty_xlenbits) :=
  let hs := hl4 (term_var "h0") (term_var "h1") (term_var "h2") (term_var "h3") in
  let hdr k :=
    ( ccl_at (term_var "p") (term_var "S") k
      ∗ asn.formula (formula_propeq (term_var "srest") (cons_terms (List.skipn k hs) (term_var "sl")))
      ∗ asn.formula (formula_propeq (term_var "drest") (cons_terms (List.skipn k hs) (term_var "dl"))) )%asn in
  ( A2 ↦ᵣ term_var "p" ∗ A1 ↦ᵣ term_var "r" ∗ A3 ↦ᵣ term_var "E" ∗ A0 ↦ᵣ term_var "M"
    ∗ asn.exist "v4" ty_xlenbits (A4 ↦ᵣ term_var "v4")
    ∗ asn.exist "v5" ty_xlenbits (A5 ↦ᵣ term_var "v5")
    ∗ asn.exist "v6" ty_xlenbits (A6 ↦ᵣ term_var "v6")
    ∗ secLeakvar "p" ∗ secLeakvar "r" ∗ secLeakvar "E" ∗ secLeakvar "S"
    ∗ clem_arrv_angelic 1 1 ts (term_var "p") (term_var "c") (term_var "E") (term_var "srest")
    ∗ clem_arrv_angelic 1 1 td (term_var "r") (term_var "c") (term_var "F") (term_var "drest")
    ∗ secLeakvar "c" ∗ (if nz then clem_nonzero (term_var "c") else ⊤%asn)
    ∗ asn.formula (formula_relop bop.eq (term_var "E") (t_end (term_var "p") (term_var "c")))
    ∗ asn.or
        ( ccl_limbs (term_var "p") (term_var "S")
          ∗ asn.formula (formula_relop bop.bvult (t_sub (term_var "p") (term_var "S"))
                                                 (t_sub (term_var "E") (term_var "S"))) )
        (asn.or (hdr 0%nat) (asn.or (hdr 1%nat) (asn.or (hdr 2%nat) (hdr 3%nat))))
    (* the count does not wrap (br_ccopy's n = nl + 4, nl < 2^31): at the
       last header byte 3 + c must not wrap for the limb guard; on E - S it
       could (c = -1) *)
    ∗ asn.formula (formula_relop bop.bvult (term_var "c")
                                           (term_val ty_xlenbits (bv.of_N 0x80000005))) )%asn.
Definition ccl_pre := ccl_pre_g true.

(* the source suffix unchanged; the destination suffix keeps its remaining
   header bytes, its limbs unnamed.  `_g`: the source's value `sv` and the
   destination's limb-phase assertion `dlimb` as parameters (negative
   controls (c1), (c2)) *)
Definition cclP : LCtx := cclCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits.
Definition ccl_post_g (ts td : string) (sv : Term cclP (clemv_ty 1)) (dlimb : Assertion cclP)
    : Assertion cclP :=
  let dst k :=
    ( ccl_at (term_var "p") (term_var "S") k
      ∗ asn.exist "dl'" (clemv_ty 1)
          (clem_arrv_angelic 1 1 td (term_var "r") (term_var "c") (term_var "F")
             (cons_terms (List.skipn k (hl4 (term_var "h0") (term_var "h1") (term_var "h2") (term_var "h3")))
                (term_var "dl'"))) )%asn in
  ( clem_arrv_angelic 1 1 ts (term_var "p") (term_var "c") (term_var "E") sv
    ∗ asn.or (ccl_limbs (term_var "p") (term_var "S") ∗ dlimb)
        (asn.or (dst 0%nat) (asn.or (dst 1%nat) (asn.or (dst 2%nat) (dst 3%nat))))
    ∗ asn.exist "w0" ty_xlenbits (A0 ↦ᵣ term_var "w0")
    ∗ asn.exist "w1" ty_xlenbits (A1 ↦ᵣ term_var "w1")
    ∗ asn.exist "w2" ty_xlenbits (A2 ↦ᵣ term_var "w2")
    ∗ asn.exist "w3" ty_xlenbits (A3 ↦ᵣ term_var "w3")
    ∗ asn.exist "w4" ty_xlenbits (A4 ↦ᵣ term_var "w4")
    ∗ asn.exist "w5" ty_xlenbits (A5 ↦ᵣ term_var "w5")
    ∗ asn.exist "w6" ty_xlenbits (A6 ↦ᵣ term_var "w6") )%asn.
Definition ccl_post (ts td : string) : Assertion cclP :=
  ccl_post_g ts td (term_var "srest")
    (asn.exist "dd" (clemv_ty 1)
       (clem_arrv_angelic 1 1 td (term_var "r") (term_var "c") (term_var "F") (term_var "dd"))).

Definition cclSpec (ts td : string) : SegSpec cclF cclE :=
  MkSegSpec "q" (ExitOff 40) ccl_instrs 14 [] (ccl_pre ts td) (ccl_post ts td).

Definition cclRec (ts td : string) : @CFGVerifierContract cclCtx := ss_contract (cclSpec ts td).
Definition cclBlk (ts td : string) : BlkAnnot := ss_blk (cclSpec ts td).

Definition ccl_annot : list AnnotInstr := List.map AST_AnnotInstr ccl_instrs.

Lemma valid_ccl_loop : cfg_vc_loop (cclBlk "vs" "dv") ccl_annot.
Proof. Time solve_cc_all. Qed.

(* NEGATIVE CONTROLS for the ghost-free loop (each must FAIL; the RsaMemcpy
   template) *)
Definition ccl_blk_with (pre : Assertion (cclCtx ▻ "a"∷ty_xlenbits)) (post : Assertion cclP)
    : BlkAnnot :=
  {| blk_fixed := cclF; blk_entry := cclE;
     blk_contract := gen_seg_contract (term_var "q") (term_var "q") ccl_instrs 40 14 [] pre post |}.
Definition ccl_dkeep : Assertion cclP :=
  clem_arrv_angelic 1 1 "dv" (term_var "r") (term_var "c") (term_var "F") (term_var "drest").

(* (c1) the destination's limbs keep their old value (under a secret ctl
   they hold either array's bytes) *)
Goal cfg_vc_loop (ccl_blk_with (ccl_pre "vs" "dv") (ccl_post_g "vs" "dv" (term_var "srest") ccl_dkeep))
  ccl_annot.
Proof. Time Fail solve_cc_all. Abort.
(* (c2) the source claimed to hold the destination's old value *)
Goal cfg_vc_loop (ccl_blk_with (ccl_pre "vs" "dv")
  (ccl_post_g "vs" "dv" (term_var "drest")
     (asn.exist "dd" (clemv_ty 1)
        (clem_arrv_angelic 1 1 "dv" (term_var "r") (term_var "c") (term_var "F") (term_var "dd")))))
  ccl_annot.
Proof. Time Fail solve_cc_all. Abort.
(* (c3) no `c <> 0`: auto-open's take_first cannot fire *)
Goal cfg_vc_loop (ccl_blk_with (ccl_pre_g false "vs" "dv") (ccl_post "vs" "dv")) ccl_annot.
Proof. Time Fail solve_cc_all. Abort.

(* ------------------------------------------------------------------------ *)
(* 2. br_ccopy, ITS EXIT THE RETURN ADDRESS                                 *)
(* ------------------------------------------------------------------------ *)
(* r: the return address; ctl (A0, SECRET); dst d (A1), src s (A2), len n   *)
(* (A3) = nl + 4.  Both arrays START with the same four bytes h0..h3 (the  *)
(* negative control below: the destination's in another order).            *)
Definition ccfCtx : LCtx :=
  ["q"∷ty_xlenbits; "r"∷ty_xlenbits; "s"∷ty_xlenbits; "d"∷ty_xlenbits; "n"∷ty_xlenbits;
   "nl"∷ty_xlenbits; "ctl"∷ty_xlenbits;
   "h0"∷clem_cell_ty 1; "h1"∷clem_cell_ty 1; "h2"∷clem_cell_ty 1; "h3"∷clem_cell_ty 1;
   "sl"∷clemv_ty 1; "dl"∷clemv_ty 1].

Definition ccf_pre_g (swap : bool) (ts td : string) : Assertion (ccfCtx ▻ "a"∷ty_xlenbits) :=
  let hs := hl4 (term_var "h0") (term_var "h1") (term_var "h2") (term_var "h3") in
  let dhs := if swap then hl4 (term_var "h1") (term_var "h0") (term_var "h2") (term_var "h3") else hs in
  ( X1 ↦ᵣ term_var "r"
    ∗ A2 ↦ᵣ term_var "s" ∗ secLeakvar "s"
    ∗ A1 ↦ᵣ term_var "d" ∗ secLeakvar "d"
    ∗ A3 ↦ᵣ term_var "n" ∗ secLeakvar "n"
    ∗ A0 ↦ᵣ term_var "ctl"
    ∗ asn.formula (formula_propeq (term_var "n") (clem_off (term_var "nl") 4))
    ∗ secLeakvar "nl" ∗ clem_nonzero (term_var "nl")
    ∗ asn.formula (formula_relop bop.bvult (term_var "nl") (term_val ty_xlenbits (bv.of_N 0x80000000)))
    ∗ clem_arrv 1 1 ts (term_var "s") (term_var "n") (t_end (term_var "s") (term_var "n"))
        (cons_terms hs (term_var "sl"))
    ∗ clem_arrv 1 1 td (term_var "d") (term_var "n") (t_end (term_var "d") (term_var "n"))
        (cons_terms dhs (term_var "dl")) )%asn.
Definition ccf_pre := ccf_pre_g false.

(* the source unchanged; the destination with the SAME header bytes (so a
   caller keeps their publicness by framing), limbs unnamed *)
Definition ccf_post (ts td : string) : Assertion (ccfCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( X1 ↦ᵣ term_var "r"
    ∗ clem_arrv 1 1 ts (term_var "s") (term_var "n") (t_end (term_var "s") (term_var "n"))
        (cons_terms (hl4 (term_var "h0") (term_var "h1") (term_var "h2") (term_var "h3")) (term_var "sl"))
    ∗ asn.exist "dl'" (clemv_ty 1)
        (clem_arrv 1 1 td (term_var "d") (term_var "n") (t_end (term_var "d") (term_var "n"))
           (cons_terms (hl4 (term_var "h0") (term_var "h1") (term_var "h2") (term_var "h3"))
              (term_var "dl'")))
    ∗ asn.exist "w0" ty_xlenbits (A0 ↦ᵣ term_var "w0")
    ∗ asn.exist "w1" ty_xlenbits (A1 ↦ᵣ term_var "w1")
    ∗ asn.exist "w2" ty_xlenbits (A2 ↦ᵣ term_var "w2")
    ∗ asn.exist "w3" ty_xlenbits (A3 ↦ᵣ term_var "w3")
    ∗ asn.exist "w4" ty_xlenbits (A4 ↦ᵣ term_var "w4")
    ∗ asn.exist "w5" ty_xlenbits (A5 ↦ᵣ term_var "w5")
    ∗ asn.exist "w6" ty_xlenbits (A6 ↦ᵣ term_var "w6") )%asn.

Definition ccf_regs : list reg_spec_rel := [ (A4, Secret); (A5, Secret); (A6, Secret) ].

Definition ccfSpec_g (swap : bool) (ts td : string) : SegSpec ccfCtx [ctx] :=
  MkSegSpec "q" (ExitRet "r") ccopy_instrs 12 ccf_regs (ccf_pre_g swap ts td) (ccf_post ts td).

Definition ccfRec_g (swap : bool) (ts td : string) : @CFGVerifierContract ccfCtx :=
  ss_contract (ccfSpec_g swap ts td).
Definition ccfRec := ccfRec_g false.
Definition ccfBlk (ts td : string) : BlkAnnot := ss_blk (ccfSpec_g false ts td).

Definition cl (k : CLem) : Annot := AnnotCLemma k.

(* No ghosts: the loop block on instruction 3 (after the `add a3`; the
   beqz's taken path is refuted, n = nl + 4 with nl < 2^31) takes the whole
   arrays as its phase-0 suffixes and returns them, the destination with its
   header bytes h0..h3 -- exactly the post. *)
Definition ccf_annot (ts td : string) : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before := nil ; ai_instr := ins ; ai_ghost_after := nil
               ; ai_block := if Nat.eqb i 3 then Some (cclBlk ts td) else None |})
    (List.combine (List.seq 0 (length ccopy_instrs)) ccopy_instrs).

Lemma valid_ccf : cfg_vc_loop (selfBlk (ccfRec "vs" "dv")) (ccf_annot "vs" "dv").
Proof. Time solve_cc_all. Qed.

(* NEGATIVE CONTROL: the destination starts with the same header bytes in
   another order (h1 h0 h2 h3).  Under the secret ctl the result keeps either
   array's bytes, so the post's `h0 h1 h2 h3` is false -- refused *)
Goal cfg_vc_loop (selfBlk (ccfRec_g true "vs" "dv")) (ccf_annot "vs" "dv").
Proof. Fail solve_cc_all. Abort.
