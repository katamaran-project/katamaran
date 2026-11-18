(* ========================================================================= *)
(* Example/Rsa/RsaLookup.v -- PLAN-rsa.md Phase 5c: br_i31_modpow_opt's     *)
(* constant-time WINDOW LOOKUP (src/int/i31_modpow2.c)                      *)
(*                                                                           *)
(*     for (u = 1; u < (1 << k); u ++) {                                    *)
(*       mask = -EQ(u, bits); base += mwlen;                                *)
(*       for (v = 1; v < mwlen; v ++) t2[v] |= mask & base[v];              *)
(*     }                                                                     *)
(*                                                                           *)
(* LIGHT, VCs only.  Indices into RsaModpowLink.mp_instrs (modpow at 0):    *)
(*   181..183  s9 := max(1 << k, 2)          (li a0,2; bltu a0,s9; li s9,2) *)
(*   184..186  u := 1 (a0); a1 := 12(sp), slot 1's limb 1; j -> 190        *)
(*   187..189  .LBB0_25 the u-LATCH: u++, a1 += s11 (4*mwlen),             *)
(*             beq u, s9 -> 205                                              *)
(*   190..192  .LBB0_26 the u-BODY's head: bltu mwlen(s8), 2(t0) -> 187;   *)
(*             a2 := a1 (slot cursor), a3 := a7 (&t2[1])                    *)
(*   193..203  .LBB0_28 the v-LOOP: t2[v] |= (-(u == bits)) & slot[v],     *)
(*             until a3 = s2 (t2's end)                                     *)
(*   204       j -> 187                                                      *)
(*   205       .LBB0_29 (the exit)                                           *)
(*                                                                           *)
(* The table is one flat secret word array (D14), cut done / slot / rest;  *)
(* its cursor moves by the SYMBOLIC stride 4*mwlen (D16: the rest's count   *)
(* is mwlen * (s9 - u)).  bits (s7) is secret: the mask is xor/snez/addi on *)
(* it, never a branch.  The v-bound is the PADDED mwlen, so each slot's     *)
(* padding word is read too (D17).                                           *)
(* ========================================================================= *)
From Katamaran Require Import RiscvPmp.CFGVer.Example.Prelude.
From Katamaran Require Import RiscvPmp.CFGVer.GenSegment.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamClose.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamLoopN.
From Katamaran Require Import RiscvPmp.CFGVer.Example.InvLint.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaModpowLink.

(* ------------------------------------------------------------------------ *)
(* 1. THE v-LOOP (.LBB0_28): mp indices 193..203, exit 204 (offset 44).     *)
(*    a2 = &slot[v], a3 = &t2[v], s2 = t2's end; a0 = u, s7 = bits.          *)
(*    Do-while, entered with c <> 0.                                         *)
(* ------------------------------------------------------------------------ *)
(* SUFFIX form (MuladdParamLoopN, RsaMontymul.mmtSpec): the slot's limbs    *)
(* "ts" (read-only, same value back) and t2's limbs "t2" (overwritten, any  *)
(* value back), both c to go.  FIXED: the code base q, the slot's and t2's  *)
(* ends eS, eT, u and bits.  ENTRY: c and the two suffix values.  No        *)
(* ghosts: auto-open takes both cells, auto-close folds them back.          *)
Definition vl_instrs : list AST := List.firstn 11 (List.skipn 193 mp_instrs).

Definition vlF : LCtx :=
  ["q"∷ty_xlenbits; "eS"∷ty_xlenbits; "eT"∷ty_xlenbits; "u"∷ty_xlenbits;
   "bits"∷ty_xlenbits].
Definition vlE : LCtx := ["c"∷ty_xlenbits; "rs"∷clemv_ty 4; "rt"∷clemv_ty 4].
Definition vlCtx : LCtx := vlF ▻▻ vlE.

Definition vl_scratch {Σ} : Assertion Σ :=
  ( asn.exist "w14" ty_xlenbits (A4 ↦ᵣ term_var "w14")
    ∗ asn.exist "w15" ty_xlenbits (A5 ↦ᵣ term_var "w15")
    ∗ asn.exist "w16" ty_xlenbits (A6 ↦ᵣ term_var "w16") )%asn.

(* the registers the loop only reads *)
Definition vl_fixed {Σ} (eT u bits : Term Σ ty_xlenbits) : Assertion Σ :=
  ( S2 ↦ᵣ eT ∗ A0 ↦ᵣ u ∗ S7 ↦ᵣ bits )%asn.

(* `_g`: with or without `c <> 0` (negative control (c2)) *)
Definition vl_pre_g (nz : Assertion (vlCtx ▻ "a"∷ty_xlenbits))
    : Assertion (vlCtx ▻ "a"∷ty_xlenbits) :=
  ( clem_arrv 4 4 "ts" (ln_back (term_var "eS") (term_var "c") 0) (term_var "c")
      (term_var "eS") (term_var "rs")
    ∗ clem_arrv 4 4 "t2" (ln_back (term_var "eT") (term_var "c") 0) (term_var "c")
      (term_var "eT") (term_var "rt")
    ∗ A2 ↦ᵣ ln_back (term_var "eS") (term_var "c") 0
    ∗ A3 ↦ᵣ ln_back (term_var "eT") (term_var "c") 0
    ∗ vl_fixed (term_var "eT") (term_var "u") (term_var "bits")
    ∗ secLeakvar "c" ∗ nz
    ∗ asn.formula (formula_relop bop.bvult (term_var "c")
                     (term_val ty_xlenbits (bv.of_N 0x40000000)))
    ∗ secLeakvar "eS" ∗ secLeakvar "eT"
    ∗ vl_scratch )%asn.
Definition vl_pre : Assertion (vlCtx ▻ "a"∷ty_xlenbits) :=
  vl_pre_g (asn.formula (formula_relop bop.neq (term_var "c") (term_val ty_xlenbits bv.zero))).

(* at the exit: the slot unchanged, t2's suffix any value; the cursors
   scratch (the u-latch does not read them).  `_g`: t2's value as a
   parameter (negative control (c1)) *)
Definition vlP : LCtx := vlCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits.
Definition vl_post_g (t2v : Assertion vlP) : Assertion vlP :=
  ( clem_arrv 4 4 "ts" (ln_back (term_var "eS") (term_var "c") 0) (term_var "c")
      (term_var "eS") (term_var "rs")
    ∗ t2v
    ∗ vl_fixed (term_var "eT") (term_var "u") (term_var "bits")
    ∗ asn.exist "w12" ty_xlenbits (A2 ↦ᵣ term_var "w12")
    ∗ asn.exist "w13" ty_xlenbits (A3 ↦ᵣ term_var "w13")
    ∗ vl_scratch )%asn.
Definition vl_post : Assertion vlP :=
  vl_post_g
    (asn.exist "rt'" (clemv_ty 4)
       (clem_arrv 4 4 "t2" (ln_back (term_var "eT") (term_var "c") 0) (term_var "c")
          (term_var "eT") (term_var "rt'"))).

Definition vlSpec : SegSpec vlF vlE :=
  MkSegSpec "q" (ExitOff 44) vl_instrs 16 [] vl_pre vl_post.
Definition vlRec : @CFGVerifierContract vlCtx := ss_contract vlSpec.
Definition vlBlk : BlkAnnot := ss_blk vlSpec.

Definition vl_annot : list AnnotInstr := List.map AST_AnnotInstr vl_instrs.

Example vl_lint : (unbare_exists vl_pre, unbare_exists vl_post) = ([], []) := eq_refl.

Lemma valid_vl_loop : cfg_vc_loop vlBlk vl_annot.
Proof. Time solve_mb_vc. Qed.

(* NEGATIVE CONTROLS (each must FAIL) *)
(* (c1) t2 claimed unchanged (the OR may change it) *)
Goal cfg_vc_loop (ss_blk (MkSegSpec (F := vlF) (E := vlE) "q" (ExitOff 44) vl_instrs 16 []
                    vl_pre
                    (vl_post_g (clem_arrv 4 4 "t2" (ln_back (term_var "eT") (term_var "c") 0)
                                  (term_var "c") (term_var "eT") (term_var "rt")))))
                 vl_annot.
Proof. Time Fail solve [solve_mb_vc]. Abort.
(* (c2) no `c <> 0`: the first trip's take cannot fire *)
Goal cfg_vc_loop (ss_blk (MkSegSpec (F := vlF) (E := vlE) "q" (ExitOff 44) vl_instrs 16 []
                    (vl_pre_g ⊤%asn) vl_post)) vl_annot.
Proof. Time Fail solve [solve_mb_vc]. Abort.

(* ------------------------------------------------------------------------ *)
(* 2. THE u-BODY (.LBB0_26): mp indices 190..204, exit the u-latch 187 (its *)
(*    own base - 12); the v-loop a block at 3.                               *)
(* ------------------------------------------------------------------------ *)
(* q: the code base; eT: t2's end = s2 = the table's start (slot 1's header *)
(* sits right after t2); m: mwlen (s8, padded); s9: 1 << k after the clamp; *)
(* bits (s7, secret); u (a0) the slot index, the only varying variable.     *)
(* The table is cut at slot u (D14, D16): done "td" = slots 1..u-1 (count   *)
(* m*(u-1), the latch's), rest "tr" = slots u..s9-1 (count m*(s9-u)) from   *)
(* P = eT + 4*m*(u-1); a1 = P + 4 (slot u's limb 1).  Both counts are ring  *)
(* terms in u, so peval's normaliser makes the latch's arithmetic           *)
(* syntactic.  The body cuts slot u "ts" off "tr" (split at s8 = m), takes  *)
(* its header word (not read), hands the limbs to the v-loop, puts the      *)
(* header back.  The table's and t2's values are not tracked.               *)
Definition cl (k : CLem) : Annot := AnnotCLemma k.
Definition tv {Σ} (z : Z) : Term Σ ty_xlenbits := term_val ty_xlenbits (bv.of_Z z).
Definition tm {Σ} (a b : Term Σ ty_xlenbits) : Term Σ ty_xlenbits := term_binop bop.bvmul a b.
(* a - b, as peval writes it *)
Definition tsb {Σ} (a b : Term Σ ty_xlenbits) : Term Σ ty_xlenbits :=
  term_binop bop.bvadd a (tm (tv (-1)) b).

Definition ulF : LCtx :=
  ["q"∷ty_xlenbits; "eT"∷ty_xlenbits; "m"∷ty_xlenbits; "s9"∷ty_xlenbits;
   "bits"∷ty_xlenbits].
Definition ulE : LCtx := ["u"∷ty_xlenbits].
Definition ulCtx : LCtx := ulF ▻▻ ulE.

(* the cut, as terms in eT, m, s9 and the slot index u *)
Definition ul_P {Σ} (eT m u : Term Σ ty_xlenbits) : Term Σ ty_xlenbits :=
  t_add4n eT (tm m (t_add u (-1))).
Definition ul_kr {Σ} (m s9 u : Term Σ ty_xlenbits) : Term Σ ty_xlenbits :=
  tm m (tsb s9 u).
Definition ul_E {Σ} (eT m s9 : Term Σ ty_xlenbits) : Term Σ ty_xlenbits :=
  t_add4n eT (tm m (t_add s9 (-1))).

(* the registers the body only reads; a0 = u, a1 = slot u's limb 1 *)
Definition ul_regs {Σ} (eT m s9 bits u : Term Σ ty_xlenbits) : Assertion Σ :=
  ( S2 ↦ᵣ eT ∗ A7 ↦ᵣ t_add (t_add4n eT (tm (tv (-1)) m)) 4
    ∗ S8 ↦ᵣ m ∗ T0 ↦ᵣ tv 2 ∗ S7 ↦ᵣ bits ∗ S9 ↦ᵣ s9
    ∗ S11 ↦ᵣ tm (tv 4) m
    ∗ A0 ↦ᵣ u ∗ A1 ↦ᵣ t_add (ul_P eT m u) 4 )%asn.

(* t2[1..m): any value (the lookup ORs into it) *)
Definition ul_t2 {Σ} (eT m : Term Σ ty_xlenbits) : Assertion Σ :=
  asn.exist "rt" (clemv_ty 4)
    (clem_arrv 4 4 "t2" (subst (t_add (t_add4n eT (tm (tv (-1)) m)) 4) sub_wk1)
       (subst (t_add m (-1)) sub_wk1) (subst eT sub_wk1) (term_var "rt")).

Definition ul_scratch {Σ} : Assertion Σ :=
  ( asn.exist "w12" ty_xlenbits (A2 ↦ᵣ term_var "w12")
    ∗ asn.exist "w13" ty_xlenbits (A3 ↦ᵣ term_var "w13")
    ∗ vl_scratch )%asn.

(* the context facts: m >= 2 (the bltu s8, t0 guard is dead, the v-loop
   runs), m < 2^12, s9 <= 32 (k <= 5: no wrap in m*(s9-u)), 1 <= u < s9 *)
Definition ul_facts : Assertion (ulCtx ▻ "a"∷ty_xlenbits) :=
  ( asn.formula (formula_relop bop.bvule (tv 2) (term_var "m"))
    ∗ asn.formula (formula_relop bop.bvult (term_var "m") (tv 4096))
    ∗ asn.formula (formula_relop bop.bvule (term_var "s9") (tv 32))
    ∗ asn.formula (formula_relop bop.bvule (tv 1) (term_var "u"))
    ∗ secLeakvar "eT" ∗ secLeakvar "m" ∗ secLeakvar "s9" ∗ secLeakvar "u" )%asn.

(* `_g`: with or without `u < s9` (negative control (c2)) *)
Definition ulb_pre_g (lt : Assertion (ulCtx ▻ "a"∷ty_xlenbits))
    : Assertion (ulCtx ▻ "a"∷ty_xlenbits) :=
  ( asn.exist "vr" (clemv_ty 4)
      (clem_arrv 4 4 "tr"
         (ul_P (term_var "eT") (term_var "m") (term_var "u"))
         (ul_kr (term_var "m") (term_var "s9") (term_var "u"))
         (ul_E (term_var "eT") (term_var "m") (term_var "s9")) (term_var "vr"))
    ∗ ul_t2 (term_var "eT") (term_var "m")
    ∗ ul_regs (term_var "eT") (term_var "m") (term_var "s9") (term_var "bits") (term_var "u")
    ∗ lt ∗ ul_facts
    ∗ ul_scratch )%asn.
Definition ulb_pre : Assertion (ulCtx ▻ "a"∷ty_xlenbits) :=
  ulb_pre_g (asn.formula (formula_relop bop.bvult (term_var "u") (term_var "s9"))).

(* the latch's entry: slot u "ts" cut off, the rest "tr" after it *)
Definition ulP : LCtx := ulCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits.
Definition ulb_cut {Σ} (eT m s9 u : Term Σ ty_xlenbits) : Assertion Σ :=
  ( asn.exist "vs" (clemv_ty 4)
      (clem_arrv 4 4 "ts" (subst (ul_P eT m u) sub_wk1) (subst m sub_wk1)
         (subst (t_add4n (ul_P eT m u) m) sub_wk1) (term_var "vs"))
    ∗ asn.exist "vr" (clemv_ty 4)
      (clem_arrv 4 4 "tr" (subst (t_add4n (ul_P eT m u) m) sub_wk1)
         (subst (tsb (ul_kr m s9 u) m) sub_wk1)
         (subst (ul_E eT m s9) sub_wk1) (term_var "vr")) )%asn.
Definition ulb_post : Assertion ulP :=
  ( ulb_cut (term_var "eT") (term_var "m") (term_var "s9") (term_var "u")
    ∗ ul_t2 (term_var "eT") (term_var "m")
    ∗ ul_regs (term_var "eT") (term_var "m") (term_var "s9") (term_var "bits") (term_var "u")
    ∗ ul_scratch )%asn.

Definition ulb_instrs : list AST := List.firstn 15 (List.skipn 190 mp_instrs).

Definition ulbSpec : SegSpec ulF ulE :=
  MkSegSpec "q" (ExitOff 4294967284) ulb_instrs 30 [] ulb_pre ulb_post.
Definition ulbRec : @CFGVerifierContract ulCtx := ss_contract ulbSpec.
Definition ulbBlk : BlkAnnot := ss_blk ulbSpec.

(* 2 (mv a3,a7), before the v-loop block: slot u cut off the rest at
   s8 = m, its header word taken; 3 the v-loop: a BLOCK; 14 (j 187): the
   header back.  `_g`: the cut as a parameter (negative control (c2)) *)
Definition ulb_annot_g (cut : list Annot) : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before :=
                   if Nat.eqb i 14 then [ cl (clem_arrv_add_first 4 4 "ts") ] else nil
               ; ai_instr := ins
               ; ai_ghost_after := if Nat.eqb i 2 then cut else nil
               ; ai_block := if Nat.eqb i 3 then Some vlBlk else None |})
    (List.combine (List.seq 0 (length ulb_instrs)) ulb_instrs).
Definition ulb_annot : list AnnotInstr :=
  ulb_annot_g [ cl (clem_arrv_split 4 4 "tr" "ts" "tr" S8)
              ; cl (clem_arrv_take_first 4 4 "ts") ].

Example ulb_lint : (unbare_exists ulb_pre, unbare_exists ulb_post) = ([], []) := eq_refl.

(* THE LOCAL CLOSER ARM (D16).  The split's premise `m <=u m*(s9-u)` is
   nonlinear; peval hands it over as `m <=u -1*u*m + s9*m`.  It holds in Z:
   (s9-u)*m < 2^17 does not wrap, and s9 - u >= 1. *)
Lemma lu_split_le (m s u : bv 32) :
  bv.ule (bv.of_N 2) m -> bv.ult m (bv.of_N 4096) -> bv.ule s (bv.of_N 32) -> bv.ult u s ->
  bv.ule m (bv.add (bv.mul (bv.mul (bv.of_N 0xffffffff) u) m) (bv.mul s m)).
Proof.
  intros. bv_rel_to_Z.
  rewrite bv.unsigned_add. rewrite (bv.unsigned_mul (bv.mul _ u) m).
  rewrite (bv.unsigned_mul _ u). rewrite (bv.unsigned_mul s m).
  pose proof (bv.unsigned_bounds m). pose proof (bv.unsigned_bounds s).
  pose proof (bv.unsigned_bounds u).
  change (bv.unsigned (bv.of_N (n:=32) 2)) with 2%Z in *.
  change (bv.unsigned (bv.of_N (n:=32) 4096)) with 4096%Z in *.
  change (bv.unsigned (bv.of_N (n:=32) 32)) with 32%Z in *.
  change (bv.unsigned (bv.of_N (n:=32) 4294967295)) with (2^32 - 1)%Z in *.
  unfold bv.truncz. change (bv.exp2 32) with (2^32)%Z in *.
  revert H H0 H1 H2 H3 H4 H5.
  generalize (bv.unsigned m) (bv.unsigned s) (bv.unsigned u).
  intros M S U HM HS HU H2 H4096 H32 HUS.
  change (2 ^ Z.of_nat 32)%Z with 4294967296%Z in *.
  change (2 ^ 32 - 1)%Z with 4294967295%Z in *.
  rewrite Zmult_mod_idemp_l. rewrite Zplus_mod_idemp_l. rewrite Zplus_mod_idemp_r.
  replace (4294967295 * U * M + S * M)%Z with ((S - U) * M + (U * M) * 4294967296)%Z by ring.
  rewrite Z.mod_add; [|lia]. rewrite Z.mod_small; [nia|nia].
Qed.

(* MuladdParamClose.rv_leaf's preprocessing, then the lemma *)
Ltac lu_leaf :=
  cbn -[Erasure.inst_symprop] in *;
  repeat match goal with v : RelVal _ |- _ =>
    is_var v; let l := fresh "l" in let r := fresh "r" in destruct v as [l r] end;
  cbn -[Erasure.inst_symprop bv.add bv.mul bv.shiftl bv.shiftr bv.land bv.sext bv.unsigned
        bv.of_N bv.ult bv.ule] in *;
  repeat match goal with H : ?A /\ ?A |- _ => destruct H as [H _]
                       | H : _ /\ _ |- _ => destruct H end;
  repeat match goal with |- _ /\ _ => split end;
  apply lu_split_le; assumption.

(* THE CLAMP ARM (section 4).  On `li s9,2`'s path the solver knows
   2 <=u s9 and s9 <=u 2 but does not conclude s9 = 2; the table's count
   m*(s9-1) and its end then need it.  Antisymmetry, substitute, rv_leaf. *)
Lemma lu_ule_antisym (a b : bv 32) : bv.ule a b -> bv.ule b a -> a = b.
Proof. intros. bv_rel_to_Z. apply bv.unsigned_inj. lia. Qed.

Ltac lu_clamp :=
  cbn -[Erasure.inst_symprop] in *;
  repeat match goal with H : ?A /\ ?A |- _ => destruct H as [H _] end;
  match goal with
  | H1 : bv.ule ?c ?v, H2 : bv.ule ?v ?d |- _ =>
      is_var v; assert (v = c) by (apply lu_ule_antisym; [exact H2 | exact H1]); subst v
  end;
  rv_leaf.

(* MuladdParamClose.mb_search / solve_mb_vc with the arms after rv_leaf *)
Ltac mb_search_lu :=
  lazymatch goal with
  | |- exists _, _ =>
      (repeat eexists; repeat split;
       try (lazymatch goal with
            | |- Erasure.inst_eformula' _ _ => cbn -[Erasure.inst_symprop ty.SyncVal]
            | |- Erasure.inst_eq _ _ => cbn -[Erasure.inst_symprop ty.SyncVal] end);
       try mb_eq_evar); mb_search_lu
  | |- _ /\ _ => split; mb_search_lu
  | |- True => exact I
  | |- forall _, _ => intro; mb_search_lu
  | |- _ \/ _ => first [ left; mb_search_lu | right; mb_search_lu ]
  | |- _ => first [ solve [ rv_leaf ] | solve [ lu_leaf ] | solve [ lu_clamp ] ]
  end.
Ltac solve_lu_vc :=
  intros; vm_compute; solve_vc;
  try solve_symbase_fetch;
  cbn [Erasure.inst_symprop];
  cbn -[Erasure.inst_symprop] in * |- ;
  erasure_norm; cbn -[Erasure.inst_symprop ty.SyncVal];
  mb_search_lu.

Lemma valid_ulb : cfg_vc_loop ulbBlk ulb_annot.
Proof. Time solve_lu_vc. Qed.

(* NEGATIVE CONTROLS (each must FAIL) *)
(* (c1) no cut: the v-loop block finds no "ts" *)
Goal cfg_vc_loop ulbBlk (ulb_annot_g []).
Proof. Time Fail solve [solve_lu_vc]. Abort.
(* (c2) no `u < s9`: s9 - u may wrap, the split's `m <=u m*(s9-u)` fails *)
Goal cfg_vc_loop (ss_blk (MkSegSpec (F := ulF) (E := ulE) "q" (ExitOff 4294967284) ulb_instrs 30 []
                    (ulb_pre_g ⊤%asn) ulb_post)) ulb_annot.
Proof. Time Fail solve [solve_lu_vc]. Abort.

(* ------------------------------------------------------------------------ *)
(* 3. THE u-LOOP (.LBB0_25): mp indices 187..204, the latch + the u-body as *)
(*    a block at 3; exit 205 (offset 72).                                    *)
(* ------------------------------------------------------------------------ *)
(* The latch's entry is the u-body's exit state at slot u (ulb_post, "an"
   read as "a"), plus the DONE slots 1..u-1 "td" before it and the facts.
   The latch moves u and a1 on, joins slot u onto "td", and either exits
   (u+1 = s9: "tr" is empty, auto-close's count0) or runs the body at u+1
   and calls itself. *)
#[local] Existing Instance asn.sub_assertion.

(* the done slots 1..u-1: from eT, count m*(u-1), up to slot u's start *)
Definition ul_td {Σ} (eT m u : Term Σ ty_xlenbits) : Assertion Σ :=
  asn.exist "vd" (clemv_ty 4)
    (clem_arrv 4 4 "td" (subst eT sub_wk1) (subst (tm m (t_add u (-1))) sub_wk1)
       (subst (ul_P eT m u) sub_wk1) (term_var "vd")).

Definition ulo_pre : Assertion (ulCtx ▻ "a"∷ty_xlenbits) :=
  asn.sep
    (subst ulb_post (sub_snoc (sub_id _) ("an"∷ty_xlenbits) (term_var "a")))
    ( ul_td (term_var "eT") (term_var "m") (term_var "u")
      ∗ ul_facts
      ∗ asn.formula (formula_relop bop.bvult (term_var "u") (term_var "s9")) )%asn.

(* at the exit (u = s9): the whole table "td" (any value) of count cnt,
   "tr" emptied, a0 = s9, a1 = one slot past the table's last + 4.
   Shared with the entry segment (section 4). *)
Definition ul_out {Σ} (eT m s9 bits cnt : Term Σ ty_xlenbits) : Assertion Σ :=
  ( asn.exist "vd" (clemv_ty 4)
      (clem_arrv 4 4 "td" (subst eT sub_wk1) (subst cnt sub_wk1)
         (subst (ul_E eT m s9) sub_wk1) (term_var "vd"))
    ∗ asn.exist "vr" (clemv_ty 4)
      (clem_arrv 4 4 "tr" (subst (ul_E eT m s9) sub_wk1) (tv 0)
         (subst (ul_E eT m s9) sub_wk1) (term_var "vr"))
    ∗ ul_t2 eT m
    ∗ ul_regs eT m s9 bits s9
    ∗ ul_scratch )%asn.

(* `_g`: td's count as a parameter (negative control (c2)) *)
Definition ulo_post_g (cnt : Term ulP ty_xlenbits) : Assertion ulP :=
  ul_out (term_var "eT") (term_var "m") (term_var "s9") (term_var "bits") cnt.
Definition ulo_post : Assertion ulP :=
  ulo_post_g (tm (term_var "m") (t_add (term_var "s9") (-1))).

Definition ulo_instrs : list AST := List.firstn 18 (List.skipn 187 mp_instrs).

Definition uloSpec : SegSpec ulF ulE :=
  MkSegSpec "q" (ExitOff 72) ulo_instrs 20 [] ulo_pre ulo_post.
Definition uloRec : @CFGVerifierContract ulCtx := ss_contract uloSpec.
Definition uloBlk : BlkAnnot := ss_blk uloSpec.

(* 1 (add a1,a1,s11): slot u joined onto "td"; 3 the u-body: a BLOCK.
   `_g`: the merge as a parameter (negative control (c1)) *)
Definition ulo_annot_g (mg : list Annot) : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before := nil
               ; ai_instr := ins
               ; ai_ghost_after := if Nat.eqb i 1 then mg else nil
               ; ai_block := if Nat.eqb i 3 then Some ulbBlk else None |})
    (List.combine (List.seq 0 (length ulo_instrs)) ulo_instrs).
Definition ulo_annot : list AnnotInstr :=
  ulo_annot_g [ cl (clem_arrv_join 4 4 "td" "ts" "td") ].

Example ulo_lint : (unbare_exists ulo_pre, unbare_exists ulo_post) = ([], []) := eq_refl.

Lemma valid_ulo : cfg_vc_loop uloBlk ulo_annot.
Proof. Time solve_lu_vc. Qed.

(* NEGATIVE CONTROLS (each must FAIL) *)
(* (c1) no latch merge: slot u never joins "td", the self-call's "td" is short *)
Goal cfg_vc_loop uloBlk (ulo_annot_g []).
Proof. Time Fail solve [solve_lu_vc]. Abort.
(* (c2) the table claimed one slot longer: count m*s9 *)
Goal cfg_vc_loop (ss_blk (MkSegSpec (F := ulF) (E := ulE) "q" (ExitOff 72) ulo_instrs 20 []
                    ulo_pre (ulo_post_g (tm (term_var "m") (term_var "s9"))))) ulo_annot.
Proof. Time Fail solve [solve_lu_vc]. Abort.

(* ------------------------------------------------------------------------ *)
(* 4. THE LOOKUP: mp indices 181..204, exit 205 (offset 96).                 *)
(*    s9 := max(s9, 2); u := 1; a1 := slot 1's limb 1 (12(sp)); j -> 190:   *)
(*    the u-body (a BLOCK at 9) for u = 1, then the u-loop (a BLOCK at 6).  *)
(* ------------------------------------------------------------------------ *)
(* The table arrives whole as "tr" (slots 1..s9-1 from eT); the done array
   "td" is seeded empty at its start.  2 <= s9 (k >= 1): both clamp paths
   run (s9 = 2 takes `li s9,2`) and leave s9 unchanged. *)
Definition esF : LCtx :=
  ["q"∷ty_xlenbits; "sp"∷ty_xlenbits; "eT"∷ty_xlenbits; "m"∷ty_xlenbits;
   "s9"∷ty_xlenbits; "bits"∷ty_xlenbits].
Definition esCtx : LCtx := esF ▻▻ [ctx].
Definition esP : LCtx := esCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits.

(* `_g`: the s9 lower bound as a parameter (negative control (c2)) *)
Definition es_pre_g (lo : Assertion (esCtx ▻ "a"∷ty_xlenbits))
    : Assertion (esCtx ▻ "a"∷ty_xlenbits) :=
  ( X2 ↦ᵣ term_var "sp" ∗ secLeakvar "sp"
    ∗ t_add (term_var "sp") 12 ↦ₘ t_add (term_var "eT") 4
    ∗ asn_in_range_at (t_add (term_var "sp") 12)
    ∗ asn.exist "vr" (clemv_ty 4)
        (clem_arrv 4 4 "tr" (term_var "eT")
           (tm (term_var "m") (t_add (term_var "s9") (-1)))
           (ul_E (term_var "eT") (term_var "m") (term_var "s9")) (term_var "vr"))
    ∗ ul_t2 (term_var "eT") (term_var "m")
    ∗ S2 ↦ᵣ term_var "eT"
    ∗ A7 ↦ᵣ t_add (t_add4n (term_var "eT") (tm (tv (-1)) (term_var "m"))) 4
    ∗ S8 ↦ᵣ term_var "m" ∗ T0 ↦ᵣ tv 2 ∗ S7 ↦ᵣ term_var "bits"
    ∗ S9 ↦ᵣ term_var "s9" ∗ S11 ↦ᵣ tm (tv 4) (term_var "m")
    ∗ asn.exist "w10" ty_xlenbits (A0 ↦ᵣ term_var "w10")
    ∗ asn.exist "w11" ty_xlenbits (A1 ↦ᵣ term_var "w11")
    ∗ ul_scratch
    ∗ asn.formula (formula_relop bop.bvule (tv 2) (term_var "m"))
    ∗ asn.formula (formula_relop bop.bvult (term_var "m") (tv 4096))
    ∗ lo
    ∗ asn.formula (formula_relop bop.bvule (term_var "s9") (tv 32))
    ∗ secLeakvar "eT" ∗ secLeakvar "m" ∗ secLeakvar "s9" )%asn.
Definition es_pre : Assertion (esCtx ▻ "a"∷ty_xlenbits) :=
  es_pre_g (asn.formula (formula_relop bop.bvule (tv 2) (term_var "s9"))).

Definition es_post : Assertion esP :=
  ( X2 ↦ᵣ term_var "sp"
    ∗ t_add (term_var "sp") 12 ↦ₘ t_add (term_var "eT") 4
    ∗ ul_out (term_var "eT") (term_var "m") (term_var "s9") (term_var "bits")
        (tm (term_var "m") (t_add (term_var "s9") (-1))) )%asn.

Definition es_instrs : list AST := List.firstn 24 (List.skipn 181 mp_instrs).

Definition esSpec : SegSpec esF [ctx] :=
  MkSegSpec "q" (ExitOff 96) es_instrs 12 [] es_pre es_post.
Definition esRec : @CFGVerifierContract esCtx := ss_contract esSpec.
Definition esBlk : BlkAnnot := ss_blk esSpec.

(* 5 (j 190): "td" seeded empty at the table's start; 6 the u-loop and
   9 the u-body: BLOCKS.  `_g`: the seed as a parameter (control (c1)) *)
Definition es_annot_g (sd : list Annot) : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before := nil
               ; ai_instr := ins
               ; ai_ghost_after := if Nat.eqb i 5 then sd else nil
               ; ai_block := if Nat.eqb i 6 then Some uloBlk
                             else if Nat.eqb i 9 then Some ulbBlk else None |})
    (List.combine (List.seq 0 (length es_instrs)) es_instrs).
Definition es_annot : list AnnotInstr :=
  es_annot_g [ cl (clem_arrv_empty_at 4 4 "tr" "td") ].

Example es_lint : (unbare_exists es_pre, unbare_exists es_post) = ([], []) := eq_refl.

Lemma valid_es : cfg_vc_loop esBlk es_annot.
Proof. Time solve_lu_vc. Qed.

(* NEGATIVE CONTROLS (each must FAIL) *)
(* (c1) no seed: the u-loop block finds no "td" *)
Goal cfg_vc_loop esBlk (es_annot_g []).
Proof. Time Fail solve [solve_lu_vc]. Abort.
(* (c2) no `2 <= s9`: for s9 in {0, 1} `li s9,2` changes s9, the table's
   count m*(s9-1) no longer fits the body's *)
Goal cfg_vc_loop (ss_blk (MkSegSpec (F := esF) (E := [ctx]) "q" (ExitOff 96) es_instrs 12 []
                    (es_pre_g ⊤%asn) es_post)) es_annot.
Proof. Time Fail solve [solve_lu_vc]. Abort.
