(* ========================================================================= *)
(* Example/Rsa/RsaPrecomp.v -- PLAN-rsa.md Phase 5e: br_i31_modpow_opt's    *)
(* PRECOMPUTE LOOP (src/int/i31_modpow2.c)                                  *)
(*                                                                           *)
(*     for (u = 2; u < ((unsigned)1 << win_len); u ++) {                    *)
(*       br_i31_montymul(base + mwlen, base, x, m, m0i);                    *)
(*       base += mwlen;                                                     *)
(*     }                                                                     *)
(*                                                                           *)
(* LIGHT, VCs only.  Indices into RsaModpowLink.mp_instrs (modpow at 0):    *)
(*   73..78  .LBB0_8: a0..a4 := s9, s8, s3, s0, s1; jal br_i31_montymul     *)
(*   79..83  a0 := s2 >> s10; s2 += 1; s9 += s11; s8 += s11; beqz a0 -> 73  *)
(*   84      li a0,1 (the exit)                                              *)
(* montymul (the STOCK block, RsaMontymulFn.fnBlk, three distinct operands) *)
(* is a BLOCK at its own first instruction 569; the segment is contiguous,  *)
(* so its code is mp 73..834 (762).                                          *)
(*                                                                           *)
(* s2 = j = u + 1 (the loop runs j = 3 .. N, N = 1 << k, k = win_len = s10);*)
(* slot u sits at eT + W·(u-1), W = s11 = 4·mwlen (5c's layout, in BYTES:   *)
(* D20 -- no register holds a slot size in words).  Per trip d = slot u     *)
(* (s9 = eT + W·(j-2)), x = slot u-1 (s8 = eT + W·(j-3)), y = the program's *)
(* x (s3, "yv", its limbs only).  The table is three BYTE arrays: the done  *)
(* slots 1..u-2 "td", slot u-1 "sx" (the x operand), the rest u..N-1 "tr".  *)
(* Before the call (after index 4) slot u is cut off "tr" at s11, both      *)
(* operand slots at s4 = 4·t_mw h (header+limbs | padding), the operands    *)
(* back to words (of_bytes_any) and their header taken; after it (before 6) *)
(* the reverse: x's slot joins "td", d's slot becomes "sx".  Values are not *)
(* tracked.  The bound N is a FIXED variable with `N = 1 << k` (D21).       *)
(*                                                                           *)
(* SHELVED 2026-11-18, NOT in _CoqProject (PLAN-rsa 5e "SHELVED"):          *)
(* solve_pc_vc succeeds (454 s), but valid_pc's Qed (the kernel re-check)   *)
(* grew past 40 GB in ~930 s and was killed.  Cause not diagnosed.  Do not  *)
(* add this file back to the build before that is fixed.                    *)
(* ========================================================================= *)
From Katamaran Require Import RiscvPmp.CFGVer.Example.Prelude.
From Katamaran Require Import RiscvPmp.CFGVer.GenSegment.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamClose.
From Katamaran Require Import RiscvPmp.CFGVer.Example.InvLint.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaModpowLink.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaMontymulFn.
(* last: its t_end shadows *)
From Katamaran Require Import RiscvPmp.CFGVer.Example.Rsa.RsaSpikeSub.

Definition tv {Σ} (z : Z) : Term Σ ty_xlenbits := term_val ty_xlenbits (bv.of_Z z).
Definition tm {Σ} (a b : Term Σ ty_xlenbits) : Term Σ ty_xlenbits := term_binop bop.bvmul a b.
(* a - b, as peval writes it *)
Definition tsb {Σ} (a b : Term Σ ty_xlenbits) : Term Σ ty_xlenbits :=
  term_binop bop.bvadd a (tm (tv (-1)) b).
(* eT + W·(j + c): slot j + c + 1's start *)
Definition pc_at {Σ} (eT W j : Term Σ ty_xlenbits) (c : Z) : Term Σ ty_xlenbits :=
  term_binop bop.bvadd eT (tm W (t_add j c)).
(* 1 << k[4:0], the program's sll *)
Definition pc_pow {Σ} (k : Term Σ ty_xlenbits) : Term Σ ty_xlenbits :=
  term_binop bop.shiftl (tv 1) (term_unop (uop.vector_subrange 0 5) k).

(* ------------------------------------------------------------------------ *)
(* THE LOOP: mp indices 73..83, exit 84 (offset 44)                         *)
(* ------------------------------------------------------------------------ *)
(* FIXED: q the code base; sp; m, m0i, x (s0, s1, s3); h m's header; eT the *)
(* table's start (slot 1); W the slot size in bytes (s11); N the slot bound *)
(* (1 << k); k the window (s10); v5..v7 the s-registers the loop only       *)
(* carries; VM m's limbs, VY x's.  ENTRY: j (s2).                           *)
Definition pcF : LCtx :=
  ["q"∷ty_xlenbits; "sp"∷ty_xlenbits; "m"∷ty_xlenbits; "m0i"∷ty_xlenbits;
   "x"∷ty_xlenbits; "h"∷ty_xlenbits; "eT"∷ty_xlenbits; "W"∷ty_xlenbits;
   "N"∷ty_xlenbits; "k"∷ty_xlenbits;
   "v5"∷ty_xlenbits; "v6"∷ty_xlenbits; "v7"∷ty_xlenbits;
   "VM"∷clemv_ty 4; "VY"∷clemv_ty 4].
Definition pcE : LCtx := ["j"∷ty_xlenbits].
Definition pcCtx : LCtx := pcF ▻▻ pcE.
Definition pcP : LCtx := pcCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits.

(* the s-registers bar s2, s8, s9, pinned (a notation: pre and post) *)
Local Notation pc_saved :=
  ( X2 ↦ᵣ term_var "sp"
    ∗ S0 ↦ᵣ term_var "m" ∗ S1 ↦ᵣ term_var "m0i"
    ∗ S3 ↦ᵣ term_var "x" ∗ S4 ↦ᵣ clem_x4 (t_mw (term_var "h"))
    ∗ S5 ↦ᵣ term_var "v5" ∗ S6 ↦ᵣ term_var "v6" ∗ S7 ↦ᵣ term_var "v7"
    ∗ S10 ↦ᵣ term_var "k" ∗ S11 ↦ᵣ term_var "W" )%asn.

(* ra, the a- and t-registers: any value *)
Local Notation pc_scratch :=
  ( asn.exist "w1" ty_xlenbits (X1 ↦ᵣ term_var "w1")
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

(* `_g`: the facts `j <=u N` (jn) and `4·t_mw h <=u W` (sw) as parameters
   (negative controls (c2), (c3)).  S2 first: at the self-call it binds j. *)
Definition pc_pre_g (jn sw : Assertion (pcCtx ▻ "a"∷ty_xlenbits))
    : Assertion (pcCtx ▻ "a"∷ty_xlenbits) :=
  ( S2 ↦ᵣ term_var "j" ∗ pc_saved
    ∗ S8 ↦ᵣ pc_at (term_var "eT") (term_var "W") (term_var "j") (-3)
    ∗ S9 ↦ᵣ pc_at (term_var "eT") (term_var "W") (term_var "j") (-2)
    ∗ secLeakvar "sp" ∗ fn_frame (term_var "sp")
    ∗ term_var "m" ↦ₘ term_var "h" ∗ asn_in_range_at (term_var "m")
    ∗ fn_limbs "mv" (term_var "m") (term_var "h") (term_var "VM")
    ∗ fn_limbs "yv" (term_var "x") (term_var "h") (term_var "VY")
    ∗ asn.exist "vd" (clemv_ty 1)
        (clem_arrv 1 1 "td" (term_var "eT") (tm (term_var "W") (t_add (term_var "j") (-3)))
           (pc_at (term_var "eT") (term_var "W") (term_var "j") (-3)) (term_var "vd"))
    ∗ asn.exist "vx" (clemv_ty 1)
        (clem_arrv 1 1 "sx" (pc_at (term_var "eT") (term_var "W") (term_var "j") (-3))
           (term_var "W") (pc_at (term_var "eT") (term_var "W") (term_var "j") (-2)) (term_var "vx"))
    ∗ asn.exist "vr" (clemv_ty 1)
        (clem_arrv 1 1 "tr" (pc_at (term_var "eT") (term_var "W") (term_var "j") (-2))
           (tm (term_var "W") (tsb (term_var "N") (t_add (term_var "j") (-1))))
           (pc_at (term_var "eT") (term_var "W") (term_var "N") (-1)) (term_var "vr"))
    ∗ secLeakvar "x" ∗ secLeakvar "m" ∗ secLeakvar "h" ∗ secLeakvar "eT"
    ∗ secLeakvar "W" ∗ secLeakvar "N" ∗ secLeakvar "k" ∗ secLeakvar "j"
    ∗ asn.formula (formula_relop bop.bvult (term_val ty_xlenbits bv.zero) (term_var "h"))
    ∗ asn.formula (formula_relop bop.bvult (term_var "h") (term_val ty_xlenbits (bv.of_N 65536)))
    ∗ sw
    ∗ asn.formula (formula_relop bop.bvult (term_var "W") (tv 16384))
    ∗ jn
    ∗ asn.formula (formula_relop bop.eq (term_var "N") (pc_pow (term_var "k")))
    ∗ asn.formula (formula_relop bop.bvule (term_var "N") (tv 32))
    ∗ pc_scratch )%asn.
Definition pc_jn : Assertion (pcCtx ▻ "a"∷ty_xlenbits) :=
  asn.formula (formula_relop bop.bvule (term_var "j") (term_var "N")).
Definition pc_sw : Assertion (pcCtx ▻ "a"∷ty_xlenbits) :=
  asn.formula (formula_relop bop.bvule (clem_x4 (t_mw (term_var "h"))) (term_var "W")).
Definition pc_pre : Assertion (pcCtx ▻ "a"∷ty_xlenbits) := pc_pre_g pc_jn pc_sw.

(* at the exit (j = N): slots 1..N-2 "td", slot N-1 "sx", "tr" empty, all
   any value; s2, s8, s9 any value.  `_g`: td's count as a parameter
   (negative control (c4)) *)
Definition pc_post_g (cnt : Term pcP ty_xlenbits) : Assertion pcP :=
  ( asn.exist "w18" ty_xlenbits (S2 ↦ᵣ term_var "w18") ∗ pc_saved
    ∗ asn.exist "w24" ty_xlenbits (S8 ↦ᵣ term_var "w24")
    ∗ asn.exist "w25" ty_xlenbits (S9 ↦ᵣ term_var "w25")
    ∗ fn_frame (term_var "sp")
    ∗ term_var "m" ↦ₘ term_var "h"
    ∗ fn_limbs "mv" (term_var "m") (term_var "h") (term_var "VM")
    ∗ fn_limbs "yv" (term_var "x") (term_var "h") (term_var "VY")
    ∗ asn.exist "vd" (clemv_ty 1)
        (clem_arrv 1 1 "td" (term_var "eT") (subst cnt sub_wk1)
           (pc_at (term_var "eT") (term_var "W") (term_var "N") (-2)) (term_var "vd"))
    ∗ asn.exist "vx" (clemv_ty 1)
        (clem_arrv 1 1 "sx" (pc_at (term_var "eT") (term_var "W") (term_var "N") (-2))
           (term_var "W") (pc_at (term_var "eT") (term_var "W") (term_var "N") (-1)) (term_var "vx"))
    ∗ asn.exist "vr" (clemv_ty 1)
        (clem_arrv 1 1 "tr" (pc_at (term_var "eT") (term_var "W") (term_var "N") (-1)) (tv 0)
           (pc_at (term_var "eT") (term_var "W") (term_var "N") (-1)) (term_var "vr"))
    ∗ pc_scratch )%asn.
Definition pc_post : Assertion pcP :=
  pc_post_g (tm (term_var "W") (t_add (term_var "N") (-2))).

Definition pc_instrs : list AST := List.firstn 762 (List.skipn 73 mp_instrs).

Definition pcSpec : SegSpec pcF pcE :=
  MkSegSpec "q" (ExitOff 44) pc_instrs 30 [] pc_pre pc_post.
Definition pcRec : @CFGVerifierContract pcCtx := ss_contract pcSpec.
Definition pcBlk : BlkAnnot := ss_blk pcSpec.

(* 4 (mv a4,s1), before the call: the cuts; 6 (srl a0,s2,s10, montymul's
   return): the joins; 496 montymul (d = slot u "dd", x = slot u-1 "xv",
   y = "yv"): a BLOCK.  `_g`: the two ghost lists as parameters (negative
   control (c1)) *)
Definition pc_annot_g (cut back : list Annot) : list AnnotInstr :=
  List.map (fun '(i, ins) =>
              {| ai_ghost_before := if Nat.eqb i 6 then back else nil
               ; ai_instr := ins
               ; ai_ghost_after := if Nat.eqb i 4 then cut else nil
               ; ai_block := if Nat.eqb i 496 then Some fnBlk else None |})
    (List.combine (List.seq 0 (length pc_instrs)) pc_instrs).
(* slot u "sd" off the rest (at s11 = W); each operand slot cut at
   s4 = 4·t_mw h into header+limbs and padding, to words, header off *)
Definition pc_cut : list Annot :=
  [ cl (clem_arrv_split 1 1 "tr" "sd" "tr" S11)
  ; cl (clem_arrv_split 1 1 "sx" "xv" "xp" S4); cl (clem_arrv_of_bytes_any "xv")
  ; cl (clem_arrv_take_first 4 4 "xv")
  ; cl (clem_arrv_split 1 1 "sd" "dd" "dp" S4); cl (clem_arrv_of_bytes_any "dd")
  ; cl (clem_arrv_take_first 4 4 "dd") ].
(* the reverse: x's slot joins "td", d's slot becomes "sx" *)
Definition pc_back : list Annot :=
  [ cl (clem_arrv_add_first 4 4 "xv"); cl (clem_arrv_to_bytes "xv")
  ; cl (clem_arrv_join 1 1 "xv" "xp" "xv"); cl (clem_arrv_join 1 1 "td" "xv" "td")
  ; cl (clem_arrv_add_first 4 4 "dd"); cl (clem_arrv_to_bytes "dd")
  ; cl (clem_arrv_join 1 1 "dd" "dp" "sx") ].
Definition pc_annot : list AnnotInstr := pc_annot_g pc_cut pc_back.

Example pc_lint : (unbare_exists pc_pre, unbare_exists pc_post) = ([], []) := eq_refl.

(* THE LOCAL CLOSER ARMS.  The chain leaves ONE goal whose search hits 13
   leaves (2026-11-18 probe), in three groups:
   - 1 leaf: the split premise of `split "tr" … S11` (slot u off the rest),
     `W <=u W·(N-(j-1))`, which peval hands over as
     `W <=u -1·j·W + W·N + W` with N = 1 << k[4:0].  It holds in Z:
     (N-j+1)·W <= 33·16383 does not wrap, and N - j + 1 >= 1 (pc_split).
   - 8 leaves: of_bytes' `t_mw h <u 2^30` and take_first's `t_mw h ≠ 0`,
     left and right, for both montymul operands (pc_mw).
   - 4 leaves mention N: the latch's next-trip `1 + j <=u N` (left/right),
     from the branch fact `0 = j >> k[4:0]`, and the exit's two counts (td
     `W·(N-2)`, tr 0), from `j >> k[4:0] ≠ 0` and `j <=u N`, i.e. j = N
     (pc_shift, via pc_latch_core / pc_exit_core).
   rv_leaf must NOT meet bv.shiftl on the symbolic k: its blanket
   `cbn in *` unfolds bv.shiftl / bv.vector_subrange there (> 490 s on one
   leaf, 2026-11-18).  pc_mw clears such facts first (its leaves never need
   them); pc_shift turns them into a fact about an opaque N first. *)
Lemma pc_split_le (W j N : bv 32) :
  bv.ule j N -> bv.ule N (bv.of_N 32) -> bv.ult W (bv.of_N 16384) ->
  bv.ule W (bv.add (bv.add (bv.mul (bv.mul (bv.of_N 0xffffffff) j) W) (bv.mul W N)) W).
Proof.
  intros. bv_rel_to_Z.
  rewrite !bv.unsigned_add. rewrite (bv.unsigned_mul (bv.mul _ j) W).
  rewrite (bv.unsigned_mul _ j). rewrite (bv.unsigned_mul W N).
  pose proof (bv.unsigned_bounds W). pose proof (bv.unsigned_bounds j).
  pose proof (bv.unsigned_bounds N).
  change (bv.unsigned (bv.of_N (n:=32) 16384)) with 16384%Z in *.
  change (bv.unsigned (bv.of_N (n:=32) 32)) with 32%Z in *.
  change (bv.unsigned (bv.of_N (n:=32) 4294967295)) with (2^32 - 1)%Z in *.
  unfold bv.truncz. change (bv.exp2 32) with (2^32)%Z in *.
  revert H H0 H1 H2 H3 H4.
  generalize (bv.unsigned W) (bv.unsigned j) (bv.unsigned N).
  intros w J n HW HJ HN HJN Hn32 Hw.
  change (2 ^ Z.of_nat 32)%Z with 4294967296%Z in *.
  change (2 ^ 32 - 1)%Z with 4294967295%Z in *.
  rewrite Zmult_mod_idemp_l. rewrite !Zplus_mod_idemp_l.
  rewrite <- (Zplus_mod_idemp_l (_ mod 4294967296 + _ mod 4294967296)%Z).
  rewrite <- Zplus_mod. rewrite Zplus_mod_idemp_l.
  replace (4294967295 * J * w + w * n + w)%Z
    with ((n - J + 1) * w + (J * w) * 4294967296)%Z by ring.
  rewrite Z.mod_add; [|lia]. rewrite Z.mod_small; [nia|nia].
Qed.

(* the leaf's facts are pointwise pairs (public values); their halves need
   not be syntactically equal (a `?A /\ ?A` pattern + `assumption` missed
   the real leaf, 2026-11-18), so keep any conjunction's left half *)
Ltac pc_split :=
  repeat match goal with H : _ /\ _ |- _ => destruct H as [H _] end;
  eapply pc_split_le; eassumption.

(* the operand-size leaves: rv_leaf, once the facts about N are gone *)
Ltac pc_mw :=
  lazymatch goal with
  | |- context [bv.shiftl] => fail "pc_mw: shiftl in the goal"
  | |- context [bop.shiftl] => fail "pc_mw: shiftl in the goal"
  | |- _ => repeat match goal with H : context [bv.shiftl] |- _ => clear H end;
           rv_leaf
  end.

(* the loop test `j >> k[4:0]` against N = 1 << k[4:0]: the latch gets
   j <u N, the exit (with the invariant's j <=u N) j = N *)
Lemma pc_latch_core (x : bv 32) (s : bv 5) :
  bv.shiftr x s = bv.zero -> bv.ult x (bv.shiftl (bv.of_N 1) s).
Proof.
  intros He.
  pose proof (bv.unsigned_bounds s) as Bs. pose proof (bv.unsigned_bounds x) as Bj.
  cbn [bv.exp2] in *.
  assert (U1 : bv.unsigned (bv.of_N (n:=32) 1) = 1%Z) by reflexivity.
  assert (EN : @eq Z (bv.unsigned (bv.shiftl (bv.of_N (n:=32) 1) s)) (2 ^ bv.unsigned s)%Z).
  { unfold bv.shiftl. rewrite U1. rewrite Z.shiftl_1_l. rewrite bv.unsigned_of_Z. cbn [bv.exp2].
    apply Z.mod_small. split; [lia|]. apply Z.pow_lt_mono_r; lia. }
  assert (ED : @eq Z (bv.unsigned (bv.shiftr x s)) (bv.unsigned x / 2 ^ bv.unsigned s)%Z).
  { unfold bv.shiftr. rewrite Z.shiftr_div_pow2; [|lia]. rewrite bv.unsigned_of_Z.
    apply Z.mod_small. split; [apply Z.div_pos; lia|].
    apply (Z.le_lt_trans _ (bv.unsigned x)); [apply Z.div_le_upper_bound; nia|lia]. }
  assert (@eq Z (bv.unsigned (bv.shiftr x s)) 0%Z) by (rewrite He; reflexivity).
  rewrite ED in H.
  assert (bv.unsigned x < 2 ^ bv.unsigned s)%Z.
  { destruct (Z.lt_ge_cases (bv.unsigned x) (2 ^ bv.unsigned s)); [assumption|].
    exfalso. assert (1 <= bv.unsigned x / 2 ^ bv.unsigned s)%Z; [|lia].
    apply Z.div_le_lower_bound; lia. }
  unfold bv.ult. rewrite <- EN in H0. unfold bv.unsigned in H0. lia.
Qed.

Lemma pc_exit_core (j : bv 32) (s : bv 5) :
  bv.ule j (bv.shiftl (bv.of_N 1) s) -> bv.shiftr j s <> bv.zero ->
  j = bv.shiftl (bv.of_N 1) s.
Proof.
  intros Hle Hne.
  pose proof (bv.unsigned_bounds s) as Bs. pose proof (bv.unsigned_bounds j) as Bj.
  cbn [bv.exp2] in *.
  assert (U1 : bv.unsigned (bv.of_N (n:=32) 1) = 1%Z) by reflexivity.
  assert (EN : @eq Z (bv.unsigned (bv.shiftl (bv.of_N (n:=32) 1) s)) (2 ^ bv.unsigned s)%Z).
  { unfold bv.shiftl. rewrite U1. rewrite Z.shiftl_1_l. rewrite bv.unsigned_of_Z. cbn [bv.exp2].
    apply Z.mod_small. split; [lia|]. apply Z.pow_lt_mono_r; lia. }
  assert (ED : @eq Z (bv.unsigned (bv.shiftr j s)) (bv.unsigned j / 2 ^ bv.unsigned s)%Z).
  { unfold bv.shiftr. rewrite Z.shiftr_div_pow2; [|lia]. rewrite bv.unsigned_of_Z.
    apply Z.mod_small. split; [apply Z.div_pos; lia|].
    apply (Z.le_lt_trans _ (bv.unsigned j)); [apply Z.div_le_upper_bound; nia|lia]. }
  apply bv.unsigned_inj. rewrite EN.
  unfold bv.ule in Hle.
  assert (Hle' : (bv.unsigned j <= bv.unsigned (bv.shiftl (bv.of_N (n:=32) 1) s))%Z)
    by (unfold bv.unsigned; lia).
  rewrite EN in Hle'. clear Hle.
  assert (~ @eq Z (bv.unsigned (bv.shiftr j s)) 0%Z)
    by (intro H0; apply Hne; apply bv.unsigned_inj; rewrite H0; reflexivity).
  rewrite ED in H.
  assert (2 ^ bv.unsigned s <= bv.unsigned j)%Z.
  { destruct (Z.lt_ge_cases (bv.unsigned j) (2 ^ bv.unsigned s)); [|lia].
    exfalso. apply H. apply Z.div_small. lia. }
  lia.
Qed.

(* the leaves that mention N: a restricted cbn keeps the shifts folded,
   the branch fact becomes j <u N (latch) or j = N (exit), N becomes an
   opaque variable, and rv_leaf finishes linearly.  The branch spells the
   amount `bvdrop 0 5 (bvtake 5 27 k)`, N `vector_subrange 0 5 k`: the two
   are convertible, hence the `change`.  pc_latch_core / pc_exit_core take
   x, s implicitly (Set Implicit Arguments). *)
Ltac pc_shift :=
  lazymatch goal with |- context [bop.shiftl] => idtac | |- context [bv.shiftl] => idtac end;
  repeat match goal with H : _ /\ _ |- _ => destruct H as [H _] end;
  cbn -[Erasure.inst_symprop bv.add bv.mul bv.shiftl bv.shiftr bv.land bv.sext bv.unsigned
        bv.of_N bv.ult bv.ule bv.vector_subrange bv.drop bv.take] in *;
  repeat match goal with H : @eq (RelVal _) _ _ |- _ =>
    pose proof (f_equal ty.projLeftRV H); clear H end;
  cbn [ty.projLeftRV ty.valToRelVal] in *;
  change (bv.drop 0 (bv.take 5 ?k)) with (bv.vector_subrange 0 5 k) in *;
  first [ match goal with H : @eq _ _ (bv.shiftr _ _) |- _ =>
            pose proof (pc_latch_core (eq_sym H)); clear H end
        | match goal with H : ~ @eq _ (bv.shiftr _ _) _ |- _ =>
            match goal with Hl : bv.ule _ (bv.shiftl _ _) |- _ =>
              pose proof (pc_exit_core Hl H); clear H end end ];
  set (N := bv.shiftl _ (bv.vector_subrange 0 5 _)) in *; clearbody N;
  rv_leaf.

Ltac mb_search_pc :=
  lazymatch goal with
  | |- exists _, _ =>
      (repeat eexists; repeat split;
       try (lazymatch goal with
            | |- Erasure.inst_eformula' _ _ => cbn -[Erasure.inst_symprop ty.SyncVal]
            | |- Erasure.inst_eq _ _ => cbn -[Erasure.inst_symprop ty.SyncVal] end);
       try mb_eq_evar); mb_search_pc
  | |- _ /\ _ => split; mb_search_pc
  | |- True => exact I
  | |- forall _, _ => intro; mb_search_pc
  | |- _ \/ _ => first [ left; mb_search_pc | right; mb_search_pc ]
  | |- _ => first [ solve [ pc_split ] | solve [ pc_mw ] | solve [ pc_shift ] ]
  end.
Ltac solve_pc_vc :=
  intros; vm_compute; solve_vc;
  try solve_symbase_fetch;
  cbn [Erasure.inst_symprop];
  cbn -[Erasure.inst_symprop] in * |- ;
  erasure_norm; cbn -[Erasure.inst_symprop ty.SyncVal];
  mb_search_pc.

Lemma valid_pc : cfg_vc_loop pcBlk pc_annot.
Proof. Time solve_pc_vc. Qed.

(* NEGATIVE CONTROLS (each must FAIL) *)
(* (c1) no cuts before montymul: its block finds no "dd"/"xv" word arrays *)
Goal cfg_vc_loop pcBlk (pc_annot_g [] pc_back).
Proof. Time Fail solve [solve_pc_vc]. Abort.
(* (c2) no `j <=u N`: the split premise (and the exit's j = N) fail *)
Goal cfg_vc_loop (ss_blk (MkSegSpec (F := pcF) (E := pcE) "q" (ExitOff 44) pc_instrs 30 []
                    (pc_pre_g ⊤%asn pc_sw) pc_post)) pc_annot.
Proof. Time Fail solve [solve_pc_vc]. Abort.
(* (c3) no `4·t_mw h <=u W`: the operand cut at s4 has no `k <=u n` *)
Goal cfg_vc_loop (ss_blk (MkSegSpec (F := pcF) (E := pcE) "q" (ExitOff 44) pc_instrs 30 []
                    (pc_pre_g pc_jn ⊤%asn) pc_post)) pc_annot.
Proof. Time Fail solve [solve_pc_vc]. Abort.
(* (c4) one slot too many claimed done at the exit *)
Goal cfg_vc_loop (ss_blk (MkSegSpec (F := pcF) (E := pcE) "q" (ExitOff 44) pc_instrs 30 []
                    pc_pre (pc_post_g (tm (term_var "W") (t_add (term_var "N") (-1)))))) pc_annot.
Proof. Time Fail solve [solve_pc_vc]. Abort.
