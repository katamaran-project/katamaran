(* ========================================================================= *)
(* Example/Muladd/MuladdParamLoopN.v -- the muladd tail's "two arrays in     *)
(* lockstep" loop (I, K, M; also RsaSpikeSub's word loop) as ONE template.   *)
(*                                                                           *)
(* SUFFIX form (PLAN-arrv-auto P3, 2026-11-12): the loop is a non-tail       *)
(* self-call, so its contract states only the UNPROCESSED suffix of each     *)
(* array.  FIXED: the code base q and the two arrays' ends eM, eX.  ENTRY:   *)
(* the remaining count n and the two suffix values rM, rX.  Every address    *)
(* is END - 4n (ln_back): no cursor variable.  No ghosts: auto-open takes    *)
(* the cell at each cursor, the back edge calls the loop on the rest, and    *)
(* auto-close folds the two cells onto the arrays the call returned.  m is   *)
(* READ-ONLY, so its suffix comes back with its own value rM; x is           *)
(* overwritten, its values fresh.  An array keeps its tag through the loop,  *)
(* so the next loop reads it under the same tag.  No secLeak on either       *)
(* array -- the loop does not branch on them; a caller keeps m's publicness  *)
(* by framing.  The latch compares one of the two pointers against its       *)
(* array's end.  Do-while shape: n <> 0 is in the precondition.              *)
(*                                                                           *)
(* Was (2026-10-02 .. 2026-11-12): a done-array invariant (two stride -4     *)
(* done arrays, the ghost VM = rev dM ++ rM, a total T = k + n), with seeds  *)
(* and hand-backs in every caller.                                           *)
(* ========================================================================= *)
From Katamaran Require Import RiscvPmp.CFGVer.Example.Prelude.
From Katamaran Require Import RiscvPmp.CFGVer.GenSegment.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamClose.

(* The FIXED parameters: the code base and the two arrays' ends.  The ENTRY
   ones: the count still to go and the two suffixes' values. *)
Definition lnF : LCtx := ["q"∷ty_xlenbits; "eM"∷ty_xlenbits; "eX"∷ty_xlenbits].
Definition lnE : LCtx := ["n"∷ty_xlenbits; "rM"∷clemv_ty 4; "rX"∷clemv_ty 4].
Definition lnCtx : LCtx := lnF ▻▻ lnE.

(* end - 4 * cnt + off *)
Definition ln_back {Σ} (end_ cnt : Term Σ ty_xlenbits) (off : Z) : Term Σ ty_xlenbits :=
  term_binop bop.bvadd end_
    (term_binop bop.bvadd
       (term_binop bop.bvmul (term_val ty_xlenbits (bv.of_Z (-4))) cnt)
       (term_val ty_xlenbits (bv.of_Z off))).

(* An UNROLLED loop (k = 2^m copies of the body per trip, the remainder R
   left to a tail loop) is safe only because the count still to go stays
   R plus a multiple of k: the latch tests once per trip, against a bound
   rounded down to a multiple of k, and the k reads of a trip rely on
   "more than R left" meaning "at least R + k left".  State that fact with
   THIS fragment, over a count `c` that is BARE elsewhere in the invariant
   (an arrv count): the back edge's array match then solves c' = c - k.
   Do NOT parametrise by the trip count j with c = k*j + R: j then occurs
   only under *k, nothing instantiates the next trip's j, and every leaf
   that mentions it fails, slowly (2026-11-05, montymul's 4-unrolled loop:
   killed at 11 GB).  bv_lin reads the mask via MuladdParamClose.
   rw_land_ones. *)
Definition unroll_cong {Σ} (k : N) (c R : Term Σ ty_xlenbits) : Assertion Σ :=
  asn.formula (formula_propeq
    (term_binop bop.bvand
       (term_binop bop.bvadd c
          (term_binop bop.bvmul (term_val ty_xlenbits (bv.of_Z (-1))) R))
       (term_val ty_xlenbits (bv.of_N (k - 1))))
    (term_val ty_xlenbits bv.zero)).

Record LoopN := MkLoopN
  { ln_rx      : RegIdx          (* x pointer register *)
  ; ln_rm      : RegIdx          (* m pointer register *)
  ; ln_rlatch  : RegIdx          (* holds the latch array's end *)
  ; ln_latch_x : bool            (* the latch array is x (else m) *)
  ; ln_instrs  : list AST
  ; ln_exit    : N               (* exit offset *)
  ; ln_fuel    : nat
  (* the two arrays' TAGS (PLAN-arrv D14/D16); a caller's array keeps its
     tag through the loop *)
  ; ln_tm      : string
  ; ln_tx      : string
  }.

Section Template.
  Context (L : LoopN) (scratch : forall {Σ}, Assertion Σ).

  Definition ln_latch_end {Σ} (eM eX : Term Σ ty_xlenbits) : Term Σ ty_xlenbits :=
    if ln_latch_x L then eX else eM.

  Definition ln_pre : Assertion (lnCtx ▻ "a"∷ty_xlenbits) :=
    ( clem_arrv_angelic 4 4 (ln_tm L) (ln_back (term_var "eM") (term_var "n") 0)
        (term_var "n") (term_var "eM") (term_var "rM")
      ∗ clem_arrv_angelic 4 4 (ln_tx L) (ln_back (term_var "eX") (term_var "n") 0)
          (term_var "n") (term_var "eX") (term_var "rX")
      ∗ ln_rx L ↦ᵣ ln_back (term_var "eX") (term_var "n") 0
      ∗ ln_rm L ↦ᵣ ln_back (term_var "eM") (term_var "n") 0
      ∗ ln_rlatch L ↦ᵣ ln_latch_end (term_var "eM") (term_var "eX")
      ∗ secLeakvar "eM" ∗ secLeakvar "eX" ∗ secLeakvar "n"
      ∗ asn.formula (formula_relop bop.neq (term_var "n") (term_val ty_xlenbits bv.zero))
      ∗ asn.formula (formula_relop bop.bvult (term_var "n")
          (term_val ty_xlenbits (bv.of_N 0x40000000)))
      ∗ scratch _ )%asn.

  (* m's suffix unchanged, x's suffix with new values, both pointers at
     their ends *)
  Definition ln_post : Assertion (lnCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
    ( clem_arrv_angelic 4 4 (ln_tm L) (ln_back (term_var "eM") (term_var "n") 0)
        (term_var "n") (term_var "eM") (term_var "rM")
      ∗ asn.exist "xs" (clemv_ty 4)
          (clem_arrv_angelic 4 4 (ln_tx L) (ln_back (term_var "eX") (term_var "n") 0)
             (term_var "n") (term_var "eX") (term_var "xs"))
      ∗ ln_rx L ↦ᵣ term_var "eX"
      ∗ ln_rm L ↦ᵣ term_var "eM"
      ∗ ln_rlatch L ↦ᵣ ln_latch_end (term_var "eM") (term_var "eX")
      ∗ scratch _ )%asn.

  Definition lnRec : @CFGVerifierContract lnCtx :=
    gen_seg_contract (term_var "q") (term_var "q") (ln_instrs L) (ln_exit L) (ln_fuel L) []
      ln_pre ln_post.
  Definition lnBlk : BlkAnnot :=
    {| blk_fixed := lnF; blk_entry := lnE; blk_contract := lnRec |}.

  Definition ln_annot : list AnnotInstr := List.map AST_AnnotInstr (ln_instrs L).

  (* for negative controls: the same block over another pre/post *)
  Definition ln_blk_with (pre : Assertion (lnCtx ▻ "a"∷ty_xlenbits))
      (post : Assertion (lnCtx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits)) : BlkAnnot :=
    {| blk_fixed := lnF; blk_entry := lnE;
       blk_contract := gen_seg_contract (term_var "q") (term_var "q") (ln_instrs L)
                         (ln_exit L) (ln_fuel L) [] pre post |}.
End Template.
