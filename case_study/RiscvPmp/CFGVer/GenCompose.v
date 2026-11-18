(******************************************************************************)
(*  GenCompose.v -- the COMPOSITION combinators for segment contracts.        *)
(*                                                                            *)
(*  GenSegment.v generates a mid-program segment's contract; this file is what *)
(*  turns a bag of such contracts into a proof.  It exists because the two     *)
(*  hand-written compositional proofs in this project (muladd's tail, and its  *)
(*  br_divrem loop) turned out to share an IDENTICAL skeleton, of which only   *)
(*  three things ever varied: the invariant's index arithmetic, the branch     *)
(*  guard, and the resource shift.  Everything else -- 20 itable_faith call    *)
(*  sites, 10 etable_faith call sites, 3 copies of an `exit_hit` tactic, and   *)
(*  the whole `iApply sound_scfg_verification_condition_myWP2 ... $! ...       *)
(*  with "[...]"` ritual -- was copied.                                       *)
(*                                                                            *)
(*  WHAT IS AND IS NOT AUTOMATED HERE.  The combinators reduce one loop trip   *)
(*  to two ordinary iProp implications (HPre / HPost).  They do NOT generate   *)
(*  those: the invariant's shape is genuinely program-specific (a fixed        *)
(*  register footprint wants an opaque frame; a sliding memory window wants a  *)
(*  cell-range fixpoint), and pretending otherwise would force both into one   *)
(*  mould.  That split -- mechanical plumbing here, invariant logic at the     *)
(*  call site -- is the intended division of labour.                           *)
(******************************************************************************)
From Coq Require Import
     ZArith.ZArith
     Lists.List
     micromega.Lia
     Strings.String.
From Katamaran Require Import
     Notations
     Bitvector
     Semantics
     RiscvPmp.CFGVer.Spec
     RiscvPmp.Machine
     RiscvPmp.Sig.
From stdpp Require Import gmap.
From Katamaran Require Import
     RiscvPmp.CFGVer.Verifier
     RiscvPmp.CFGVer.VerifierRel
     RiscvPmp.CFGVer.SpecIris
     RiscvPmp.CFGVer.TablesRel
     RiscvPmp.CFGVer.Noninterference
     RiscvPmp.CFGVer.SpecLists
     RiscvPmp.CFGVer.Tables
     RiscvPmp.CFGVer.Contracts
     RiscvPmp.CFGVer.GenContract
     RiscvPmp.CFGVer.GenSegment
     RiscvPmp.CFGVer.Adequacy
     RiscvPmp.CFGVer.Validity.
From iris.base_logic Require Import lib.gen_heap lib.iprop invariants.
From iris.bi Require interface big_op.
From iris.algebra Require dfrac big_op.
From iris.program_logic Require weakestpre adequacy.
From iris.proofmode Require string_ident tactics.
From stdpp Require namespaces.
From Equations Require Import Equations.

Import RiscvPmpProgram.

(* See GenSegment.v's note: GenContract.v's non-Local `Set Implicit Arguments`
   persists into every consumer.  Off here, Local so it does not leak. *)
Local Unset Implicit Arguments.

Import ctx.resolution.
Import ctx.notations.
Import bv.notations.
Import env.notations.
Import ListNotations.

Import RiscvPmpCFGVerifExecutor.
Import Assembly.
Import RiscvPmp.Sig.
Import iris.proofmode.tactics.
Import IrisInstanceBinary.
Import RiscvPmpIrisInstance2.
Import RiscvPmpSemantics.
Import RiscvPmpIrisAdeqParams2.
Import SmallStepNotations.
Import IrisModelBinary.RiscvPmpIrisBase2.
Import iris.algebra.excl.
Import iris.algebra.gmap.
Import IrisModel.RiscvPmpIrisBase.

Section SegCompose.
  Context {Σ} {GS : sailGS2 Σ}.

  (* ======================================================================== *)
  (* 1. EXIT-TABLE FAITHFULNESS                                               *)
  (* ======================================================================== *)

  (* THE EXIT's faithfulness for a SELF-CONTAINED segment: the contract is
     stated at its own load address `ia` with its one target relative to
     itself, so at any valuation placing the code at `ia` the exit term IS the
     concrete address `seg_addr ia target`.  Since PLAN-exit-targets.md there
     is no exit CONDITION to agree with, so this is etable_faith_exit_of_off
     plus the one seg_addr conversion. *)
  Lemma seg_exit_table_ok {R : LCtx} (place : Term R ty_xlenbits)
      (iota : Valuation R) (ia : N) (target : N)
      (* widths ANNOTATED: `bv.of_N ia` alone leaves `bv ?n` and the Inst
         instance cannot be resolved ("Could not find an instance for
         Inst (STerm ty_xlenbits) (RV (bv ?n))"). *)
      (Hp : inst (T := fun Σ => Term Σ ty_xlenbits) place iota
            = ty.SyncVal (@bv.of_N xlenbits ia)) :
    etable_rel (w := wlctx R)
      (ty.SyncVal (seg_addr ia target)) (exit_of_off place target) iota.
  Proof. rewrite seg_addr_add. now apply etable_faith_exit_of_off. Qed.

  (* ======================================================================== *)
  (* 2. THE STEP COMBINATOR                                                   *)
  (* ======================================================================== *)

  (* `cfg_map` is STUCK on an abstract record, so a combinator cannot consume
     cfg_vc_loop directly -- it has to be handed the projected form.
     `destruct c` unblocks the projections and both sides become identical.
     Every block is verified by its LOOP VC (PLAN-loop-rule.md, TODO I7): a
     block whose run never comes back to its head simply never calls
     itself (PLAN-arrv-auto). *)
  Lemma seg_vc_loop (b : BlkAnnot) (annot : list AnnotInstr) :
    cfg_vc_loop b annot ->
    safeE (cfg_postprocess (scfg_loop_verification_condition b
      (extend_to_minimal_pre (cfg_precondition (blk_contract b)))
      (table_of_list (cfg_placement (blk_contract b)) 0 annot)
      (cfg_exit (blk_contract b)) (cfg_fuel (blk_contract b))
      (loop_post (cfg_exit (blk_contract b)) (cfg_postcondition (blk_contract b))) wnil)).
  Proof. destruct b as [fx en c]; destruct c; exact (fun H => H). Qed.

  (* ======================================================================
     A CONTRACT, RUN INSIDE A PROGRAM (PLAN-valid-blk-annot.md Phase 4).
     The contract-level soundness lemma: premises say only that the contract
     is valid (sealed -- no annotation list, no raw VC, no block premise),
     where it is placed, and that its code IS the program's code there
     (an AST-level containment).  The program is a plain `gmap _ AST`.

     Why this is sound although the executor needs an ANNOTATED map: the
     concrete run only ever reads the map at addresses the contract's own
     table matched (itable_rel).  So contract_setup builds, inside the proof,
     M := (the contract's annotated code at pbase) ∪ (the rest, plain), whose
     projection is the program, which is faithful to the contract's table,
     and whose blocks are all the contract's own (sound by annotsValid).
     ====================================================================== *)
  Lemma blocksSound_of_map (words : bv xlenbits -> bv word)
      (M : gmap (bv xlenbits) AnnotInstr) :
    (forall v ai, M !! v = Some ai ->
       forall b, ai_block ai = Some b -> blkValid b) ->
    ⊢ blocksSound words M.
  Proof.
    intros HM. iIntros "!>" (v ai b) "%Hlk %Hb".
    iApply (HM v ai Hlk b Hb Σ GS words v).
  Qed.

  Lemma contract_setup {R : LCtx} (c : @CFGVerifierContract R)
      (Hc : ValidCFGVerifierContract c)
      (ι : Valuation R) (pbase : bv xlenbits) (P : gmap (bv xlenbits) AST)
      (Hplace : inst (T := fun Σ => Term Σ ty_xlenbits) (cfg_placement c) ι = SyncVal pbase)
      (Hfit : (bv.bin pbase + 4 * N.of_nat (length (cfg_instrs c)) < bv.exp2 xlenbits)%N)
      (Hin : instrs_of_list pbase (cfg_instrs c) ⊆ P) :
    exists (annot : list AnnotInstr) (M : gmap (bv xlenbits) AnnotInstr),
      safeE (cfg_postprocess (scfg_verification_condition
        (extend_to_minimal_pre (cfg_precondition c))
        (table_of_list (cfg_placement c) 0 annot)
        (cfg_exit c) (cfg_fuel c) (cfg_postcondition c) wnil))
      /\ ai_instr <$> M = P
      /\ itable_rel (w := wlctx R) M
           (table_of_list (cfg_placement c) 0 annot) ι
      /\ (forall words, ⊢ blocksSound words M).
  Proof.
    apply ValidCFGVerifierContract_elim in Hc as (annot & Hv & Hstrip & Hval).
    exists annot, (instrs_of_list pbase annot ∪ (AST_AnnotInstr <$> P)).
    split; [destruct c; exact Hv|].
    split; [|split].
    - rewrite map_fmap_union.
      assert (E1 : ai_instr <$> instrs_of_list pbase annot = instrs_of_list pbase (cfg_instrs c)).
      { rewrite <- Hstrip. unfold strip. now rewrite fmap_instrs_of_list. }
      rewrite E1. rewrite <- map_fmap_compose.
      assert (E2 : (ai_instr ∘ AST_AnnotInstr) <$> P = P)
        by (apply map_eq; intros k; rewrite lookup_fmap; destruct (P !! k); reflexivity).
      rewrite E2. now apply map_subseteq_union.
    - apply (itable_faith_weaken (m := instrs_of_list pbase annot)).
      + apply map_union_subseteq_l.
      + apply itable_faith_of_list; [exact Hplace|].
        rewrite <- (strip_length annot). rewrite Hstrip. exact Hfit.
    - intros words. apply blocksSound_of_map.
      intros v ai Hlk. apply lookup_union_Some_raw in Hlk as [Hl|[_ Hr]].
      + apply instrs_of_list_elem_of in Hl.
        unfold annotsValid in Hval. rewrite List.Forall_forall in Hval.
        exact (Hval _ Hl).
      + rewrite lookup_fmap in Hr. destruct (P !! v); cbn in Hr; [|discriminate].
        injection Hr as <-. discriminate.
  Qed.

  Lemma contract_run {R : LCtx} (c : @CFGVerifierContract R)
      (Hc : ValidCFGVerifierContract c)
      (ι : Valuation R) (pbase : bv xlenbits) (P : gmap (bv xlenbits) AST)
      (cexit : RelVal ty_xlenbits) (ExitCond : iProp Σ)
      (Hplace : inst (T := fun Σ => Term Σ ty_xlenbits) (cfg_placement c) ι = SyncVal pbase)
      (Hfit : (bv.bin pbase + 4 * N.of_nat (length (cfg_instrs c)) < bv.exp2 xlenbits)%N)
      (Hin : instrs_of_list pbase (cfg_instrs c) ⊆ P)
      (Hef : etable_rel (w := wlctx R) cexit (cfg_exit c) ι) :
    ⊢ ∀ a : RelVal ty_xlenbits,
        asn.interpret (extend_to_minimal_pre (cfg_precondition c)) (ι.["a"∷ty_xlenbits ↦ a]) ∗
        ⌜secLeak a⌝ ∗ pc ↦ᵣ a ∗ (∃ v, nextpc ↦ᵣ v) ∗
        ptsto_instrs P -∗
        (∀ an,
           ⌜∃ v, an = SyncVal v ∧ exit_hit cexit v = true⌝ ∗
           pc ↦ᵣ an ∗ (∃ v, nextpc ↦ᵣ v) ∗
           ptsto_instrs P ∗
           asn.interpret (cfg_postcondition c) (ι.["a"∷ty_xlenbits ↦ a].["an"∷ty_xlenbits ↦ an]) -∗
           ExitCond) -∗
        myWP2_loop ExitCond.
  Proof.
    destruct (contract_setup c Hc ι pbase P Hplace Hfit Hin) as (annot & M & Hv & HM & Hif & Hbs).
    subst P.
    exact (sound_scfg_verification_condition_myWP2 Hv ExitCond Hif Hef Hbs).
  Qed.

  (* ---- THE PLACEMENT FACT, READ OFF THE PRECONDITION ----------------------
     The one thing a block needs that a segment does not.  A segment's caller
     NAMES its valuation, so `inst place iota = ...` is an ordinary argument;
     a block's valuation is an existential witness produced by the VC's own
     proof (cexec_block binds it with CPureSpec.angelic_ctx), so the fact has
     to be DERIVED, and the precondition is the only thing known about the
     witness.  gen_seg_contract_at's leading `asn_pc_eq` conjunct is exactly
     it.  Stated over the general generator: the exit plays no part. *)
  Lemma seg_pre_placement {R : LCtx}
      (base : Term R ty_xlenbits) (base_a : Term (R ▻ "a"∷ty_xlenbits) ty_xlenbits)
      (ex : Term R ty_xlenbits)
      (code : list AST) (fl : nat) (regs : list reg_spec_rel)
      (extra_pre : Assertion (R ▻ "a"∷ty_xlenbits))
      (post : Assertion (R ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits))
      (iota : Valuation R) (v : bv xlenbits)
      (Hba : inst (T := fun Σ => Term Σ ty_xlenbits) base_a
               (iota.["a"∷ty_xlenbits ↦ ty.SyncVal v])
             = inst (T := fun Σ => Term Σ ty_xlenbits) base iota) :
    asn.interpret (extend_to_minimal_pre (cfg_precondition
        (gen_seg_contract_at base base_a ex code fl regs extra_pre post)))
      (iota.["a"∷ty_xlenbits ↦ ty.SyncVal v])
    ⊢ ⌜ inst (T := fun Σ => Term Σ ty_xlenbits)
          (cfg_placement (gen_seg_contract_at base base_a ex code fl regs
             extra_pre post)) iota
        = ty.SyncVal v ⌝.
  Proof.
    cbn [gen_seg_contract_at cfg_precondition cfg_placement].
    rewrite asn_canon_interp_ext. cbn [extend_to_minimal_pre].
    iIntros "((Hpc & _) & _)".
    unfold asn_pc_eq in *.
    iDestruct "Hpc" as "[%Hpc _]".
    iPureIntro.
    (* `cbn`/`unfold` will NOT fire through instprop's class dispatch, even
       though the formula is constructor-headed and `Arguments` says it should.
       `change` goes by conversion and does -- rocq-implementation section 1,
       "when cbn stalls on something reflexivity proves". *)
    change (instprop (formula_propeq (term_var "a") base_a)
              iota.["a"∷ty_xlenbits ↦ SyncVal v])
      with (inst (T := fun Σ => Term Σ ty_xlenbits) (term_var "a")
              iota.["a"∷ty_xlenbits ↦ SyncVal v]
            = inst (T := fun Σ => Term Σ ty_xlenbits) base_a
                iota.["a"∷ty_xlenbits ↦ SyncVal v]) in Hpc.
    cbn [inst inst_term] in Hpc |- *.
    rewrite Hba in Hpc.
    rewrite env.lookup_snoc_zero in Hpc.
    symmetry. exact Hpc.
  Qed.

  (* ---- ...AND THE NO-WRAP BOUND, FROM THE SAME PRECONDITION ----------------
     gen_seg_contract_at's second conjunct, gen_base_bound, says
     `unsigned base + 4·len code ≤ lenAddr`; with the placement fact it is a
     bound on the entry pc v itself.  This is what lets blockFaithful_of_seg_at
     drop its no-wrap premise, and hence what makes Adequacy.blkValid
     unconditional (PLAN-valid-blk-annot.md, option B).  `lia` is avoided on
     the last step: this file imports stdpp's gmap (gmap-pitfalls). *)
  Lemma seg_pre_bound {R : LCtx}
      (base : Term R ty_xlenbits) (base_a : Term (R ▻ "a"∷ty_xlenbits) ty_xlenbits)
      (ex : Term R ty_xlenbits)
      (code : list AST) (fl : nat) (regs : list reg_spec_rel)
      (extra_pre : Assertion (R ▻ "a"∷ty_xlenbits))
      (post : Assertion (R ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits))
      (iota : Valuation R) (v : bv xlenbits)
      (Hba : inst (T := fun Σ => Term Σ ty_xlenbits) base_a
               (iota.["a"∷ty_xlenbits ↦ ty.SyncVal v])
             = inst (T := fun Σ => Term Σ ty_xlenbits) base iota)
      (Hp : inst (T := fun Σ => Term Σ ty_xlenbits) base iota = ty.SyncVal v) :
    asn.interpret (extend_to_minimal_pre (cfg_precondition
        (gen_seg_contract_at base base_a ex code fl regs extra_pre post)))
      (iota.["a"∷ty_xlenbits ↦ ty.SyncVal v])
    ⊢ ⌜ (bv.bin v + 4 * N.of_nat (length code) <= lenAddr)%N ⌝.
  Proof.
    cbn [gen_seg_contract_at cfg_precondition].
    rewrite asn_canon_interp_ext. cbn [extend_to_minimal_pre].
    iIntros "((_ & Hb & _) & _)".
    unfold gen_base_bound.
    iDestruct "Hb" as "[%Hb _]".
    iPureIntro.
    cbn in Hb. rewrite Hba Hp in Hb. cbn in Hb.
    unfold bv.unsigned in Hb.
    (* a relop is pointwise now: one conjunct per side *)
    apply N2Z.inj_le; rewrite N2Z.inj_add; exact (proj1 Hb).
  Qed.

  (* ---- THE EXIT IS A SyncVal: the one exit-specific obligation -------------
     etable_rel asks for it.  The two ways an exit gets it, one lemma each:
     an OFFSET exit `base + target` from the placement (every loop and
     straight segment), and an exit the precondition makes PUBLIC with a
     leading `secLeak ex_a` in extra_pre (a function's return address,
     PLAN-rsa.md).  Neither is special to its kind of block: they are just
     the two available reasons. *)
  Lemma seg_exit_sync_off {R : LCtx} (base : Term R ty_xlenbits) (target : N)
      (iota : Valuation R) (v : bv xlenbits) :
    inst (T := fun Σ => Term Σ ty_xlenbits) base iota = ty.SyncVal v ->
    exists x, inst (T := fun Σ => Term Σ ty_xlenbits) (exit_of_off base target) iota
              = ty.SyncVal x.
  Proof.
    intros Hp. destruct (@etable_faith_exit_of_off _ base iota v target Hp) as (x & Hx & _).
    eauto.
  Qed.

  Lemma seg_exit_sync_pub {R : LCtx}
      (base : Term R ty_xlenbits) (base_a : Term (R ▻ "a"∷ty_xlenbits) ty_xlenbits)
      (ex : Term R ty_xlenbits) (ex_a : Term (R ▻ "a"∷ty_xlenbits) ty_xlenbits)
      (code : list AST) (fl : nat) (regs : list reg_spec_rel)
      (extra_pre : Assertion (R ▻ "a"∷ty_xlenbits))
      (post : Assertion (R ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits))
      (iota : Valuation R) (v : bv xlenbits)
      (Hea : inst (T := fun Σ => Term Σ ty_xlenbits) ex_a
               (iota.["a"∷ty_xlenbits ↦ ty.SyncVal v])
             = inst (T := fun Σ => Term Σ ty_xlenbits) ex iota) :
    asn.interpret (extend_to_minimal_pre (cfg_precondition
        (gen_seg_contract_at base base_a ex code fl regs
           (asn.sep (asn.formula (formula_secLeak ex_a)) extra_pre) post)))
      (iota.["a"∷ty_xlenbits ↦ ty.SyncVal v])
    ⊢ ⌜ exists x, inst (T := fun Σ => Term Σ ty_xlenbits) ex iota = ty.SyncVal x ⌝.
  Proof.
    cbn [gen_seg_contract_at cfg_precondition].
    rewrite asn_canon_interp_ext. cbn [extend_to_minimal_pre].
    iIntros "((_ & _ & (Hs & _) & _) & _)".
    iDestruct "Hs" as "[%Hs _]".
    iPureIntro.
    change (instprop (formula_secLeak ex_a) iota.["a"∷ty_xlenbits ↦ SyncVal v])
      with (secLeak (inst (T := fun Σ => Term Σ ty_xlenbits) ex_a
                       iota.["a"∷ty_xlenbits ↦ SyncVal v])) in Hs.
    rewrite Hea in Hs.
    destruct (inst (T := fun Σ => Term Σ ty_xlenbits) ex iota) as [l r].
    hnf in Hs. cbn in Hs. subst r. exists l. reflexivity.
  Qed.

  (* ---- ...AND THE WHOLE blockFaithful, FOR A GENERATED SEGMENT ------------
     The instruction half wants only the placement fact (and the no-wrap
     bound); the exit half only that the exit is a SyncVal, which is the
     premise `Hex` -- discharged by seg_exit_sync_off or seg_exit_sync_pub.
     Since PLAN-exit-targets.md the exit is a term over the contract's own
     context, so a block depends on no load address (and since
     PLAN-valid-blk-annot §8.2 a contract has none). *)
  Lemma blockFaithful_of_seg_at {R : LCtx}
      (base : Term R ty_xlenbits) (base_a : Term (R ▻ "a"∷ty_xlenbits) ty_xlenbits)
      (ex : Term R ty_xlenbits)
      (code : list AST) (fl : nat) (regs : list reg_spec_rel)
      (extra_pre : Assertion (R ▻ "a"∷ty_xlenbits))
      (post : Assertion (R ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits))
      (v : bv xlenbits) (ab : list AnnotInstr)
      (Hba : forall iota : Valuation R,
               inst (T := fun Σ => Term Σ ty_xlenbits) base_a
                 (iota.["a"∷ty_xlenbits ↦ ty.SyncVal v])
               = inst (T := fun Σ => Term Σ ty_xlenbits) base iota)
      (Hex : forall iota : Valuation R,
               asn.interpret (extend_to_minimal_pre (cfg_precondition
                   (gen_seg_contract_at base base_a ex code fl regs extra_pre post)))
                 (iota.["a"∷ty_xlenbits ↦ ty.SyncVal v])
               ⊢ ⌜ exists x, inst (T := fun Σ => Term Σ ty_xlenbits) ex iota = ty.SyncVal x ⌝)
      (* ab is this segment's code, annotated.  The no-wrap bound it used to
         take (Hrep) now comes from the precondition (seg_pre_bound). *)
      (Hab : strip ab = code) :
    ⊢ blockFaithful ab v
        (selfBlk (gen_seg_contract_at base base_a ex code fl regs
                    extra_pre post))
        (table_of_list (cfg_placement (gen_seg_contract_at base base_a ex code
                          fl regs extra_pre post)) 0 ab).
  Proof.
    unfold blockFaithful.
    iIntros "!>" (iota) "Hpre".
    cbn [selfBlk blk_contract] in *.
    iDestruct (Hex iota with "Hpre") as "%Hr".
    iDestruct (seg_pre_placement base base_a ex code fl regs extra_pre post
                 iota v (Hba iota) with "Hpre") as "%Hp".
    iDestruct (seg_pre_bound base base_a ex code fl regs extra_pre post
                 iota v (Hba iota) Hp with "Hpre") as "%Hb".
    assert (Hrep : (bv.bin v + 4 * N.of_nat (length ab) < bv.exp2 xlenbits)%N).
    { rewrite <- (strip_length ab), Hab. pose proof lenAddr_rep. lia. }
    iPureIntro. split.
    - exact (itable_faith_of_list _ iota ab Hp Hrep).
    - destruct Hr as (x & Hx). exists x. split; [exact Hx | unfold blk_exit; exact Hx].
  Qed.

  (* ---- A BLOCK, FROM ITS CONTRACT -----------------------------------------
     A block premise is derivable from a verified contract "without having to
     redo the work": this is the loop rule (Adequacy.blockSound_of_loop_vc)
     instantiated at the contract's OWN table, and `seg_vc_loop` unblocks the
     stuck `cfg_map` so the two VCs are literally the same term.  Every block
     goes through the loop VC (TODO I7); one whose run never returns to its
     head just never uses the induction.

     It lives HERE rather than in Adequacy.v because Adequacy.v does not
     require Contracts.v, so `cfg_vc_loop` is not in scope there.  `tbl` is
     not a parameter: the VC was checked against `table_of_list (cfg_placement
     c) 0 ab` and nothing else.  `Hpl`: the precondition pins the placement to
     the entry address. *)
  Lemma blockSound_of_loop_contract (words : bv xlenbits -> bv word)
      (b : BlkAnnot) (ab : list AnnotInstr)
      (Hv : cfg_vc_loop b ab)
      (Hstrip : strip ab = cfg_instrs (blk_contract b))
      (Hbs : forall v, ⊢ blocksSound words (instrs_of_list v ab))
      (Hpl : forall v (ι : Valuation (blk_ctx b)),
          asn.interpret (extend_to_minimal_pre (cfg_precondition (blk_contract b)))
            (ι.["a"∷ty_xlenbits ↦ SyncVal v]) ⊢
          ⌜inst (T := fun Σ => Term Σ ty_xlenbits) (cfg_placement (blk_contract b)) ι
           = SyncVal v⌝)
      (* the placement depends only on the FIXED parameters (the self-call
         shares them with the run; Adequacy.blockSound_of_loop_vc) *)
      (Hfix : forall (fx : Valuation (blk_fixed b)) (e1 e2 : Valuation (blk_entry b)),
          inst (T := fun Σ => Term Σ ty_xlenbits) (cfg_placement (blk_contract b)) (env.cat fx e1)
          = inst (T := fun Σ => Term Σ ty_xlenbits) (cfg_placement (blk_contract b)) (env.cat fx e2)) :
    (∀ v, blockFaithful ab v b (table_of_list (cfg_placement (blk_contract b)) 0 ab))
    ⊢ ∀ v, blockSound words v b.
  Proof.
    exact (blockSound_of_loop_vc words ab b _
             (seg_vc_loop b ab Hv) Hstrip Hbs Hpl Hfix).
  Qed.


End SegCompose.

(* ---- A VALID BLOCK, FROM A CONTRACT ANNOTATED WITH VALID BLOCKS ----------
   OUTSIDE Section SegCompose: blkValid quantifies over every Σ, while the
   section fixes one.
   (PLAN-valid-blk-annot.md Phase 3.)  A contract verified over an
   AnnotInstrV list is a valid block: its nested blocks are justified by
   their own proofs (Adequacy.blocksSound_of_V), so what remains is
   faithfulness at every address and the placement premise `Hpl`.  The VC is
   the loop VC (PLAN-loop-rule.md, TODO I7): the loop rule
   (Adequacy.blockSound_of_loop_vc) does the induction, if any.  The result
   goes straight into another program's annotation (vb_ok).
   For ANY block, split fixed/entry parameters included (PLAN-arrv-auto P3):
   `Hfix` says the placement depends only on the FIXED parameters, which the
   self-call shares with the run (Adequacy.blockSound_of_loop_vc). *)
Lemma blkValid_of_loop_blk (b : BlkAnnot)
    (LV : list (AnnotInstrV blkValid))
    (Hv : cfg_vc_loop b (List.map eraseV LV))
    (Hcode : List.map aiv_instr LV = cfg_instrs (blk_contract b))
    (Hf : forall Σ (GS : sailGS2 Σ) (v : bv xlenbits),
            ⊢ blockFaithful (List.map eraseV LV) v b
                (table_of_list (cfg_placement (blk_contract b)) 0 (List.map eraseV LV)))
    (Hpl : forall Σ (GS : sailGS2 Σ) (v : bv xlenbits) (ι : Valuation (blk_ctx b)),
        asn.interpret (extend_to_minimal_pre (cfg_precondition (blk_contract b)))
          (ι.["a"∷ty_xlenbits ↦ SyncVal v]) ⊢
        ⌜inst (T := fun Σ => Term Σ ty_xlenbits) (cfg_placement (blk_contract b)) ι = SyncVal v⌝)
    (Hfix : forall (fx : Valuation (blk_fixed b)) (e1 e2 : Valuation (blk_entry b)),
        inst (T := fun Σ => Term Σ ty_xlenbits) (cfg_placement (blk_contract b)) (env.cat fx e1)
        = inst (T := fun Σ => Term Σ ty_xlenbits) (cfg_placement (blk_contract b)) (env.cat fx e2)) :
  blkValid b.
Proof.
  intros Σ GS words v.
  iPoseProof (blockSound_of_loop_contract words b (List.map eraseV LV) Hv
                (eq_trans (strip_eraseV LV) Hcode)) as "H".
  - intros v'. apply blocksSound_of_V.
  - intros v' ι. apply (Hpl Σ GS v' ι).
  - exact Hfix.
  - iApply ("H" with "[]"); iIntros (v'); iApply Hf.
Qed.

(* Hex for an offset exit: the placement makes it a SyncVal
   (seg_exit_sync_off).  Used by blkValid_of_spec. *)
Local Lemma hex_of_offset_exit {Ctx : LCtx}
    (base : Term Ctx ty_xlenbits) (base_a : Term (Ctx ▻ "a"∷ty_xlenbits) ty_xlenbits)
    (code : list AST) (target : N) (fl : nat) (regs : list reg_spec_rel)
    (extra_pre : Assertion (Ctx ▻ "a"∷ty_xlenbits))
    (post : Assertion (Ctx ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits))
    (Hba : forall (v : bv xlenbits) (iota : Valuation Ctx),
             inst (T := fun Σ => Term Σ ty_xlenbits) base_a
               (iota.["a"∷ty_xlenbits ↦ ty.SyncVal v])
             = inst (T := fun Σ => Term Σ ty_xlenbits) base iota) :
  forall Σ (GS : sailGS2 Σ) (v : bv xlenbits) (iota : Valuation Ctx),
    asn.interpret (extend_to_minimal_pre (cfg_precondition
        (gen_seg_contract_at base base_a (exit_of_off base target) code fl regs extra_pre post)))
      (iota.["a"∷ty_xlenbits ↦ ty.SyncVal v])
    ⊢ ⌜ exists x, inst (T := fun Σ => Term Σ ty_xlenbits) (exit_of_off base target) iota = ty.SyncVal x ⌝.
Proof.
  intros Σ GS v iota. iIntros "Hpre".
  iDestruct (seg_pre_placement base base_a (exit_of_off base target) code fl regs
               extra_pre post iota v (Hba v iota) with "Hpre") as "%Hp".
  iPureIntro. exact (seg_exit_sync_off base target iota v Hp).
Qed.

(* A (possibly SPLIT: fixed F, entry E; PLAN-arrv-auto P3) block over a
   generated segment is valid from: the VC, "the annotated list is this
   code" (Hcode), the placement equation (Hba), that the exit is a SyncVal
   (Hex: seg_exit_sync_off for an offset exit, seg_exit_sync_pub for one the
   precondition makes public, e.g. a function's return address), and `Hfix`
   on the base, which is the placement.  The faithfulness is
   blockFaithful_of_seg_at's, by conversion: blockFaithful reads only
   blk_ctx, blk_contract and blk_exit, and `(F ▻▻ E) ▻▻ ε` reduces to
   `F ▻▻ E`.  Call sites use blkValid_of_spec below, which discharges every
   premise but the VC. *)
Lemma blkValid_of_seg_at_blk {F E : LCtx}
    (base : Term (F ▻▻ E) ty_xlenbits) (base_a : Term (F ▻▻ E ▻ "a"∷ty_xlenbits) ty_xlenbits)
    (ex : Term (F ▻▻ E) ty_xlenbits)
    (code : list AST) (fl : nat) (regs : list reg_spec_rel)
    (extra_pre : Assertion (F ▻▻ E ▻ "a"∷ty_xlenbits))
    (post : Assertion (F ▻▻ E ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits))
    (LV : list (AnnotInstrV blkValid))
    (Hba : forall (v : bv xlenbits) (iota : Valuation (F ▻▻ E)),
             inst (T := fun Σ => Term Σ ty_xlenbits) base_a
               (iota.["a"∷ty_xlenbits ↦ ty.SyncVal v])
             = inst (T := fun Σ => Term Σ ty_xlenbits) base iota)
    (Hex : forall Σ (GS : sailGS2 Σ) (v : bv xlenbits) (iota : Valuation (F ▻▻ E)),
             asn.interpret (extend_to_minimal_pre (cfg_precondition
                 (gen_seg_contract_at base base_a ex code fl regs extra_pre post)))
               (iota.["a"∷ty_xlenbits ↦ ty.SyncVal v])
             ⊢ ⌜ exists x, inst (T := fun Σ => Term Σ ty_xlenbits) ex iota = ty.SyncVal x ⌝)
    (Hfix : forall (fx : Valuation F) (e1 e2 : Valuation E),
        inst (T := fun Σ => Term Σ ty_xlenbits) base (env.cat fx e1)
        = inst (T := fun Σ => Term Σ ty_xlenbits) base (env.cat fx e2))
    (Hcode : List.map aiv_instr LV = code)
    (Hv : cfg_vc_loop {| blk_fixed := F; blk_entry := E;
                         blk_contract := gen_seg_contract_at base base_a ex code fl regs extra_pre post |}
            (List.map eraseV LV)) :
  blkValid {| blk_fixed := F; blk_entry := E;
              blk_contract := gen_seg_contract_at base base_a ex code fl regs extra_pre post |}.
Proof.
  apply (blkValid_of_loop_blk _ LV Hv Hcode); [ | | exact Hfix].
  - intros Σ GS v.
    exact (blockFaithful_of_seg_at base base_a ex code fl regs extra_pre post v
             (List.map eraseV LV) (Hba v) (Hex Σ GS v) (eq_trans (strip_eraseV LV) Hcode)).
  - intros Σ GS v iota. exact (seg_pre_placement base base_a ex code fl regs
                                 extra_pre post iota v (Hba v iota)).
Qed.

(* ...and THE one lemma for a block given as a `GenSegment.SegSpec`
   (PLAN-segspec): split or self, offset or return exit.  The record derives
   both base terms from ONE membership proof in the FIXED context, so the
   premises every site used to re-prove are structural here:
     Hba  -- by conversion (in_succ / lookup_at reduce; no unfolding of E);
     Hfix -- env.lookup_cat_left on both sides;
     Hex  -- seg_exit_sync_off (offset) or seg_exit_sync_pub (return: the
             secLeak conjunct ss_contract adds).
   `Herase` keeps the VC's annotation list `L` separate from the V-list `LV`,
   so a VC lemma stated over a named light list fits unchanged (`eq_refl`
   when erasure is conversion). *)
Lemma blkValid_of_spec {F E : LCtx} (s : SegSpec F E)
    (LV : list (AnnotInstrV blkValid)) (L : list AnnotInstr)
    (Hcode  : List.map aiv_instr LV = ss_code s)
    (Herase : List.map eraseV LV = L)
    (Hv     : cfg_vc_loop (ss_blk s) L) :
  blkValid (ss_blk s).
Proof.
  subst L.
  destruct s as [x xin ex code fl regs pre post].
  set (b  := @term_var (F ▻▻ E) x ty_xlenbits (ctx.in_cat_left E xin)).
  set (ba := @term_var (F ▻▻ E ▻ "a"∷ty_xlenbits) x ty_xlenbits
               (ctx.in_succ (ctx.in_cat_left E xin))).
  assert (Hba : forall (v : bv xlenbits) (iota : Valuation (F ▻▻ E)),
             inst (T := fun Σ => Term Σ ty_xlenbits) ba
               (iota.["a"∷ty_xlenbits ↦ ty.SyncVal v])
             = inst (T := fun Σ => Term Σ ty_xlenbits) b iota)
    by (intros; reflexivity).
  assert (Hfix : forall (fx : Valuation F) (e1 e2 : Valuation E),
             inst (T := fun Σ => Term Σ ty_xlenbits) b (env.cat fx e1)
             = inst (T := fun Σ => Term Σ ty_xlenbits) b (env.cat fx e2))
    by (intros fx e1 e2; exact (eq_trans (env.lookup_cat_left xin fx e1)
                                         (eq_sym (env.lookup_cat_left xin fx e2)))).
  destruct ex as [t | r rin].
  - exact (blkValid_of_seg_at_blk b ba (exit_of_off b t) code fl regs pre post LV Hba
             (hex_of_offset_exit b ba code t fl regs pre post Hba) Hfix Hcode Hv).
  - exact (blkValid_of_seg_at_blk b ba (@term_var _ r ty_xlenbits rin) code fl regs _ post
             LV Hba
             (fun Σ GS v iota =>
                seg_exit_sync_pub b ba (@term_var _ r ty_xlenbits rin)
                  (@term_var _ r ty_xlenbits (ctx.in_succ rin)) code fl regs pre post
                  iota v eq_refl)
             Hfix Hcode Hv).
Qed.

(* Ltac defined INSIDE a Section does not survive `End`, so these live after
   it.  They need no section variable -- a tactic is syntax. *)

