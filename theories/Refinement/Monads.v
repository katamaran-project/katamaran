(******************************************************************************)
(* Copyright (c) 2020 Dominique Devriese, Georgy Lukyanov,                    *)
(*   Sander Huyghebaert, Steven Keuchel                                       *)
(* All rights reserved.                                                       *)
(*                                                                            *)
(* Redistribution and use in source and binary forms, with or without         *)
(* modification, are permitted provided that the following conditions are     *)
(* met:                                                                       *)
(*                                                                            *)
(* 1. Redistributions of source code must retain the above copyright notice,  *)
(*    this list of conditions and the following disclaimer.                   *)
(*                                                                            *)
(* 2. Redistributions in binary form must reproduce the above copyright       *)
(*    notice, this list of conditions and the following disclaimer in the     *)
(*    documentation and/or other materials provided with the distribution.    *)
(*                                                                            *)
(* THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS        *)
(* "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED  *)
(* TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR *)
(* PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR          *)
(* CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL,      *)
(* EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO,        *)
(* PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR         *)
(* PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF     *)
(* LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING       *)
(* NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS         *)
(* SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.               *)
(******************************************************************************)

From Coq Require Import
     Classes.Morphisms
     Classes.Morphisms_Prop.
From Equations Require Import
     Equations.
From Katamaran Require Import
     Prelude
     Base
     Shallow.Monads
     Symbolic.Monads
     Symbolic.Propositions
     Symbolic.Solver
     Symbolic.UnifLogic
     Symbolic.Worlds
     Syntax.Assertions
     Syntax.Chunks
     Syntax.Formulas
     Syntax.Predicates.

Import ctx.notations.
Import env.notations.

Set Implicit Arguments.

Module Type RefinementMonadsOn
  (Import B : Base)
  (Import PK : PredicateKit B)
  (Import WR : WorldsMixin B PK)
  (Import SK : SolverKit B PK WR)
  (Import SP : SymPropOn B PK WR)
  (Import UL : UnifLogicOn B PK WR)
  (Import LSP : LogSymPropOn B PK WR SP UL)
  (Import GS : GenericSolverOn B PK WR SK SP UL LSP)
  (Import AS : AssertionsOn B PK WR)
  (Import SHAL : ShallowMonadsOn B PK WR SP AS)
  (Import SYMB : SymbolicMonadsOn B PK WR SK SP UL LSP GS AS).

  Import ModalNotations.
  Import LogicalSoundness.
  Import SymProp RSolve.

  Import logicalrelation logicalrelation.notations proofmode.
  Import iris.bi.interface iris.proofmode.tactics.

  Definition RPureSpec [SA CA] (RA : Rel SA CA) :
    Rel (SPureSpec SA) (CPureSpec CA) := □ᵣ(RA -> ℙ) -> ℙ.

  Module PureSpec.

    Definition RPureSpec [SA CA] (RA : Rel SA CA) :
      Rel (SPureSpec SA) (CPureSpec CA) := □ᵣ(RA -> RProp) -> RProp.

    Lemma refine_run {w} :
      ⊢ ℛ⟦RPureSpec RUnit -> RProp ⟧ CPureSpec.run (SPureSpec.run (w := w)).
    Proof.
      iIntros (c cs) "Hc".
      unfold CPureSpec.run.
      iApply "Hc".
      now iIntros (w2 ω) "!> %k %K _".
    Qed.

    Lemma refine_pure `{RA : Rel SA CA} {w} :
      ⊢ ℛ⟦RA -> RPureSpec RA⟧ CPureSpec.pure (SPureSpec.pure (w := w)).
    Proof.
      iIntros (v va) "Hv".
      iIntros (k K) "Hk".
      iMod "Hk".
      unfold CPureSpec.pure.
      now iApply "Hk".
    Qed.

    #[export] Instance refine_compat_purespec_pure `{RA : Rel SA CA} {w} :
      RefineCompat (RA -> RPureSpec RA) CPureSpec.pure w (SPureSpec.pure (w := w)) _
      := MkRefineCompat refine_pure.

    Lemma refine_bind `{RA : Rel SA CA, RB : Rel SB CB} {w} :
      ⊢ ℛ⟦RPureSpec RA -> □ᵣ(RA -> RPureSpec RB) -> RPureSpec RB⟧
        CPureSpec.bind (SPureSpec.bind (w := w)).
    Proof.
      iIntros (c cs) "Hc".
      iIntros (k ks) "Hk".
      iIntros (kk kks) "Hkk".
      unfold CPureSpec.bind, SPureSpec.bind.
      iApply "Hc".
      iIntros (w2 ω2) "!>".
      iIntros (v vs) "Hv".
      iApply ("Hk" with "Hv").
      now iApply (refine_four with "Hkk").
    Qed.

    #[export] Instance refine_compat_bind `{RA : Rel SA CA, RB : Rel SB CB} {w} :
      RefineCompat (RPureSpec RA -> □ᵣ(RA -> RPureSpec RB) -> RPureSpec RB)
        CPureSpec.bind w (SPureSpec.bind (w := w)) emp :=
      MkRefineCompat refine_bind.

    (* The concrete side of a refinement can be weakened pointwise: RProp is
       "symbolic implies concrete", so any consequence of the refined concrete
       spec is also refined by the same symbolic spec. *)
    Lemma refine_purespec_mono `{RA : Rel SA CA} {w} {c c' : CPureSpec CA}
      {s : SPureSpec SA w} (Hcc' : forall Φ, c Φ -> c' Φ) :
      ⊢ ℛ⟦RPureSpec RA⟧ c s -∗ ℛ⟦RPureSpec RA⟧ c' s.
    Proof.
      iIntros "Hcs %Φ %Φs HΦ".
      iSpecialize ("Hcs" with "HΦ").
      unfold RProp; cbn.
      iIntros "HSP".
      iDestruct ("Hcs" with "HSP") as "%Hc".
      iPureIntro. now apply Hcc'.
    Qed.

    Lemma refine_block `{R : Rel AT A} {w} :
      ⊢ ℛ⟦RPureSpec R⟧ CPureSpec.block (@SPureSpec.block AT w).
    Proof. done. Qed.

    #[export] Instance refine_compat_block`{R : Rel AT A} {w : World} :
      RefineCompat (RPureSpec R) CPureSpec.block w (SPureSpec.block (w := w)) _ :=
      MkRefineCompat refine_block.

    Lemma refine_error `{RA : Rel AT A} {w} m :
      ⊢ ℛ⟦RMsg _ (RPureSpec RA)⟧ m (@SPureSpec.error _ w).
    Proof.
      unfold RMsg, RPureSpec, RProp; cbn.
      iIntros (msg k K) "Hk".
      now cbn.
    Qed.

    #[export] Program Instance refine_compat_error `{RA : Rel AT A} {w : World} {cm : CPureSpec A} {msg} :
      RefineCompat (RPureSpec RA) cm w (SPureSpec.error (w := w) msg) emp :=
      MkRefineCompat _.
    Next Obligation.
      iIntros (AT A RA w cm msg) "_".
      now iApply refine_error.
    Qed.

    Lemma refine_angelic (x : option LVar) σ {w} :
      ⊢ ℛ⟦RPureSpec (RVal σ)⟧ (CPureSpec.angelic σ) (SPureSpec.angelic (w := w) x σ).
    Proof.
      unfold CPureSpec.angelic, SPureSpec.angelic; simpl.
      iIntros (k K) "HKk HK".
      rewrite knowing_acc_snoc_right2.
      iDestruct "HK" as "[%v HSP]".
      iSpecialize ("HKk" $! _ (acc_snoc_right (b := fresh_lvar w x∷σ)) v term_var_zero).
      iDestruct (knowing_assuming with "[$HKk $HSP]") as "H".
      iApply (knowing_pure2 _ with "H").
      iIntros "((Hv & HK) & HKk)".
      iExists v.
      now iApply ("HKk" with "Hv").
    Qed.

    #[export] Program Instance refine_compat_angelic (x : option LVar) {w : World} {σ}:
      RefineCompat (RPureSpec (RVal σ)) (CPureSpec.angelic σ) w (SPureSpec.angelic (w := w) x σ) emp :=
      MkRefineCompat (refine_angelic _ _).

    Lemma refine_demonic (x : option LVar) σ {w} :
      ⊢ ℛ⟦RPureSpec (RVal σ)⟧ (CPureSpec.demonic σ) (SPureSpec.demonic (w := w) x σ).
    Proof.
      unfold CPureSpec.demonic, SPureSpec.demonic.
      iIntros (k K) "HK HSP".
      iIntros (v).
      iSpecialize ("HK" $! _ (acc_snoc_right (b := fresh_lvar w x∷σ)) v term_var_zero).
      cbn.
      rewrite assuming_acc_snoc_right2.
      iDestruct (knowing_assuming with "[$HK $HSP]") as "H".
      iApply (knowing_pure2 _ with "H").
      iIntros "[HKk HSP]".
      now iApply "HKk".
    Qed.

    #[export] Program Instance refine_compat_demonic (x : option LVar) {w : World} {σ}:
        RefineCompat (RPureSpec (RVal σ)) (CPureSpec.demonic σ) w (SPureSpec.demonic (w := w) x σ) emp :=
        MkRefineCompat (refine_demonic _ _).

    Lemma refine_angelic_ctx {N : Set} {n : N -> LVar} {w} :
      ⊢ ℛ⟦∀ᵣ Δ, RPureSpec (RNEnv N Δ)⟧
        CPureSpec.angelic_ctx (SPureSpec.angelic_ctx (w := w) n).
    Proof.
      iIntros (Δ).
      iInduction Δ as [|Δ IHΔ b] "Hind";
        unfold SPureSpec.angelic_ctx, CPureSpec.angelic_ctx;
        rsolve.
    Qed.

    #[export] Instance refine_compat_angelic_ctx {N : Set} {n : N -> LVar} {w} {Δ} :
      RefineCompat (RPureSpec (RNEnv N Δ)) (CPureSpec.angelic_ctx Δ) w (SPureSpec.angelic_ctx n (w := w) Δ) emp.
    Proof. constructor. iIntros. iApply refine_angelic_ctx. Defined.

    Lemma refine_demonic_ctx {N : Set} {n : N -> LVar} {w} :
      ⊢ ℛ⟦∀ᵣ Δ : NCtx N Ty, RPureSpec (RNEnv N Δ)⟧
        CPureSpec.demonic_ctx (SPureSpec.demonic_ctx (w := w) n).
    Proof.
      iIntros (Δ).
      iInduction Δ as [|Δ IHΔ b] "Hind";
        unfold SPureSpec.demonic_ctx, CPureSpec.demonic_ctx.
      - iApply (refine_pure (RA := RNEnv N [ctx])).
        now iApply (repₚ_triv (T := λ Σ, NamedEnv (Term Σ) [ctx])).
      - iApply (refine_bind (RA := RNEnv N Δ) (RB := RNEnv N (Δ ▻ b)) with "Hind []").
        iIntros (w1 ω1) "!> %v %vs Hv"; rsolve.
    Qed.

    #[export] Instance refine_compat_demonic_ctx {N : Set} {n : N -> LVar} {w} {Δ}:
      RefineCompat (RPureSpec (RNEnv N Δ)) (CPureSpec.demonic_ctx Δ) w (SPureSpec.demonic_ctx n (w := w) Δ) emp.
    Proof. constructor. iIntros. iApply refine_demonic_ctx. Defined.

    Lemma obligation_equiv {w : World} (msg : AMessage w) (fml : Formula w) :
      (Obligation msg fml : Pred w) ⊣⊢ instprop fml.
    Proof. crushPredEntails3.
           - now destruct H0. 
           - now constructor.
    Qed.

    Lemma obligation_equiv_pred {w : World} (msg : AMessage w) (fml : Formula w) :
      (Obligation msg fml : Pred w) ⊣⊢ instpred fml.
    Proof. crushPredEntails3.
           - rewrite ?instpred_prop. now destruct H0.
           - rewrite instpred_prop in H0. now constructor.
    Qed.

    Lemma safe_assume_triangular {w0 w1} (ζ : Tri w0 w1) (o : 𝕊 w1) :
      (psafe (assume_triangular ζ o) ⊣⊢ (assuming (acc_triangular ζ) (psafe o))).
    Proof.
      induction ζ; first by rewrite assuming_id.
      cbn [sub_triangular].
      rewrite (assuming_trans (ω23 := acc_triangular ζ)).
      cbn.
      now rewrite IHζ.
    Qed.

    Lemma safe_assume_pathcondition_without_solver {w : World}
      (C : PathCondition w) (p : 𝕊 w) :
      psafe (assume_pathcondition_without_solver C p) ⊣⊢
        (instpred C -∗ psafe (w := wpathcondition w C) p).
    Proof.
      revert p. induction C; cbn; intros p.
      - destruct w. (* needed to make coq see that wpathcondition w0 [ctx] is the same as w0 *)
        now rewrite bi.emp_wand.
      - rewrite IHC.
        cbn.
        change (instpred_ctx C) with (instpred C).
        rewrite <-bi.wand_curry.
        (* Coq doesn't see that instpred is parametric in the world. Fortunately,
         * instpred_prop happens to imply this.
         *)
        enough (instpred (w := w) b ⊣⊢ instpred (w := wpathcondition w C) b) as H by now rewrite H.
        constructor; intros.
        now rewrite !instpred_prop.
    Qed.

    (* TODO: more logical inst_triangular *)
    Lemma safe_assert_triangular {w0 w1} msg (ζ : Tri w0 w1)
      (o : AMessage w1 -> 𝕊 w1) :
      (psafe (assert_triangular msg ζ o) ⊣⊢
         (knowing (acc_triangular ζ) (psafe (o (subst msg (sub_triangular ζ)))))).
    Proof.
      revert o. induction ζ; intros o.
      - now rewrite knowing_id subst_sub_id.
      - cbn [psafe assert_triangular acc_triangular].
        rewrite obligation_equiv.
        cbn [sub_triangular].
        rewrite (knowing_trans (w2 := wsubst _ _ _)).
        rewrite subst_sub_comp.
        rewrite (IHζ (subst msg (sub_single xIn t)) o).
        now rewrite knowing_acc_subst_right.
    Qed.

    Lemma safe_assert_pathcondition_without_solver {w0 : World}
      (msg : AMessage w0) (C : PathCondition w0) (p : 𝕊 w0) :
      psafe (assert_pathcondition_without_solver msg C p) ⊣⊢
        (instpred C ∗ psafe (w := wpathcondition w0 C) p).
    Proof.
      unfold assert_pathcondition_without_solver. revert p.
      induction C; cbn; intros p.
      - rewrite bi.True_sep.
        now destruct w0.
      - rewrite IHC; cbn.
        rewrite bi.sep_assoc.
        now rewrite <-obligation_equiv_pred.
    Qed.

    Lemma refine_assert_pathcondition {w} :
      ⊢ ℛ⟦RMsg _ (RPathCondition -> RPureSpec RUnit)⟧
        CPureSpec.assert_pathcondition (SPureSpec.assert_pathcondition (w := w)).
    Proof.
      unfold SPureSpec.assert_pathcondition, CPureSpec.assert_pathcondition.
      iIntros (msg cC sC) "HC %cΦ %sΦ rΦ HΦ".
      destruct (combined_solver_spec w sC) as [[w1 [ζ sc1]] Hsolver|Hsolver].
      - rewrite safe_assert_triangular.
        rewrite safe_assert_pathcondition_without_solver.
        iSplit.
        + iDestruct (knowing_sepₚ with "HΦ") as "[Hsc1 _]".
          rewrite Hsolver.
          iApply ("HC" with "Hsc1").
        + iSpecialize ("rΦ" $! (wpathcondition w1 sc1) (acc_trans (acc_triangular ζ) (acc_pathcondition_right w1 sc1))).
          rewrite assuming_trans.
          iPoseProof (knowing_assuming (acc_triangular ζ) with "[$HΦ $rΦ]") as "H".
          iApply knowing_pure.
          iApply (knowing_proper with "H").
          iIntros "((Hsc1 & HsΦ) & HΦ)".
          iPoseProof (assuming_acc_pathcondition_right with "[$HΦ $Hsc1]") as "HΦ".
          unfold RImpl, RProp; cbn.
          repeat change (@bi_forall (@bi_pred (wpathcondition w1 sc1)) ?A ?P) with (@bi_forall (@bi_pred w1) A P).
          repeat change (@bi_wand (@bi_pred (wpathcondition w1 sc1)) ?P ?Q) with (@bi_wand (@bi_pred w1) P Q).
          repeat change (@repₚ ?T  ?A ?instTA ?t1 (wpathcondition w1 sc1) ?t2) with (@repₚ T A instTA t1 w1 t2).
          iApply ("HΦ" with "[] HsΦ").
          now iApply refine_unit.
      - cbn.
        iDestruct "HΦ" as "%fls".
        destruct fls.
    Qed.

    #[export, refine] Instance refine_compat_assert_pathcondition {w msg} :
      RefineCompat (RPathCondition -> RPureSpec RUnit)
        CPureSpec.assert_pathcondition w (SPureSpec.assert_pathcondition (w := w) msg) emp :=
      MkRefineCompat _.
    Proof. iIntros "_". now iApply (refine_assert_pathcondition $! msg). Qed.

    Lemma refine_assume_pathcondition {w} :
      ⊢ ℛ⟦RPathCondition -> RPureSpec RUnit⟧
        CPureSpec.assume_pathcondition (SPureSpec.assume_pathcondition (w := w)).
    Proof.
      unfold SPureSpec.assume_pathcondition, CPureSpec.assume_pathcondition.
      iIntros "%C %Cs HC %Φ %Φs HΦ Hsp %HC".
      destruct (combined_solver_spec _ Cs) as [[w1 [ζ sc1]] Hsolver|Hsolver].
      - rewrite safe_assume_triangular.
        rewrite safe_assume_pathcondition_without_solver.
        iDestruct "HC" as "[_ HC2]".
        iSpecialize ("HC2" $! HC).
        rewrite <-Hsolver.
        iSpecialize ("HΦ" $! _ (acc_trans (acc_triangular ζ) (acc_pathcondition_right w1 sc1))).
        rewrite assuming_trans.
        iDestruct (assuming_sepₚ with "[HΦ Hsp]") as "H".
        { now iSplitL "HΦ". }
        iDestruct (knowing_assuming with "[$HC2 $H]") as "H".
        iApply knowing_pure.
        iApply (knowing_proper with "H").
        iIntros "(#Hsc1 & H & HΦ)".
        iDestruct (@assuming_acc_pathcondition_right w1 with "[$Hsc1 $H]") as "H".
        iSpecialize ("HΦ" with "Hsc1").
        unfold RImpl, RProp; cbn.
        repeat change (@bi_forall (@bi_pred (wpathcondition w1 sc1)) ?A ?P) with (@bi_forall (@bi_pred w1) A P).
        repeat change (@bi_wand (@bi_pred (wpathcondition w1 sc1)) ?P ?Q) with (@bi_wand (@bi_pred w1) P Q).
        repeat change (@repₚ ?T  ?A ?instTA ?t1 (wpathcondition w1 sc1) ?t2) with (@repₚ T A instTA t1 w1 t2).
        iApply ("H" with "[] HΦ").
        now iApply refine_unit.
      - iExFalso.
        iApply Hsolver.
        iDestruct "HC" as "[_ HC2]".
        now iApply "HC2".
    Qed.

    Lemma refine_assert_formula {w} :
      ⊢ ℛ⟦RMsg _ (RFormula -> RPureSpec RUnit)⟧
        CPureSpec.assert_formula (SPureSpec.assert_formula (w := w)).
    Proof.
      unfold RPureSpec, SPureSpec.assert_formula, CPureSpec.assert_formula.
      iIntros "%msg %fml %fmls Hfml".
      iApply refine_assert_pathcondition.
      iApply (proprepₚ_cong (T2 := PathCondition) with "Hfml").
      intros. cbn. now apply bi.emp_sep.
    Qed.

    Lemma refine_assert_formula' {w msg} :
      ⊢ ℛ⟦RFormula -> RPureSpec RUnit⟧
        CPureSpec.assert_formula (SPureSpec.assert_formula (w := w) msg).
    Proof.
      now iApply refine_assert_formula.
    Qed.

    #[export] Instance refine_compat_purespec_assert_formula {w msg} :
      RefineCompat (RFormula -> RPureSpec RUnit) CPureSpec.assert_formula w (SPureSpec.assert_formula (w := w) msg) _ :=
      MkRefineCompat refine_assert_formula'.

    Lemma refine_assume_formula {w} :
      ⊢ ℛ⟦RFormula -> RPureSpec RUnit⟧
        CPureSpec.assume_formula (SPureSpec.assume_formula (w := w)).
    Proof.
      unfold RPureSpec, SPureSpec.assume_formula, CPureSpec.assume_formula.
      iIntros "%fml %fmls Hfml".
      iApply refine_assume_pathcondition.
      iApply (proprepₚ_cong (T2 := PathCondition) with "Hfml").
      intros. cbn. now apply bi.emp_sep.
    Qed.

    #[export] Instance refine_compat_purespec_assume_formula {w} :
      RefineCompat (RFormula -> RPureSpec RUnit) CPureSpec.assume_formula w (SPureSpec.assume_formula (w := w)) _ :=
      MkRefineCompat refine_assume_formula.

    Lemma refine_angelic_binary `{RA : Rel SA CA} {w} :
      ⊢ ℛ⟦RPureSpec RA -> RPureSpec RA -> RPureSpec RA⟧
        CPureSpec.angelic_binary (SPureSpec.angelic_binary (w := w)).
    Proof.
      unfold CPureSpec.angelic_binary, SPureSpec.angelic_binary.
      iIntros (c1 cs1) "#Hc1 %c2 %cs2 #Hc2 %k %ks #Hk".
      iApply refine_symprop_angelic_binary.
      - now iApply "Hc1".
      - now iApply "Hc2".
    Qed.

    #[export] Instance refine_compat_angelic_binary {AT A} `{R : Rel AT A} {w} :
      RefineCompat (RPureSpec R -> RPureSpec R -> RPureSpec R) CPureSpec.angelic_binary w (SPureSpec.angelic_binary (w := w)) _ :=
      MkRefineCompat refine_angelic_binary.

    Lemma refine_demonic_binary `{RA : Rel SA CA} {w} :
      ⊢ ℛ⟦RPureSpec RA -> RPureSpec RA -> RPureSpec RA⟧
        CPureSpec.demonic_binary (SPureSpec.demonic_binary (w := w)).
    Proof.
      unfold CPureSpec.demonic_binary, SPureSpec.demonic_binary. simpl.
      iIntros (c1 cs1) "#Hc1 %c2 %cs2 #Hc2 %k %ks #Hk".
      iApply refine_symprop_demonic_binary.
      - now iApply "Hc1".
      - now iApply "Hc2".
    Qed.

    #[export] Instance refine_compat_demonic_binary {AT A} `{R : Rel AT A} {w} :
      RefineCompat (RPureSpec R -> RPureSpec R -> RPureSpec R) CPureSpec.demonic_binary w (SPureSpec.demonic_binary (w := w)) _ :=
      MkRefineCompat refine_demonic_binary.

    Lemma refine_angelic_list' `{RA : Rel SA CA} {w} :
      ⊢ ℛ⟦RA -> RList RA -> RPureSpec RA⟧
        CPureSpec.angelic_list' (SPureSpec.angelic_list' (w := w)).
    Proof.
      iIntros "%v %sv Hv %vs %svs Hvs".
      iRevert (v sv) "Hv".
      iApply (RList_ind (R := RA) (MkRel (fun vs w svs => ∀ (v : CA) (sv : SA w), ℛ⟦RA⟧ v sv -∗ ℛ⟦RPureSpec RA⟧ (CPureSpec.angelic_list' v vs) (SPureSpec.angelic_list' (w := w) sv svs))%I) w with "[] Hvs"); cbn.
      iSplit.
      - iApply refine_pure.
      - clear. iIntros (v sv vs svs) "Hv Hvs IHvs %v2 %sv2 Hv2".
        iApply (refine_angelic_binary with "[Hv2]").
        + now iApply refine_pure.
        + now iApply "IHvs".
    Qed.

    Lemma refine_angelic_list `{RA : Rel SA CA} {w} :
      ⊢ ℛ⟦RMsg _ (RList RA -> RPureSpec RA)⟧
        CPureSpec.angelic_list (SPureSpec.angelic_list (w := w)).
    Proof.
      iIntros (msg vs svs) "Hvs".
      iApply (RList_ind (R := RA) (MkRel (fun vs w svs => ∀ msg, ℛ⟦RPureSpec RA⟧ (CPureSpec.angelic_list vs) (SPureSpec.angelic_list (w := w) msg svs))%I) w with "[] Hvs"); cbn.
      clear.
      iSplit.
      - now iApply refine_error.
      - iIntros (v svs vs sv) "Hv Hvs _ %msg".
        cbn -[RSat].
        now iApply (refine_angelic_list' with "Hv Hvs").
    Qed.

    Lemma refine_demonic_list' `{RA : Rel SA CA} {w} :
      ⊢ ℛ⟦RA -> RList RA -> RPureSpec RA⟧
        CPureSpec.demonic_list' (SPureSpec.demonic_list' (w := w)).
    Proof.
      iIntros "%v %sv Hv %vs %svs Hvs".
      iRevert (v sv) "Hv".
      iApply (RList_ind (R := RA) (MkRel (fun vs w svs => ∀ (v : CA) (sv : SA w), ℛ⟦RA⟧ v sv -∗ ℛ⟦RPureSpec RA⟧ (CPureSpec.demonic_list' v vs) (SPureSpec.demonic_list' (w := w) sv svs))%I) w with "[] Hvs"); cbn.
      iSplit.
      - iApply refine_pure.
      - clear. iIntros (v sv vs svs) "Hv Hvs IHvs %v2 %sv2 Hv2".
        iApply (refine_demonic_binary with "[Hv2]").
        + now iApply refine_pure.
        + now iApply "IHvs".
    Qed.

    Lemma refine_demonic_list `{RA : Rel SA CA} {w} :
      ⊢ ℛ⟦RList RA -> RPureSpec RA⟧
        CPureSpec.demonic_list (SPureSpec.demonic_list (w := w)).
    Proof.
      iIntros (vs svs) "Hvs".
      iApply (RList_ind (R := RA) (MkRel (fun vs w svs => ℛ⟦RPureSpec RA⟧ (CPureSpec.demonic_list vs) (SPureSpec.demonic_list (w := w) svs))%I) w with "[] Hvs"); cbn.
      clear.
      iSplit.
      - now iApply refine_block.
      - iIntros (v svs vs sv) "Hv Hvs _".
        now iApply (refine_demonic_list' with "Hv Hvs").
    Qed.

    Lemma refine_angelic_finite {F} `{finite.Finite F} {w} :
      ⊢ ℛ⟦RMsg _ (RPureSpec (RConst F))⟧
        (CPureSpec.angelic_finite F) (@SPureSpec.angelic_finite F _ _ w).
    Proof.
      iIntros (msg).
      unfold CPureSpec.angelic_finite, SPureSpec.angelic_finite.
      iApply (refine_angelic_list (RA := RConst F)).
      iStopProof.
      crushPredEntails3.
      induction (finite.enum F); now constructor.
    Qed.

    Lemma refine_demonic_finite {F} `{finite.Finite F} {w} :
      ⊢ ℛ⟦RPureSpec (RConst F)⟧
        (CPureSpec.demonic_finite F) (@SPureSpec.demonic_finite F _ _ w).
    Proof.
      unfold CPureSpec.demonic_finite, SPureSpec.demonic_finite.
      iApply (refine_demonic_list (RA := RConst F)).
      iStopProof.
      crushPredEntails3.
      induction (finite.enum F); now constructor.
    Qed.

    Lemma refine_assertSecLeak {w σ} :
      ⊢ ℛ⟦RMsg _ (RVal σ -> RPureSpec RUnit)⟧
        CPureSpec.assertSecLeak (SPureSpec.assertSecLeak (w := w)).
    Proof.
      unfold CPureSpec.assertSecLeak, SPureSpec.assertSecLeak.
      iIntros (msg rv t) "Rrvt".
      iApply refine_assert_formula.
      by iApply refine_formula_secLeak.
    Qed.

    Lemma refine_assertSecLeak' {w σ msg} :
      ⊢ ℛ⟦RVal σ -> RPureSpec RUnit⟧
        CPureSpec.assertSecLeak (SPureSpec.assertSecLeak (w := w) msg).
    Proof.
      by iApply refine_assertSecLeak.
    Qed.

    #[export] Instance refine_compat_purespec_assertSecLeak' {w σ msg} :
      RefineCompat (RVal σ -> RPureSpec RUnit) CPureSpec.assertSecLeak w (SPureSpec.assertSecLeak (w := w) msg) _ :=
      MkRefineCompat refine_assertSecLeak'.

    (* The symbolic pattern match is conservative: it still asserts [secLeak]
       on the scrutinee and returns a raw payload. It therefore refines the
       sync-only shallow variant structurally (the old proof), which entails
       the canonicalizing [CPureSpec.angelic/demonic_pattern_match]. *)
    Lemma refine_angelic_pattern_match' {N : Set} (n : N -> LVar)
      {σ} (pat : Pattern (N:=N) σ) {w} :
      ⊢ ℛ⟦RMsg _ (RVal σ -> RPureSpec (RMatchResult pat))⟧
        (CPureSpec.angelic_pattern_match pat)
        (SPureSpec.angelic_pattern_match' (w := w) n pat).
    Proof.
      iIntros (msg v t) "#Hv".
      iApply (refine_purespec_mono (c := CPureSpec.angelic_pattern_match_sync pat v)
                (fun Φ H => CPureSpec.angelic_pattern_match_sync_entails H)).
      unfold SPureSpec.angelic_pattern_match'.
      unfold CPureSpec.angelic_pattern_match_sync.
      iApply (refine_bind (RA := RUnit) (RB := RMatchResult _)).
      { now iApply refine_assertSecLeak. }
      iIntros (w0 r0) "!> %ι0 %sι0 Hι0".
      iApply (refine_bind (RA := RConst _) (RB := RMatchResult _)).
      { now iApply refine_angelic_finite. }
      iIntros (w1 r01) "!> %ι1 %sι1 Hι1".
      unfold RConst, RInst; cbn.
      repeat rewrite repₚ_const.
      iDestruct "Hι1" as "<-"; rsolve.
    Qed.
    #[global] Arguments refine_angelic_pattern_match' {N} n {σ} pat.

    Lemma refine_demonic_pattern_match' {N : Set} (n : N -> LVar)
      {σ} (pat : Pattern (N:=N) σ) {w} :
      ⊢ ℛ⟦RVal σ -> RPureSpec (RMatchResult pat)⟧
        (CPureSpec.demonic_pattern_match pat)
        (SPureSpec.demonic_pattern_match' (w := w) n pat).
    Proof.
      iIntros (v t) "#Hv".
      iApply (refine_purespec_mono (c := CPureSpec.demonic_pattern_match_sync pat v)
                (fun Φ H => CPureSpec.demonic_pattern_match_sync_entails H)).
      unfold SPureSpec.demonic_pattern_match'.
      unfold CPureSpec.demonic_pattern_match_sync.
      iApply (refine_bind (RA := RUnit) (RB := RMatchResult _)).
      { now iApply refine_assertSecLeak. }
      iIntros (w0 r0) "!> %ι0 %sι0 Hι0".
      iApply (refine_bind (RA := RConst _) (RB := RMatchResult _)).
      { now iApply refine_demonic_finite. }
      iIntros (w1 r01) "!> %ι1 %sι1 Hι1".
      unfold RConst, RInst; cbn.
      rewrite repₚ_const.
      iDestruct "Hι1" as "<-"; rsolve.
    Qed.
    #[global] Arguments refine_demonic_pattern_match' {N} n {σ} pat.

    Lemma refine_angelic_pattern_match {N : Set} (n : N -> LVar)
      {σ} (pat : Pattern (N:=N) σ) {w} :
      ⊢ ℛ⟦RMsg _ (RVal σ -> RPureSpec (RMatchResult pat))⟧
        (CPureSpec.angelic_pattern_match pat)
        (SPureSpec.angelic_pattern_match (w := w) n pat).
    Proof.
      (* METHOD Y: mirror refine_demonic_pattern_match. Fallback (non-unique)
         cases are closed uniformly; only var/unit/union fast-path. *)
      induction pat; cbn - [RSat]; try (iApply refine_angelic_pattern_match').
      - (* pat_var *)
        iIntros (msg v sv) "#Hv %Φ %sΦ #rΦ HSP".
        rewrite CPureSpec.wp_angelic_pattern_match.
        assert (Hvar : pattern_match_relval (pat_var x) v
                       = Some (existT tt [env].[x∷σ ↦ v])).
        { destruct v as [v1 v2]; reflexivity. }
        rewrite Hvar option.wp_some.
        iApply ("rΦ" with "[Hv] HSP"). rsolve.
      - (* pat_unit *)
        iIntros (msg v sv) "#Hv %Φ %sΦ #rΦ HSP".
        rewrite CPureSpec.wp_angelic_pattern_match.
        destruct v as [v1 v2]; cbn; rewrite option.wp_some;
          iApply ("rΦ" with "[Hv] HSP"); iExists eq_refl; cbn; rsolve.
      - (* pat_union: fast-path when constructor statically known (recurse via H). *)
        iIntros (msg v sv) "#Hv".
        destruct (term_get_union_spec sv) as [[K scr'] Heq|]; subst.
        2: now iApply (refine_angelic_pattern_match' n (pat_union _ _)).
        iIntros (Φ sΦ) "#rΦ".
        iPoseProof (eqₚ_triv (vt2 := term_union U K scr' : STerm (ty.union U) w) Heq)
          as "Heq".
        iDestruct (repₚ_eqₚ (T := STerm (ty.union U)) with "[$Heq $Hv]") as "Hv'".
        iDestruct (repₚ_inversion_union with "Hv'") as "(%t & -> & Hvt)".
        iIntros "HSP".
        rewrite CPureSpec.wp_angelic_pattern_match.
        rewrite pattern_match_relval_union.
        rewrite option.wp_map.
        rewrite <- CPureSpec.wp_angelic_pattern_match.
        iApply (H K $! msg with "Hvt [rΦ] HSP").
        iIntros (w2 ω2) "!> %mr %smr Hmr".
        destruct mr as [pc' δ'], smr as [spc' sδ'].
        iDestruct "Hmr" as "(%e & Hmr)".
        subst spc'.
        rewrite forgetting_unconditionally.
        iApply ("rΦ" with "[Hmr]").
        now iExists eq_refl.
    Qed.
    (* Proof. *)
    (*   induction pat; cbn - [RSat]. *)
    (*   - iIntros (msg v sv) "Hv %Φ %sΦ rΦ HSP".  *)
    (*     rewrite CPureSpec.wp_angelic_pattern_match. *)
    (*     destruct v; cbn. *)
    (*     + rewrite option.wp_some. iApply ("rΦ" with "[Hv] HSP"); rsolve. *)
    (*     + Search option.wp None. *)
    (*   - iIntros (msg v sv) "Hv". *)
    (*     destruct (term_get_val_spec sv); subst. *)
    (*     + iIntros (Φ sΦ) "rΦ HSP". *)
    (*       rewrite CPureSpec.wp_angelic_pattern_match; cbn. *)
    (*       iDestruct (refine_term_val2 with "Hv") as "<-". *)
    (*       iApply ("rΦ" with "[Hv] HSP"); rsolve. *)
    (*     + now iApply (refine_angelic_pattern_match' n pat_bool). *)
    (*   (* - iApply (refine_angelic_pattern_match' n (pat_list σ x y)). *) *)
    (*   - iIntros (msg v sv) "Hv". *)
    (*     destruct (term_get_pair_spec sv) as [[svl svr] Heq|]; subst. *)
    (*     + iIntros (Φ sΦ) "rΦ HSP". *)
    (*       rewrite CPureSpec.wp_angelic_pattern_match. *)
    (*       iApply ("rΦ" with "[Hv] HSP"). *)
    (*       destruct v as (v1 & v2); cbn. *)
    (*       iExists eq_refl; cbn. *)
    (*       iPoseProof (eqₚ_triv (vt2 := term_binop bop.pair svl svr : STerm (ty.prod σ τ) w) Heq) as "Heq". *)
    (*       iDestruct (repₚ_eqₚ (T := STerm (ty.prod σ τ)) with "[$Heq $Hv]") as "Hv12". *)
    (*       iDestruct (repₚ_term_prod with "Hv12") as "(Hv1 & Hv2)". *)
    (*       rsolve. *)
    (*     + now iApply (refine_angelic_pattern_match' n (pat_pair _ _)). *)
    (*   (* - iIntros (msg v sv) "Hv". *) *)
    (*   (*   destruct (term_get_sum_spec sv) as [[svl|svr] Heq|]; subst. *) *)
    (*   (*   + iPoseProof (eqₚ_triv (vt2 := term_inl svl : STerm (ty.sum σ τ) w) Heq) as "Heq". *) *)
    (*   (*     iDestruct (repₚ_eqₚ (T := STerm (ty.sum _ _)) with "[$Heq $Hv]") as "Hv'". *) *)
    (*   (*     iIntros (Φ sΦ) "rΦ HSP". *) *)
    (*   (*     rewrite CPureSpec.wp_angelic_pattern_match. *) *)
    (*   (*     iApply ("rΦ" with "[Hv'] HSP"). *) *)
    (*   (*     iDestruct (repₚ_inversion_term_inl with "Hv'") as "(%vl & -> & Hvl)". *) *)
    (*   (*     rsolve. *) *)
    (*   (*   + iPoseProof (eqₚ_triv (vt2 := term_inr svr : STerm (ty.sum σ τ) w) Heq) as "Heq". *) *)
    (*   (*     iDestruct (repₚ_eqₚ (T := STerm (ty.sum _ _)) with "[$Heq $Hv]") as "Hv'". *) *)
    (*   (*     iIntros (Φ sΦ) "rΦ HSP". *) *)
    (*   (*     rewrite CPureSpec.wp_angelic_pattern_match. *) *)
    (*   (*     iApply ("rΦ" with "[Hv'] HSP"). *) *)
    (*   (*     iDestruct (repₚ_inversion_term_inr with "Hv'") as "(%vr & -> & Hvr)". *) *)
    (*   (*     rsolve. *) *)
    (*   (*   + now iApply (refine_angelic_pattern_match' n (pat_sum _ _ _ _)). *) *)
    (*   - iIntros (msg v sv) "Hv %Φ %sΦ rΦ HSP". *)
    (*     rewrite CPureSpec.wp_angelic_pattern_match. *)
    (*     iApply ("rΦ" with "[Hv] HSP"). *)
    (*     destruct v; rsolve. *)
    (*   (* - iIntros (msg v sv) "Hv". *) *)
    (*   (*   destruct (term_get_val_spec sv); subst. *) *)
    (*   (*   + iIntros (Φ sΦ) "rΦ HSP". *) *)
    (*   (*     rewrite CPureSpec.wp_angelic_pattern_match. *) *)
    (*   (*     iDestruct (refine_term_val2 with "Hv") as "->". *) *)
    (*   (*     iApply ("rΦ" with "[Hv] HSP"); rsolve. *) *)
    (*   (*   + now iApply (refine_angelic_pattern_match' n (pat_enum E)). *) *)
    (*   - iApply (refine_angelic_pattern_match' n (pat_bvec_split _ _ x y)). *)
    (*   - iIntros (msg v sv) "Hv". *)
    (*     destruct (term_get_val_spec sv); subst. *)
    (*     + iIntros (Φ sΦ) "rΦ HSP". *)
    (*       rewrite CPureSpec.wp_angelic_pattern_match. *)
    (*       iDestruct (refine_term_val2 with "Hv") as "->". *)
    (*       iApply ("rΦ" with "[Hv] HSP"); rsolve. *)
    (*     + now iApply (refine_angelic_pattern_match' n (pat_bvec_exhaustive m)). *)
    (*   (* - iApply (refine_angelic_pattern_match' n (pat_tuple p)). *) *)
    (*   (* - iIntros (msg v sv) "Hv". *) *)
    (*   (*   destruct (term_get_record_spec sv) as [svs Heq|]; subst. *) *)
    (*   (*   + iPoseProof (eqₚ_triv (vt2 := term_record R svs : STerm (ty.record R) w) Heq) as "Heq". *) *)
    (*   (*     iDestruct (repₚ_eqₚ (T := STerm (ty.record _)) with "[$Heq $Hv]") as "Hv". *) *)
    (*   (*     iIntros (Φ sΦ) "rΦ HSP". *) *)
    (*   (*     rewrite CPureSpec.wp_angelic_pattern_match. *) *)
    (*   (*     iApply ("rΦ" with "[Hv] HSP"). *) *)
    (*   (*     iDestruct (repₚ_inversion_record with "Hv") as "(%vs & -> & Hvs)". *) *)
    (*   (*     iExists eq_refl. *) *)
    (*   (*     unfold record_pattern_match_val. *) *)
    (*   (*     rewrite recordv_unfold_fold. *) *)
    (*   (*     iApply (repₚ_cong (T1 := fun w => NamedEnv (Term w) _) (T2 := fun w => NamedEnv (Term w) _) with "Hvs"). *) *)
    (*   (*     intros. *) *)
    (*   (*     now rewrite inst_record_pattern_match. *) *)
    (*   (*   + now iApply (refine_angelic_pattern_match' n (pat_record _ _ _)). *) *)
    (*   (* - iIntros (msg v sv) "Hv". *) *)
    (*   (*   destruct (term_get_union_spec sv) as [[K scr'] Heq|]; subst. *) *)
    (*   (*   + iIntros (Φ sΦ) "rΦ". *) *)
    (*   (*     iPoseProof (eqₚ_triv (vt2 := term_union U K scr' : STerm (ty.union U) w) Heq) as "Heq". *) *)
    (*   (*     iDestruct (repₚ_eqₚ (T := STerm (ty.union _)) with "[$Heq $Hv]") as "Hv". *) *)
    (*   (*     iDestruct (repₚ_inversion_union with "Hv") as "(%t & -> & Hv)". *) *)
    (*   (*     iIntros "HSP". *) *)
    (*   (*     rewrite CPureSpec.wp_angelic_pattern_match. *) *)
    (*   (*     cbn -[RSat]. *) *)
    (*   (*     rewrite unionv_unfold_fold. *) *)
    (*   (*     rewrite -(CPureSpec.wp_angelic_pattern_match _ (fun v => Φ (let (pc, δpc) := v in _))). *) *)
    (*   (*     iApply (H with "Hv [rΦ] HSP"). *) *)
    (*   (*     iIntros (w2 ω2) "!> %mr %smr Hmr". *) *)
    (*   (*     destruct mr, smr. *) *)
    (*   (*     iDestruct "Hmr" as "(%e & Hmr)". *) *)
    (*   (*     subst x0. *) *)
    (*   (*     rewrite forgetting_unconditionally. *) *)
    (*   (*     iApply ("rΦ" with "[Hmr]"); rsolve. *) *)
    (*   (*   + now iApply (refine_angelic_pattern_match' n (pat_union _ _)). *) *)
    (* Qed. *)
    #[global] Arguments refine_angelic_pattern_match {N} n {σ} pat.

    Lemma refine_demonic_pattern_match {N : Set} (n : N -> LVar)
      {σ} (pat : Pattern (N:=N) σ) {w} :
      ⊢ ℛ⟦RVal σ -> RPureSpec (RMatchResult pat)⟧
        (CPureSpec.demonic_pattern_match pat)
        (SPureSpec.demonic_pattern_match n pat (w := w)).
    Proof.
      induction pat; cbn - [RSat].
      - (* pat_var: fast-path, always Some (raw payload = the whole scrutinee) *)
        iIntros (v sv) "#Hv %Φ %sΦ #rΦ HSP".
        rewrite CPureSpec.wp_demonic_pattern_match.
        assert (Hvar : pattern_match_relval (pat_var x) v
                       = Some (existT tt [env].[x∷σ ↦ v])).
        { destruct v as [v1 v2]; reflexivity. }
        rewrite Hvar option.wp_some.
        iApply ("rΦ" with "[Hv] HSP"). rsolve.
      - (* pat_bool: fallback *) iApply refine_demonic_pattern_match'.
      - (* pat_list: fallback *) iApply refine_demonic_pattern_match'.
      - (* pat_pair: NON-UNIQUE (a coinciding component contaminates the raw
           payload, NonSyncVal b b vs SyncVal b), so the symbolic side falls back
           to the secLeak variant — no fast-path. *)
        iApply refine_demonic_pattern_match'.
      - (* pat_sum: fallback *) iApply refine_demonic_pattern_match'.
      - (* pat_unit: fast-path, always Some (empty payload) *)
        iIntros (v sv) "#Hv %Φ %sΦ #rΦ HSP".
        rewrite CPureSpec.wp_demonic_pattern_match.
        destruct v as [v1 v2]; cbn; rewrite option.wp_some;
          iApply ("rΦ" with "[Hv] HSP"); rsolve.
      - (* pat_enum: fallback *) iApply refine_demonic_pattern_match'.
      - (* pat_bvec_split: fallback *) iApply refine_demonic_pattern_match'.
      - (* pat_bvec_exhaustive: fallback *) iApply refine_demonic_pattern_match'.
      - (* pat_tuple: fallback *) iApply refine_demonic_pattern_match'.
      - (* pat_record: fallback *) iApply refine_demonic_pattern_match'.
      - (* pat_union: fast-path when constructor statically known (recurse via
           IH H); else fallback. This is the cmovznz4-critical case.
           Skeleton verified up to the CORE admit below. *)
        iIntros (v sv) "#Hv".
        destruct (term_get_union_spec sv) as [[K scr'] Heq|]; subst.
        2: now iApply (refine_demonic_pattern_match' n (pat_union _ _)).
        iIntros (Φ sΦ) "#rΦ".
        iPoseProof (eqₚ_triv (vt2 := term_union U K scr' : STerm (ty.union U) w) Heq)
          as "Heq".
        iDestruct (repₚ_eqₚ (T := STerm (ty.union U)) with "[$Heq $Hv]") as "Hv'".
        iDestruct (repₚ_inversion_union with "Hv'") as "(%t & -> & Hvt)".
        iIntros "HSP".
        rewrite CPureSpec.wp_demonic_pattern_match.
        rewrite pattern_match_relval_union.
        rewrite option.wp_map.
        rewrite <- CPureSpec.wp_demonic_pattern_match.
        (* refolded to demonic_pattern_match (p K) t (fun r => Φ (wrap K r));
           apply the IH H with the wrapped continuation built from rΦ. *)
        iApply (H K with "Hvt [rΦ] HSP").
        iIntros (w2 ω2) "!> %mr %smr Hmr".
        destruct mr as [pc' δ'], smr as [spc' sδ'].
        iDestruct "Hmr" as "(%e & Hmr)".
        subst spc'.
        rewrite forgetting_unconditionally.
        iApply ("rΦ" with "[Hmr]").
        now iExists eq_refl.
    Qed.
    (* Proof. *)
    (*   induction pat; cbn - [RSat]. *)
    (*   - iIntros (v sv) "Hv %Φ %sΦ rΦ HSP".  *)
    (*     rewrite CPureSpec.wp_demonic_pattern_match. *)
    (*     iApply ("rΦ" with "[Hv] HSP"). *)
    (*     rsolve. *)
    (*   - iIntros (v sv) "Hv". *)
    (*     destruct (term_get_val_spec sv); subst. *)
    (*     + iIntros (Φ sΦ) "rΦ HSP". *)
    (*       rewrite CPureSpec.wp_demonic_pattern_match; cbn. *)
    (*       iApply ("rΦ" with "[Hv] HSP"). *)
    (*       iDestruct (refine_term_val2 with "Hv") as "->"; rsolve. *)
    (*     + now iApply (refine_demonic_pattern_match' n pat_bool). *)
    (*   (* - iApply (refine_demonic_pattern_match' n (pat_list σ x y)). *) *)
    (*   - iIntros (v sv) "Hv". *)
    (*     destruct (term_get_pair_spec sv) as [[svl svr] Heq|]; subst. *)
    (*     + iIntros (Φ sΦ) "rΦ HSP". *)
    (*       rewrite CPureSpec.wp_demonic_pattern_match. *)
    (*       iApply ("rΦ" with "[Hv] HSP"). *)
    (*       destruct v as (v1 & v2); cbn. *)
    (*       iExists eq_refl; cbn. *)
    (*       iPoseProof (eqₚ_triv (vt2 := term_binop bop.pair svl svr : STerm (ty.prod σ τ) w) Heq) as "Heq". *)
    (*       iDestruct (repₚ_eqₚ (T := STerm (ty.prod σ τ)) with "[$Heq $Hv]") as "Hv12". *)
    (*       iDestruct (repₚ_term_prod with "Hv12") as "(Hv1 & Hv2)". *)
    (*       rsolve. *)
    (*     + now iApply (refine_demonic_pattern_match' n (pat_pair _ _)). *)
    (*   (* - iIntros (v sv) "Hv". *) *)
    (*   (*   destruct (term_get_sum_spec sv) as [[svl|svr] Heq|]; subst. *) *)
    (*   (*   + iPoseProof (eqₚ_triv (vt2 := term_inl svl : STerm (ty.sum σ τ) w) Heq) as "Heq". *) *)
    (*   (*     iDestruct (repₚ_eqₚ (T := STerm (ty.sum _ _)) with "[$Heq $Hv]") as "Hv'". *) *)
    (*   (*     iIntros (Φ sΦ) "rΦ HSP". *) *)
    (*   (*     rewrite CPureSpec.wp_demonic_pattern_match. *) *)
    (*   (*     iApply ("rΦ" with "[Hv'] HSP"). *) *)
    (*   (*     iDestruct (repₚ_inversion_term_inl with "Hv'") as "(%vl & -> & Hvl)". *) *)
    (*   (*     rsolve. *) *)
    (*   (*   + iPoseProof (eqₚ_triv (vt2 := term_inr svr : STerm (ty.sum σ τ) w) Heq) as "Heq". *) *)
    (*   (*     iDestruct (repₚ_eqₚ (T := STerm (ty.sum _ _)) with "[$Heq $Hv]") as "Hv'". *) *)
    (*   (*     iIntros (Φ sΦ) "rΦ HSP". *) *)
    (*   (*     rewrite CPureSpec.wp_demonic_pattern_match. *) *)
    (*   (*     iApply ("rΦ" with "[Hv'] HSP"). *) *)
    (*   (*     iDestruct (repₚ_inversion_term_inr with "Hv'") as "(%vr & -> & Hvr)". *) *)
    (*   (*     rsolve. *) *)
    (*   (*   + now iApply (refine_demonic_pattern_match' n (pat_sum _ _ _ _)). *) *)
    (*   - iIntros (v sv) "Hv %Φ %sΦ rΦ HSP". *)
    (*     rewrite CPureSpec.wp_demonic_pattern_match. *)
    (*     iApply ("rΦ" with "[Hv] HSP"). *)
    (*     destruct v. *)
    (*     iExists eq_refl. *)
    (*     iApply (repₚ_triv (T := fun w => NamedEnv (Term w) _)). *)
    (*     now intros. *)
    (*   (* - iIntros (v sv) "Hv". *) *)
    (*   (*   destruct (term_get_val_spec sv); subst. *) *)
    (*   (*   + iIntros (Φ sΦ) "rΦ HSP". *) *)
    (*   (*     rewrite CPureSpec.wp_demonic_pattern_match. *) *)
    (*   (*     iApply ("rΦ" with "[Hv] HSP"). *) *)
    (*   (*     iDestruct (refine_term_val2 with "Hv") as "->". *) *)
    (*   (*     rsolve. *) *)
    (*   (*   + now iApply (refine_demonic_pattern_match' n (pat_enum E)). *) *)
    (*   - iApply (refine_demonic_pattern_match' n (pat_bvec_split _ _ x y)). *)
    (*   - iIntros (v sv) "Hv". *)
    (*     destruct (term_get_val_spec sv); subst. *)
    (*     + iIntros (Φ sΦ) "rΦ HSP". *)
    (*       rewrite CPureSpec.wp_demonic_pattern_match. *)
    (*       iApply ("rΦ" with "[Hv] HSP"). *)
    (*       iDestruct (refine_term_val2 with "Hv") as "->". *)
    (*       rsolve. *)
    (*     + now iApply (refine_demonic_pattern_match' n (pat_bvec_exhaustive m)). *)
    (*   (* - iApply (refine_demonic_pattern_match' n (pat_tuple p)). *) *)
    (*   (* - iIntros (v sv) "Hv". *) *)
    (*   (*   destruct (term_get_record_spec sv) as [svs Heq|]; subst. *) *)
    (*   (*   + iPoseProof (eqₚ_triv (vt2 := term_record R svs : STerm (ty.record R) w) Heq) as "Heq". *) *)
    (*   (*     iDestruct (repₚ_eqₚ (T := STerm (ty.record _)) with "[$Heq $Hv]") as "Hv". *) *)
    (*   (*     iIntros (Φ sΦ) "rΦ HSP". *) *)
    (*   (*     rewrite CPureSpec.wp_demonic_pattern_match. *) *)
    (*   (*     iApply ("rΦ" with "[Hv] HSP"). *) *)
    (*   (*     iDestruct (repₚ_inversion_record with "Hv") as "(%vs & -> & Hvs)". *) *)
    (*   (*     iExists eq_refl. *) *)
    (*   (*     unfold record_pattern_match_val. *) *)
    (*   (*     rewrite recordv_unfold_fold. *) *)
    (*   (*     iApply (repₚ_cong (T1 := fun w => NamedEnv (Term w) _) (T2 := fun w => NamedEnv (Term w) _) with "Hvs"). *) *)
    (*   (*     intros. *) *)
    (*   (*     now rewrite inst_record_pattern_match. *) *)
    (*   (*   + now iApply (refine_demonic_pattern_match' n (pat_record _ _ _)). *) *)
    (*   (* - iIntros (v sv) "Hv". *) *)
    (*   (*   destruct (term_get_union_spec sv) as [[K scr'] Heq|]; subst. *) *)
    (*   (*   + iIntros (Φ sΦ) "rΦ". *) *)
    (*   (*     iPoseProof (eqₚ_triv (vt2 := term_union U K scr' : STerm (ty.union U) w) Heq) as "Heq". *) *)
    (*   (*     iDestruct (repₚ_eqₚ (T := STerm (ty.union _)) with "[$Heq $Hv]") as "Hv". *) *)
    (*   (*     iDestruct (repₚ_inversion_union with "Hv") as "(%t & -> & Hv)". *) *)
    (*   (*     iIntros "HSP". *) *)
    (*   (*     rewrite CPureSpec.wp_demonic_pattern_match. *) *)
    (*   (*     cbn -[RSat]. *) *)
    (*   (*     rewrite unionv_unfold_fold. *) *)
    (*   (*     rewrite -(CPureSpec.wp_demonic_pattern_match _ (fun v => Φ (let (pc, δpc) := v in _))). *) *)
    (*   (*     iApply (H with "Hv [rΦ] HSP"). *) *)
    (*   (*     iIntros (w2 ω2) "!> %mr %smr Hmr". *) *)
    (*   (*     destruct mr, smr. *) *)
    (*   (*     iDestruct "Hmr" as "(%e & Hmr)". *) *)
    (*   (*     subst x0. *) *)
    (*   (*     rewrite forgetting_unconditionally. *) *)
    (*   (*     iApply ("rΦ" with "[Hmr]"). *) *)
    (*   (*     now iExists eq_refl. *) *)
    (*   (*   + now iApply (refine_demonic_pattern_match' n (pat_union _ _)). *) *)
    (* Qed. *)
    #[global] Arguments refine_demonic_pattern_match {N} n {σ} pat {w}.

    #[export] Instance refine_compat_demonic_pattern_match {N : Set} (n : N -> LVar)
      {σ} (pat : Pattern (N:=N) σ) {w} :
      RefineCompat (RVal σ -> RPureSpec (RMatchResult pat)) (CPureSpec.demonic_pattern_match pat) w (SPureSpec.demonic_pattern_match n pat (w := w)) emp :=
      MkRefineCompat (refine_demonic_pattern_match _ _).

    (* Produce's concrete pattern match blocks on a branch-disagreeing
       scrutinee (CPureSpec.demonic_pattern_match_blk); it is weaker than
       the failing one, so the same symbolic match refines it. *)
    Lemma refine_demonic_pattern_match_blk {N : Set} (n : N -> LVar)
      {σ} (pat : Pattern (N:=N) σ) {w} :
      ⊢ ℛ⟦RVal σ -> RPureSpec (RMatchResult pat)⟧
        (CPureSpec.demonic_pattern_match_blk pat)
        (SPureSpec.demonic_pattern_match n pat (w := w)).
    Proof.
      iIntros (v t) "#Hv".
      iApply (refine_purespec_mono (c := CPureSpec.demonic_pattern_match pat v)
                (fun Φ H => @CPureSpec.demonic_pattern_match_blk_entails _ _ pat v Φ H)).
      now iApply refine_demonic_pattern_match.
    Qed.
    #[global] Arguments refine_demonic_pattern_match_blk {N} n {σ} pat {w}.

    #[export] Instance refine_compat_demonic_pattern_match_blk {N : Set} (n : N -> LVar)
      {σ} (pat : Pattern (N:=N) σ) {w} :
      RefineCompat (RVal σ -> RPureSpec (RMatchResult pat)) (CPureSpec.demonic_pattern_match_blk pat) w (SPureSpec.demonic_pattern_match n pat (w := w)) emp :=
      MkRefineCompat (refine_demonic_pattern_match_blk _ _).

    (* Lemma refine_new_pattern_match_regular {N : Set} n σ (pat : Pattern (N:=N) σ) {w} : *)
    (*   ⊢ ℛ⟦RVal σ -> RPureSpec (RMatchResult pat)⟧ *)
    (*     (CPureSpec.new_pattern_match pat) *)
    (*     (SPureSpec.new_pattern_match_regular (w := w) n pat). *)
    (* Proof. *)
    (*   unfold SPureSpec.new_pattern_match_regular. *)
    (*   iIntros (v sv) "rv %post %spost rpost Hsp". *)
    (*   unfold CPureSpec.new_pattern_match. *)
    (*   rewrite <- (pattern_match_val_freshen n pat (Σ := w)). *)
    (*   iPoseProof (refine_pattern_match (p := freshen_pattern n w pat) with "rv") as "Hpm". *)
    (*   destruct pattern_match_val as [pc vs]. cbn - [acc_trans RSat]. *)
    (*   unfold CPureSpec.pure; cbn -[RSat]. *)
    (*   iSpecialize ("Hsp" $! pc). *)
    (*   iSpecialize ("rpost" $! _ (acc_match_right pc)). *)
    (*   iDestruct (knowing_assuming with "[$Hpm $Hsp]") as "H". *)
    (*   iDestruct (knowing_assuming with "[$H $rpost]") as "H". *)
    (*   iApply (knowing_pure (acc_match_right pc)). *)
    (*   iApply (knowing_proper (ω := acc_match_right pc) _ _ with "H"). *)
    (*   iIntros "[[Hargs Hsp] rpost]". *)
    (*   iApply ("rpost" with "[Hargs] Hsp"). *)
    (*   iExists eq_refl. *)
    (*   now iApply (refine_unfreshen_patterncaseenv with "Hargs"). *)
    (* Qed. *)

    (* Lemma refine_pattern_match_var {N : Set} n {x σ} (pat : Pattern (N:=N) σ) {w} : *)
    (*   ⊢ ℛ⟦RIn (x∷σ) -> RPureSpec (RMatchResult pat)⟧ *)
    (*     (CPureSpec.new_pattern_match pat) *)
    (*     (SPureSpec.new_pattern_match_var (w := w) n pat). *)
    (* Proof. *)
    (*   iIntros "%v %sv Hv %post %spost Hpost". *)
    (*   unfold SPureSpec.new_pattern_match_var, CPureSpec.new_pattern_match, CPureSpec.pure. *)
    (*   iIntros "Hsp". *)
    (*   iPoseProof (refine_pattern_match_var (p := freshen_pattern n w pat) with "Hv") as "Hpm". *)
    (*   rewrite <- (pattern_match_val_freshen n pat (Σ := w)). *)
    (*   destruct pattern_match_val as [pc vs]. cbn - [acc_trans RSat]. *)
    (*   iSpecialize ("Hsp" $! pc). *)
    (*   iSpecialize ("Hpost" $! _ (acc_matchvar_right pc)). *)
    (*   iDestruct (knowing_assuming with "[$Hpm $Hsp]") as "H". *)
    (*   iDestruct (knowing_assuming with "[$H $Hpost]") as "H". *)
    (*   iApply (knowing_pure (acc_matchvar_right pc)). *)
    (*   iApply (knowing_proper (ω := acc_matchvar_right pc) _ _ with "H"). *)
    (*   iIntros "[[Hargs Hsp] Hpost]". *)
    (*   iApply ("Hpost" with "[Hargs] Hsp"). *)
    (*   iExists eq_refl; cbn. *)
    (*   now iApply (refine_unfreshen_patterncaseenv with "Hargs"). *)
    (* Qed. *)

    (* Lemma refine_new_pattern_match' {N : Set} n σ (pat : Pattern (N:=N) σ) {w} : *)
    (*   ⊢ ℛ⟦RVal σ -> RPureSpec (RMatchResult pat)⟧ *)
    (*     (CPureSpec.new_pattern_match pat) *)
    (*     (SPureSpec.new_pattern_match' (w := w) n pat). *)
    (* Proof. *)
    (*   unfold SPureSpec.new_pattern_match'. *)
    (*   iIntros "%v %sv rv". *)
    (*   destruct sv. *)
    (*   now iApply refine_pattern_match_var. *)
    (*   all: now iApply refine_new_pattern_match_regular. *)
    (* Qed. *)

    (* Lemma refine_new_pattern_match {N : Set} n σ (pat : Pattern (N:=N) σ) {w} : *)
    (*   ⊢ ℛ⟦RVal σ -> RPureSpec (RMatchResult pat)⟧ *)
    (*     (CPureSpec.new_pattern_match pat) *)
    (*     (SPureSpec.new_pattern_match (w := w) n pat). *)
    (* Proof. *)
    (*   induction pat; iIntros "%v %sv Hv"; *)
    (*     cbn [SPureSpec.new_pattern_match]; *)
    (*     rsolve. *)
    (*   - cbn; rsolve. *)
    (*   - destruct (term_get_val_spec sv) as [cv ?|]; cbn. *)
    (*     + subst. iDestruct (refine_term_val2  with "Hv") as "<-"; cbn. *)
    (*       rsolve. *)
    (*     + iApply (refine_new_pattern_match' with "Hv"). *)
    (*   (* - now iApply (refine_new_pattern_match' with "Hv"). *) *)
    (*   - destruct (term_get_pair_spec sv) as [[? ?] eq|]. *)
    (*     + iApply (refine_pure (RA := RMatchResult _) with "[Hv]"). *)
    (*       destruct v as [v1 v2]. *)
    (*       iPoseProof (eqₚ_triv (vt2 := term_binop bop.pair t t0) eq) as "Heq". *)
    (*       iDestruct (RVal_eqₚ with "[$Hv $Heq]") as "Hv". *)
    (*       iDestruct (RVal_pair with "Hv") as "[Hv1 Hv2]". *)
    (*       rsolve. *)
    (*     + now iApply (refine_new_pattern_match' with "Hv"). *)
    (*   (* - destruct (term_get_sum_spec sv) as [[] eq|]. *) *)
    (*   (*   + iDestruct (RVal_eqₚ with "[$Hv]") as "Hv". *) *)
    (*   (*     { iApply (eqₚ_triv (vt2 := term_inl t) eq). } *) *)
    (*   (*     iDestruct (RVal_invert_inl with "Hv") as "[%vl [-> Hv]]". *) *)
    (*   (*     cbn; rsolve. *) *)
    (*   (*   + iDestruct (RVal_eqₚ with "[$Hv]") as "Hv". *) *)
    (*   (*     { iApply (eqₚ_triv (vt2 := term_inr t) eq). } *) *)
    (*   (*     iDestruct (RVal_invert_inr with "Hv") as "[%vl [-> Hv]]". *) *)
    (*   (*     cbn; rsolve. *) *)
    (*   (*   + now iApply (refine_new_pattern_match' with "Hv"). *) *)
    (*   - cbn; rsolve. *)
    (*   (* - destruct (term_get_val_spec sv) as [? ->|]. *) *)
    (*   (*   + iDestruct (refine_term_val2 with "Hv") as "->". *) *)
    (*   (*     cbn; rsolve. *) *)
    (*   (*   + now iApply (refine_new_pattern_match' with "Hv"). *) *)
    (*   - now iApply (refine_new_pattern_match'). *)
    (*   - destruct (term_get_val_spec sv) as [? ->|]. *)
    (*     + iDestruct (refine_term_val2 with "Hv") as "->". *)
    (*       cbn; rsolve. *)
    (*     + now iApply (refine_new_pattern_match' with "Hv"). *)
    (*   (* - destruct (term_get_tuple_spec sv) as [? eq|]. *) *)
    (*   (*   + iDestruct (RVal_eqₚ with "[$Hv]") as "Hv". *) *)
    (*   (*     { iApply (eqₚ_triv (vt2 := term_tuple a) eq).  } *) *)
    (*   (*     cbn; rsolve. *) *)
    (*   (*     iApply refine_tuple_pattern_match_env. *) *)
    (*   (*     now iApply RVal_tuple. *) *)
    (*   (*   + now iApply refine_new_pattern_match'. *) *)
    (*   (* - destruct (term_get_record_spec sv) as [? eq|]. *) *)
    (*   (*   + iDestruct (RVal_eqₚ with "[$Hv]") as "Hv". *) *)
    (*   (*     { iApply (eqₚ_triv (vt2 := term_record R a) eq).  } *) *)
    (*   (*     cbn; rsolve. *) *)
    (*   (*     unfold record_pattern_match_val. *) *)
    (*   (*     rewrite <-refine_record_pattern_match_env. *) *)
    (*   (*     now rewrite RVal_record recordv_fold_unfold. *) *)
    (*   (*   + now iApply refine_new_pattern_match'. *) *)
    (*   (* - destruct (term_get_union_spec sv) as [[K tf] Heq|]. *) *)
    (*   (*   + iIntros (post spost) "rpost"; cbn. *) *)
    (*   (*     iPoseProof (RVal_eqₚ with "[$Hv]") as "Hv". *) *)
    (*   (*     { iApply (eqₚ_triv (vt2 := term_union U K tf) Heq). } *) *)
    (*   (*     rewrite <-(unionv_fold_unfold U v). *) *)
    (*   (*     destruct (unionv_unfold U v) as [K' vf]. *) *)
    (*   (*     iDestruct (RVal_union_invertK with "Hv") as "->". *) *)
    (*   (*     rewrite RVal_union. *) *)
    (*   (*     iPoseProof (H K with "Hv") as "H". *) *)
    (*   (*     unfold CPureSpec.new_pattern_match; cbn. *) *)
    (*   (*     rewrite unionv_unfold_fold; cbn. *) *)
    (*   (*     destruct (pattern_match_val (p K) vf) as [pc δpc] eqn:?. *) *)
    (*   (*     iApply ("H" $! (fun '(existT pc δpc) => post (existT (existT K pc) δpc)) with "[rpost]"). *) *)
    (*   (*     clear. *) *)
    (*   (*     iIntros (w2 ω2) "!> %mr %smr Hmr". *) *)
    (*   (*     destruct mr as [pc' δargs]. *) *)
    (*   (*     destruct smr as [spc' sδargs]. *) *)
    (*   (*     iDestruct "Hmr" as "[%eq H2]"; subst; cbn. *) *)
    (*   (*     rewrite forgetting_unconditionally. *) *)
    (*   (*     iApply "rpost". *) *)
    (*   (*     now iExists eq_refl. *) *)
    (*   (*   + now iApply refine_new_pattern_match'. *) *)
    (* Qed. *)

    Lemma refine_debug `{RA : Rel SA CA} {w} :
      ⊢ ℛ⟦RMsg _ (RPureSpec RA -> RPureSpec RA)⟧
        CPureSpec.debug (SPureSpec.debug (w := w)).
    Proof.
      iIntros (msg m ms) "Hm %k %ks Hk HSP".
      iApply ("Hm" with "Hk [HSP]").
      now iApply elim_debugPred.
    Qed.

    #[export] Instance refine_compat_debug `{R : Rel AT A} {w0 : World} {f} {mc ms} :
      RefineCompat (RPureSpec R) (CPureSpec.debug mc) w0 (@SPureSpec.debug AT w0 f ms) (ℛ⟦RPureSpec R⟧ mc ms).
    Proof. constructor. iApply refine_debug. Qed.

    Lemma refine_assert_eq_nenv {N : Set} {w} :
      ⊢ ℛ⟦∀ᵣ Δ : NCtx N Ty, RMsg _ (RNEnv _ Δ -> RNEnv _ Δ -> RPureSpec RUnit)⟧
        CPureSpec.assert_eq_nenv (SPureSpec.assert_eq_nenv (w := w)).
    Proof.
      iIntros (Δ msg E1 Es1) "HE1 %E2 %Es2 HE2".
      iInduction Es1 as [|Es1] "IHEs1";
        env.destroy Es2; env.destroy E1; env.destroy E2; cbn -[RSat].
      - now iApply (refine_pure (RA := RUnit)).
      - iDestruct (repₚ_invert_snoc with "HE1") as "(HE1 & Hv0db)".
        iDestruct (repₚ_invert_snoc with "HE2") as "(HE2 & Hv1v)".
        iSpecialize ("IHEs1" with "HE1 HE2").
        iApply (refine_bind (RA := RUnit) (RB := RUnit) with "IHEs1"); rsolve.
        iApply refine_formula_persist.
        iModIntro; rsolve.
    Qed.

    #[export] Instance refine_compat_assert_eq_nenv {N : Set} {w} {Δ : NCtx N Ty} {msg} :
      RefineCompat (RNEnv _ Δ -> RNEnv _ Δ -> RPureSpec RUnit) (CPureSpec.assert_eq_nenv (Δ := Δ)) w (SPureSpec.assert_eq_nenv (w := w) msg) emp.
    Proof. constructor. iIntros. iApply refine_assert_eq_nenv. Qed.

    Lemma refine_assert_eq_env {w} :
      ⊢ ℛ⟦∀ᵣ Δ, RMsg _ (REnv Δ -> REnv Δ -> RPureSpec RUnit)⟧
        CPureSpec.assert_eq_env (SPureSpec.assert_eq_env (w := w)).
    Proof.
      iIntros (Δ msg E1 Es1) "HE1 %E2 %Es2 HE2".
      iInduction Es1 as [] "IHE"; env.destroy E1; env.destroy E2; env.destroy Es2; cbn - [RSat].
      - now iApply (refine_pure (RA := RUnit)).
      - iDestruct (repₚ_invert_snoc with "HE1") as "(HE1 & Hvdb)".
        iDestruct (repₚ_invert_snoc with "HE2") as "(HE2 & Hv0v1)".
        iSpecialize ("IHE" with "HE1 HE2").
        iApply (refine_bind (RA := RUnit) (RB := RUnit) with "IHE"); rsolve.
        iApply refine_formula_persist.
        iModIntro.
        rsolve.
    Qed.
    
    Lemma RChunk_ind (P : Rel Chunk SCChunk) {w : World} :
      (∀ p args sargs, ℛ⟦ REnv (𝑯_Ty p) ⟧ args sargs -∗ ℛ⟦ P ⟧ (chunk_user p args) (chunk_user p sargs)) ∗
        (∀ σ r v sv, ℛ⟦ RVal σ ⟧ v sv -∗ ℛ⟦ P ⟧ (chunk_ptsreg r v) (chunk_ptsreg r sv)) ∗
        (∀ c1 sc1 c2 sc2, ℛ⟦ RChunk ⟧ c1 sc1 -∗ ℛ⟦ RChunk ⟧ c2 sc2 -∗ ℛ⟦ P ⟧ c1 sc1 -∗ ℛ⟦ P ⟧ c2 sc2 -∗ ℛ⟦ P ⟧ (chunk_conj c1 c2) (chunk_conj sc1 sc2)) ∗
        (∀ c1 sc1 c2 sc2, ℛ⟦ RChunk ⟧ c1 sc1 -∗ ℛ⟦ RChunk ⟧ c2 sc2 -∗ ℛ⟦ P ⟧ c1 sc1 -∗ ℛ⟦ P ⟧ c2 sc2 -∗ ℛ⟦ P ⟧ (chunk_wand c1 c2) (chunk_wand sc1 sc2))
        ⊢
        ∀ c (sc : Chunk w), ℛ⟦ RChunk ⟧ c sc → ℛ⟦ P ⟧ c sc.
    Proof.
      constructor. intros ι Hpc (Huser &Hptsreg & Hconj & Hwand) c sc Hsc.
      revert c Hsc; induction sc; intros c Hsc; inversion Hsc.
      - now eapply Huser.
      - now eapply Hptsreg.
      - eapply Hconj; try now cbn.
        + now eapply IHsc1.
        + now eapply IHsc2.
      - eapply Hwand; try now cbn.
        + now eapply IHsc1.
        + now eapply IHsc2.
    Qed.

    Lemma RChunk_case (P : Rel Chunk SCChunk) {w : World} :
      (∀ p args sargs, ℛ⟦ REnv (𝑯_Ty p) ⟧ args sargs -∗ ℛ⟦ P ⟧ (chunk_user p args) (chunk_user p sargs)) ∗
        (∀ σ r v sv, ℛ⟦ RVal σ ⟧ v sv -∗ ℛ⟦ P ⟧ (chunk_ptsreg r v) (chunk_ptsreg r sv)) ∗
        (∀ c1 sc1 c2 sc2, ℛ⟦ RChunk ⟧ c1 sc1 -∗ ℛ⟦ RChunk ⟧ c2 sc2 -∗ ℛ⟦ P ⟧ (chunk_conj c1 c2) (chunk_conj sc1 sc2)) ∗
        (∀ c1 sc1 c2 sc2, ℛ⟦ RChunk ⟧ c1 sc1 -∗ ℛ⟦ RChunk ⟧ c2 sc2 -∗ ℛ⟦ P ⟧ (chunk_wand c1 c2) (chunk_wand sc1 sc2))
        ⊢
        ∀ c (sc : Chunk w), ℛ⟦ RChunk ⟧ c sc → ℛ⟦ P ⟧ c sc.
    Proof.
      iIntros "(Huser & Hptsreg & Hconj & Hwand) %c %sc #Hsc".
      iApply (RChunk_ind P with "[Huser Hptsreg Hconj Hwand] Hsc").
      iSplitL "Huser". { iExact "Huser". }
      iSplitL "Hptsreg". { iExact "Hptsreg". }
      iSplitL "Hconj".
      - iIntros (c1 sc1 c2 sc2) "Hc1 Hc2 _ _". 
        now iApply ("Hconj" with "Hc1 Hc2").
      - iIntros (c1 sc1 c2 sc2) "Hc1 Hc2 _ _". 
        now iApply ("Hwand" with "Hc1 Hc2").
    Qed.

    Lemma refine_assert_eq_chunk {w} :
      ⊢ ℛ⟦RMsg _ (RChunk -> RChunk -> □ᵣ(RPureSpec RUnit))⟧
        CPureSpec.assert_eq_chunk (SPureSpec.assert_eq_chunk (w := w)).
    Proof.
      iIntros (msg c1 sc1) "Hc1".
      iApply (RChunk_ind (MkRel (fun c w sc => ∀ (msg : AMessage w), ℛ⟦RChunk -> □ᵣ (RPureSpec RUnit)⟧ (CPureSpec.assert_eq_chunk c) (SPureSpec.assert_eq_chunk (w := w) msg sc))%I) with "[] Hc1").
      clear.
      repeat iSplit.
      - iIntros (p args sargs) "Hargs %msg %c2 %sc2 Hc2".
        iApply (RChunk_case (MkRel (fun c2 w sc2 => ∀ msg p args sargs, ℛ⟦REnv (𝑯_Ty p)⟧ args sargs -∗ ℛ⟦□ᵣ (RPureSpec RUnit)⟧ (CPureSpec.assert_eq_chunk (chunk_user p args) c2) (SPureSpec.assert_eq_chunk msg (chunk_user p sargs) sc2))%I) with "[] Hc2 Hargs").
        clear.
        repeat iSplit.
        + iIntros (p args sargs) "Hargs %msg %p2 %args2 %sargs2 Hargs2 %w1 %ω1 !>".
          cbn -[RSat].
          destruct (eq_dec p2 p); last by iApply (refine_error (RA := RUnit)).
          subst; unfold REnv, RInst; cbn.
          rewrite <- !forgetting_repₚ.
          now iApply (refine_assert_eq_env with "Hargs2 Hargs").
        + iIntros (σ r v sv) "Hv %msg %p %args %sargs Hargs %w1 %ω1 !>"; rsolve.
        + iIntros (c1 sc1 c2 sc2) "_ _ %msg %p %args %sargs Hargs %w1 %ω1 !>"; rsolve.
        + iIntros (c1 sc1 c2 sc2) "_ _ %msg %p %args %sargs Hargs %w1 %ω1 !>"; rsolve.
      - iIntros (σ r v sv) "Hv %msg %c2 %sc2 Hc2".
        iApply (RChunk_case (MkRel (fun c2 w sc2 => ∀ msg σ r v sv, ℛ⟦RVal σ⟧ v sv -∗ ℛ⟦□ᵣ (RPureSpec RUnit)⟧ (CPureSpec.assert_eq_chunk (chunk_ptsreg r v) c2) (SPureSpec.assert_eq_chunk msg (chunk_ptsreg r sv) sc2))%I) with "[] Hc2 Hv").
        clear.
        repeat iSplit.
        + iIntros (p args sargs) "Hargs %msg %σ %r %v %sv Hv %w1 %ω1 !>".
          iApply (refine_error (RA := RUnit)).
        + iIntros (σ2 r2 v2 sv2) "Hv2 %msg %σ %r %v %sv Hv %w1 %ω1 !>".
          cbn -[RSat].
          destruct (eq_dec_het r r2); last rsolve.
          dependent elimination e; cbn -[RSat].
          iApply refine_assert_formula; rsolve.
        + iIntros (c1 sc1 c2 sc2) "Hc1 Hc2 %msg %σ %r %v %sv Hv %w1 %ω1 !>"; rsolve.
        + iIntros (c1 sc1 c2 sc2) "Hc1 Hc2 %msg %σ %r %v %sv Hv %w1 %ω1 !>"; rsolve.
      - iIntros (c1 sc1 c2 sc2) "Hc1 Hc2 IHc1 IHc2 %msg %c3 %sc3 Hc3".
        iApply (RChunk_case (MkRel (fun c3 w sc3 => ∀ msg c1 sc1 c2 sc2,
                                        ℛ⟦RChunk⟧ c1 sc1 -∗
                                                            ℛ⟦RChunk -> □ᵣ (RPureSpec RUnit)⟧ (CPureSpec.assert_eq_chunk c1) (SPureSpec.assert_eq_chunk msg sc1) -∗
                                                                                                                                                                    ℛ⟦RChunk⟧ c2 sc2 -∗
                                                                                                                                                                                        ℛ⟦RChunk -> □ᵣ (RPureSpec RUnit)⟧ (CPureSpec.assert_eq_chunk c2) (SPureSpec.assert_eq_chunk msg sc2) -∗
                                                                                                                                                                                                                                                                                                ℛ⟦□ᵣ (RPureSpec RUnit)⟧ (CPureSpec.assert_eq_chunk (chunk_conj c1 c2) c3) (SPureSpec.assert_eq_chunk msg (chunk_conj sc1 sc2) sc3))%I) with "[] Hc3 Hc1 IHc1 Hc2 IHc2").
        clear. repeat iSplitL.
        + iIntros (p args sargs) "Hargs %msg %c1 %sc1 %c2 %sc2 Hc1 IHc1 Hc2 IHc2 %w1 %ω1 !>"; rsolve.
        + iIntros (σ r v sv) "Hv %msg %c1 %sc1 %c2 %sc2 Hc1 IHc1 Hc2 IHc2 %w1 %ω1 !>"; rsolve.
        + iIntros (c3 sc3 c4 sc4) "Hc3 Hc4 %msg %c1 %sc1 %c2 %sc2 Hc1 IHc1 Hc2 IHc2 %w1 %ω1 !>".
          iApply (refine_bind (RA := RUnit) (RB := RUnit) with "[Hc1 IHc1 Hc3] [Hc2 IHc2 Hc4]").
          * iSpecialize ("IHc1" with "Hc3").
            now rewrite forgetting_unconditionally_drastic.
          * iIntros (w2 ω2) "!> %u %su _".
            iSpecialize ("IHc2" with "Hc4").
            now rewrite forgetting_unconditionally_drastic.
        + iIntros (c3 sc3 c4 sc4) "Hc3 Hc4 %msg %c1 %sc1 %c2 %sc2 Hc1 IHc1 Hc2 IHc2 %w1 %ω1 !>"; rsolve.
      - iIntros (c1 sc1 c2 sc2) "Hc1 Hc2 IHc1 IHc2 %msg %c3 %sc3 Hc3".
        iApply (RChunk_case (MkRel (fun c3 w sc3 => ∀ msg c1 sc1 c2 sc2,
                                        ℛ⟦RChunk⟧ c1 sc1 -∗
                                                            ℛ⟦RChunk -> □ᵣ (RPureSpec RUnit)⟧ (CPureSpec.assert_eq_chunk c1) (SPureSpec.assert_eq_chunk msg sc1) -∗
                                                                                                                                                                    ℛ⟦RChunk⟧ c2 sc2 -∗
                                                                                                                                                                                        ℛ⟦RChunk -> □ᵣ (RPureSpec RUnit)⟧ (CPureSpec.assert_eq_chunk c2) (SPureSpec.assert_eq_chunk msg sc2) -∗
                                                                                                                                                                                                                                                                                                ℛ⟦□ᵣ (RPureSpec RUnit)⟧ (CPureSpec.assert_eq_chunk (chunk_wand c1 c2) c3) (SPureSpec.assert_eq_chunk msg (chunk_wand sc1 sc2) sc3))%I) with "[] Hc3 Hc1 IHc1 Hc2 IHc2").
        clear. repeat iSplitL.
        + iIntros (p args sargs) "Hargs %msg %c1 %sc1 %c2 %sc2 Hc1 IHc1 Hc2 IHc2 %w1 %ω1 !>".
          iApply (refine_error (RA := RUnit)).
        + iIntros (σ r v sv) "Hv %msg %c1 %sc1 %c2 %sc2 Hc1 IHc1 Hc2 IHc2 %w1 %ω1 !>".
          iApply (refine_error (RA := RUnit)).
        + iIntros (c3 sc3 c4 sc4) "Hc3 Hc4 %msg %c1 %sc1 %c2 %sc2 Hc1 IHc1 Hc2 IHc2 %w1 %ω1 !>".
          iApply (refine_error (RA := RUnit)).
        + iIntros (c3 sc3 c4 sc4) "Hc3 Hc4 %msg %c1 %sc1 %c2 %sc2 Hc1 IHc1 Hc2 IHc2 %w1 %ω1 !>".
          iApply (refine_bind (RA := RUnit) (RB := RUnit) with "[Hc1 IHc1 Hc3] [Hc2 IHc2 Hc4]").
          * iSpecialize ("IHc1" with "Hc3").
            now rewrite forgetting_unconditionally_drastic.
          * iIntros (w2 ω2) "!> %u %su _".
            iSpecialize ("IHc2" with "Hc4").
            now rewrite forgetting_unconditionally_drastic.
    Qed.

    #[export] Instance refine_compat_assert_eq_chunk {w msg} :
      RefineCompat (RChunk -> RChunk -> □ᵣ(RPureSpec RUnit))
        CPureSpec.assert_eq_chunk w (SPureSpec.assert_eq_chunk (w := w) msg) emp.
    Proof. constructor. iIntros. iApply refine_assert_eq_chunk. Qed.

    Lemma refine_replay_aux {Σ} (s : 𝕊 Σ) {w} :
      ⊢ ℛ⟦RBox (RNEnv LVar Σ -> RPureSpec RUnit)⟧
        (CPureSpec.replay_aux s) (fun w' (ω : Acc w w') => SPureSpec.replay_aux (w := w') s).
    Proof.
      iInduction s as [] "IH"; iIntros (w' ω) "!> %ι %ιs #Hι";
        cbn -[RSat]; rsolve.
      - now iApply "IH".
      - now iApply "IH1".
      - now iApply "IH".
      - now iApply "IH1".
      - iApply "IH"; rsolve.
      - iApply "IH"; rsolve.
      - iApply "IH"; rsolve.
      - iApply "IH"; rsolve.
      - rewrite <-inst_sub_shift.
        rewrite <-inst_subst.
        iApply (refine_inst_subst (T := STerm σ) with "Hι").
      - iApply (repₚ_cong (T1 := Sub Σ) (T2 := STerm σ) (fun ι => env.lookup ι xIn) (fun ιs => env.lookup ιs xIn) with "Hι").
        intros. now rewrite inst_lookup.
      - iApply "IH".
        iApply (repₚ_cong (T1 := Sub Σ) (T2 := Sub (Σ - (x∷σ))) (fun vs => env.remove (x∷σ) vs xIn) (fun vs => env.remove (x∷σ) vs xIn) with "[Hι]").
        { intros. now rewrite <- inst_sub_shift, <- inst_subst, sub_comp_shift. }
        now rewrite forgetting_repₚ.
      - rewrite <-inst_sub_shift.
        rewrite <-inst_subst.
        iApply (refine_inst_subst (T := STerm σ) with "Hι").
      - iApply (repₚ_cong (T1 := Sub Σ) (T2 := STerm σ) (fun ι => env.lookup ι xIn) (fun ιs => env.lookup ιs xIn) with "Hι").
        intros. now rewrite inst_lookup.
      - iApply "IH".
        iApply (repₚ_cong (T1 := Sub Σ) (T2 := Sub (Σ - (x∷σ))) (fun vs => env.remove (x∷σ) vs xIn) (fun vs => env.remove (x∷σ) vs xIn) with "[Hι]").
        { intros. now rewrite <- inst_sub_shift, <- inst_subst, sub_comp_shift. }
        now rewrite forgetting_repₚ.
      (* dropk: unlike assume_vareq there is no assume_formula, hence no bind
         and no world hop, so Hι is usable directly (no forgetting_repₚ) and
         there is only the continuation to discharge. *)
      - iApply "IH".
        iApply (repₚ_cong (T1 := Sub Σ) (T2 := Sub (Σ - (x∷σ))) (fun vs => env.remove (x∷σ) vs xIn) (fun vs => env.remove (x∷σ) vs xIn) with "Hι").
        intros. now rewrite <- inst_sub_shift, <- inst_subst, sub_comp_shift.
      - now iApply "IH".
      (* angelicv_pub / demonicv_pub: binder, then assert/assume secLeak, so
         one extra world hop ω1 between the binder and the continuation;
         rsolve leaves Hι under forgetting (acc_trans ω0 ω1). *)
      - iApply "IH"; rsolve.
        rewrite (forgetting_trans (ω12 := ω0) (ω23 := ω1)); iModIntro; rsolve.
      - iApply "IH"; rsolve.
        rewrite (forgetting_trans (ω12 := ω0) (ω23 := ω1)); iModIntro; rsolve.
    Qed.

    Lemma refine_replay_aux2 {Σ} (s : 𝕊 Σ) {w} :
      ⊢ ℛ⟦RInst (Sub Σ) (Valuation Σ) -> RPureSpec RUnit⟧
        (CPureSpec.replay_aux s) (SPureSpec.replay_aux (w := w) s).
    Proof.
      iPoseProof (refine_replay_aux s) as "Hreplay".
      iSpecialize ("Hreplay" $! w acc_refl).
      now rewrite assuming_id.
    Qed.

    Lemma refine_replay (s : 𝕊 wnil) :
      ⊢ (ℛ⟦ RProp ⟧ (CPureSpec.replay s [env]) (SPureSpec.replay s)).
    Proof.
      unfold CPureSpec.replay, SPureSpec.replay.
      iApply refine_run.
      iApply (refine_replay_aux2 s).
      now iApply (refine_lift (AT := Sub [ctx])).
    Qed.

    Lemma refine_peval_chunk {w} :
      ⊢ ℛ⟦RChunk -> RChunk⟧ id (peval_chunk : Impl _ _ w).
    Proof.
      unfold RImpl, RChunk, RInst. crushPredEntails3.
      now rewrite peval_chunk_sound.
    Qed.

    Lemma refine_produce_chunk {w} :
      ⊢ ℛ⟦RChunk -> RHeap -> RPureSpec RHeap⟧
        CPureSpec.produce_chunk  (SPureSpec.produce_chunk (w := w)).
    Proof.
      iIntros (c sc) "Hc %h %sh Hh".
      unfold SPureSpec.produce_chunk, CPureSpec.produce_chunk.
      iApply (refine_pure (RA := RHeap)).
      iApply (refine_RHeap_cons with "[Hc] Hh").
      now iApply refine_peval_chunk.
    Qed.

    Lemma refine_is_duplicable {w} :
      ⊢ ℛ⟦ RChunk -> RConst bool ⟧ is_duplicable (@is_duplicable (Chunk w) _ : Impl Chunk (Const bool) w).
    Proof.
      unfold RImpl, RChunk, RConst, RInst; crushPredEntails3; subst.
      now destruct a0.
    Qed.

    Lemma refine_heap_extractions {w} :
      ⊢ ℛ⟦RHeap -> RList (RProd RChunk RHeap)⟧
        (heap_extractions)
        (heap_extractions : Impl SHeap (fun w => list (Chunk w * SHeap w)) w).
    Proof.
      iIntros (h sh) "Hh".
      unfold RHeap, SHeap, SCHeap, inst_heap.
      rewrite <-(RList_RInst (AT := Chunk)).
      iApply (RList_ind (MkRel (fun h w sh => ℛ⟦RList (RProd RChunk RHeap)⟧ (heap_extractions h) (heap_extractions sh))) with "[] Hh").
      clear.
      iSplit.
      - iApply (refine_nil (R := RProd RChunk RHeap)).
      - iIntros (v svs vs sv) "#Hv #Hvs IHvs".
        iApply (refine_cons (R := RProd RChunk RHeap) with "[Hv Hvs] [Hvs IHvs]").
        + iSplitL; first done.
          iApply (refine_if (R := RHeap)).
          * now iApply refine_is_duplicable.
          * rewrite (RList_RInst (AT := Chunk)).
            now iApply refine_RHeap_cons.
          * now rewrite (RList_RInst (AT := Chunk)).
        + iApply (refine_map (R1 := RProd RChunk RHeap) (R2 := RProd RChunk RHeap) with "[] IHvs").
          iIntros ([c1 h1] [sc1 sh1]) "[Hc1 Hh1]".
          iFrame "Hc1".
          now iApply refine_RHeap_cons.
    Qed.

    Lemma refine_In `{R : Rel AT A} {w} {sv : AT w} {sl l} :
      ⊢ ℛ⟦ RList R ⟧ l sl -∗ ⌜ In sv sl ⌝ -∗ ∃ v, ⌜ In v l ⌝ ∗ ℛ⟦ R ⟧ v sv.
    Proof.
      iIntros "Hl %Hin".
      iApply (RList_ind (R := R) (MkRel (fun l w sl => ∀ sv, ⌜ In sv sl ⌝ -∗ ∃ v, ⌜ In v l ⌝ ∗ ℛ⟦ R ⟧ v sv))%I with "[] Hl [%//]").
      clear.
      iSplit.
      - iIntros "%sv %Hin".
        now inversion Hin.
      - iIntros (v sv vs svs) "Hv Hvs IHvs %sv2 %Hin".
        destruct Hin as [<- | Hin].
        + iExists v.
          iFrame.
          now iLeft.
        + iDestruct ("IHvs" with "[% //]") as "(%v2 & Hin & Hv2)".
          iExists v2. iFrame.
          now iRight.
    Qed.

    Lemma refine_consume_chunk {w} :
      ⊢ ℛ⟦RChunk -> RHeap -> RPureSpec RHeap⟧
        CPureSpec.consume_chunk (SPureSpec.consume_chunk (w := w)).
    Proof.
      iIntros (c sc) "#Hc %h %sh #Hh".
      unfold SPureSpec.consume_chunk.
      iPoseProof (refine_peval_chunk with "Hc") as "Hcp"; cbn -[RSat].
      set (sc1 := peval_chunk sc).
      destruct (try_consume_chunk_exact_spec sh sc1) as [sh' HsIn|].
      iPoseProof (refine_heap_extractions with "Hh") as "Hexts".
      iDestruct (refine_In with "Hexts [%//]") as "(%c1 & %HIn & Hc1)".
      { iIntros "%K %sK HK HSP".
        unfold CPureSpec.consume_chunk.
        unfold CPureSpec.bind.
        rewrite CPureSpec.wp_angelic_list.
        change (SHeap w) in sh'.
        iExists c1.
        iSplit; first done.
        destruct c1.
        iDestruct "Hc1" as "(Hc1 & Hh1)".
        rewrite CPureSpec.wp_assert_eq_chunk.
        iDestruct (repₚ_antisym_left with "Hcp Hc1") as "->".
        iSplitR; first done.
        now iApply (refine_T with "HK Hh1 HSP").
      }
      destruct (try_consume_chunk_precise_spec sh sc1) as [[sh' eqs] HIn|].
      { cbv [SPureSpec.bind SPureSpec.pure].
        assert (⊢ ∀ eq c h' h, proprepₚ eq eqs -∗ repₚ c sc1 -∗ repₚ h' sh' -∗ repₚ h sh -∗ ⌜ eq ⌝ -∗ ⌜In (c , h') (heap_extractions h)⌝)%I as HInLog.
        { clear -HIn. crushPredEntails3. subst. apply HIn. now rewrite instpred_prop in H2. }
        iDestruct (eval_prop eqs) as "(%eq & Heq)".
        iAssert (∃ h', ℛ⟦RHeap⟧ h' sh')%I as "(%h' & Hh')".
        { iDestruct (eval_ex sh') as "(%h' & Heqh')".
          now iExists h'. }
        match goal with | |- context[amsg.mk ?m] => generalize (amsg.mk m) end.
        iIntros (msg K sK) "HK HSP".
        iAssert (⌜eq /\ K h'⌝)%I with "[HK HSP]" as "%HeqKh'".
        { iPoseProof (refine_assert_pathcondition $! msg eq eqs with "Heq") as "Hapc".
          iApply ("Hapc" $! (fun _ => K h') with "[HK] HSP").
          iIntros (w2 ω2) "!> %u %su _".
          rewrite forgetting_unconditionally.
          iApply (refine_T with "HK"); rsolve.
        }
        destruct HeqKh' as (Heq & HKh').
        iPoseProof (HInLog $! eq c h' h with "Heq Hcp Hh' Hh [// ]") as "HInch'".
        unfold CPureSpec.consume_chunk, CPureSpec.bind.
        rewrite CPureSpec.wp_angelic_list.
        iExists (c, h').
        iSplit; first done.
        rewrite CPureSpec.wp_assert_eq_chunk.
        now iSplit.
      }
      now iApply (refine_error (RA := RHeap)).
    Qed.

    Lemma refine_consume_chunk_In {w : World} {c : SCChunk} {h : SCHeap} {sc : Chunk w} {sh : SHeap w}
      {h' : SCHeap} :
      In (c, h') (heap_extractions h) ->
      ℛ⟦RChunk⟧ c sc ∗ ℛ⟦RHeap⟧ h' sh ⊢ ℛ⟦RPureSpec RHeap⟧ (CPureSpec.consume_chunk c h) (SPureSpec.pure sh).
    Proof.
      iIntros (HIn) "[Hc Hh'] %K %sK HK HSP".
      unfold CPureSpec.consume_chunk, CPureSpec.bind.
      rewrite CPureSpec.wp_angelic_list.
      iExists (c, h').
      iSplit; first done.
      rewrite CPureSpec.wp_assert_eq_chunk.
      iSplit; first done.
      now iApply (refine_T with "HK Hh' HSP").
    Qed.

    Lemma refine_consume_chunk_angelic {w} :
      ⊢ ℛ⟦RChunk -> RHeap -> RPureSpec RHeap⟧
        CPureSpec.consume_chunk (SPureSpec.consume_chunk_angelic (w := w)).
    Proof.
      iIntros (c sc) "Hc %h %sh Hh".
      unfold SPureSpec.consume_chunk_angelic.
      iDestruct (refine_peval_chunk with "Hc") as "Hc1".
      set (sc1 := peval_chunk sc).
      destruct (try_consume_chunk_exact_spec sh sc1) as [sh' HsIn|]; rsolve.
      { change (SHeap w) in sh'.
        iPoseProof (refine_heap_extractions with "Hh") as "Hexts".
        iDestruct (refine_In with "Hexts [//]") as "(%v & %HIn & HH)".
        destruct v as (c1 & h').
        iDestruct "HH" as "(Hc1' & Hh')".
        iDestruct (repₚ_antisym_left with "Hc1 Hc1'") as "<-".
        iApply (refine_consume_chunk_In HIn with "[$Hc1 $Hh']").
      }
      destruct (try_consume_chunk_precise_spec sh sc1) as [[sh' eqs] HIn|].
      { assert (⊢ ∀ eq c h' h, proprepₚ eq eqs -∗ repₚ c sc1 -∗ repₚ h' sh' -∗ repₚ h sh -∗ ⌜ eq ⌝ -∗ ⌜In (c , h') (heap_extractions h)⌝)%I as HInLog.
        { clear -HIn. crushPredEntails3. subst. apply HIn. now rewrite instpred_prop in H2. }
        iDestruct (eval_prop eqs) as "(%eq & Heq)".
        iAssert (∃ h', ℛ⟦RHeap⟧ h' sh')%I as "(%h' & Hh')".
        { iDestruct (eval_ex sh') as "(%h' & Heqh')".
          now iExists h'. }
        match goal with | |- context[amsg.mk ?m] => generalize (amsg.mk m) end.
        iIntros (msg).
        iIntros (K sK) "HK HSP".
        iAssert (⌜eq /\ K h'⌝)%I with "[HK HSP]" as "%HeqKh'".
        { iPoseProof (refine_assert_pathcondition $! msg eq eqs with "Heq") as "Hapc".
          iApply ("Hapc" $! (fun _ => K h') with "[HK] HSP").
          iIntros (w2 ω2) "!> %u %su _".
          rewrite forgetting_unconditionally.
          iApply (refine_T with "HK"); rsolve.
        }
        destruct HeqKh' as (Heq & HKh').
        iPoseProof (HInLog $! eq c h' h with "Heq Hc1 Hh' Hh [// ]") as "%HInch'".
        unfold CPureSpec.consume_chunk, CPureSpec.bind.
        rewrite CPureSpec.wp_angelic_list.
        iExists (c, h').
        iSplit; first done.
        rewrite CPureSpec.wp_assert_eq_chunk.
        now iSplit.
      }
      { iApply (refine_bind (RA := RProd RChunk RHeap) (RB := RHeap) with "[Hh] [Hc1]").
        { iApply (refine_angelic_list (RA := RProd RChunk RHeap)).
          now iApply refine_heap_extractions.
        }
        iIntros (w2 ω2) "!> %ch %sch Hch".
        destruct ch as (c', h').
        destruct sch as (sc', sh').
        iDestruct "Hch" as "(Hc' & Hh')".
        iApply (refine_bind (RA := RUnit) (RB := RHeap) with "[Hc1 Hc'] [Hh']"); rsolve.
        rewrite refine_inst_persist.
        iPoseProof (refine_assert_eq_chunk with "Hc1 Hc'") as "Haec".
        iApply (refine_T with "Haec").
      } 
    Qed.

    Lemma refine_read_register {τ} (reg : 𝑹𝑬𝑮 τ) {w} :
      ⊢ ℛ⟦RHeap -> RPureSpec (RProd (RVal τ) RHeap)⟧
        (CPureSpec.read_register reg) (SPureSpec.read_register (w := w) reg).
    Proof.
      unfold SPureSpec.read_register, SPureSpec.pure, T.
      iIntros (h sh) "#Hh".
      destruct (find_chunk_ptsreg_precise_spec reg sh) as [[st sh'] HIn|]; last rsolve.
      cbv [CPureSpec.read_register CPureSpec.consume_chunk CPureSpec.pure
             CPureSpec.produce_chunk CPureSpec.bind CPureSpec.angelic].
      iDestruct (eval_ex (AT := STerm τ) st) as "(%v & Hv)".
      iDestruct (eval_ex (AT := SHeap) sh') as "(%h' & Hh')".
      iIntros "%K %sK HK HSP".
      iExists v.
      rewrite CPureSpec.wp_angelic_list.
      iExists (chunk_ptsreg reg v, h').
      iSplitR.
      - iStopProof.
        unfold RHeap, RInst.
        crushPredEntails3. now subst. 
      - rewrite CPureSpec.wp_assert_eq_chunk.
        iSplit; first done.
        iApply (refine_T with "HK [Hv Hh'] HSP").
        iSplitL "Hv"; first done.
        iApply (refine_RHeap_cons with "[Hv] Hh'").
        rsolve.
    Qed.

    Lemma refine_write_register {τ} (reg : 𝑹𝑬𝑮 τ) {w} :
      ⊢ ℛ⟦RVal τ -> RHeap -> RPureSpec (RProd (RVal τ) RHeap)⟧
        (CPureSpec.write_register reg) (SPureSpec.write_register (w := w) reg).
    Proof.
      unfold SPureSpec.write_register, SPureSpec.pure, T.
      iIntros (v sv) "#Hv %h %sh #Hh".
      destruct (find_chunk_ptsreg_precise_spec reg sh) as [[st sh'] HIn|]; last rsolve.
      cbv [CPureSpec.write_register CPureSpec.consume_chunk CPureSpec.pure
             CPureSpec.produce_chunk CPureSpec.bind CPureSpec.angelic].
      iDestruct (eval_ex (AT := STerm τ) st) as "(%v' & Hv')".
      iDestruct (eval_ex (AT := SHeap) sh') as "(%h' & Hh')".
      iIntros "%K %sK HK HS".
      iExists v'.
      rewrite CPureSpec.wp_angelic_list.
      iExists (chunk_ptsreg reg v', h').
      iSplitR.
      - iStopProof. unfold RHeap, RInst.
        crushPredEntails3. now subst.
      - rewrite CPureSpec.wp_assert_eq_chunk.
        iSplit; first done.
        iApply (refine_T with "HK [Hv Hh'] HS").
        iFrame "Hv".
        iApply (refine_RHeap_cons with "[Hv] Hh'"); rsolve.
    Qed.

  End PureSpec.

  Definition RHeapSpec [SA CA] (RA : Rel SA CA) :
    Rel (SHeapSpec SA) (CHeapSpec CA) :=
    □ᵣ(RA -> RHeap -> ℙ) -> RHeap -> ℙ.

  Module HeapSpec.
    Import PureSpec.

    Lemma refine_run {w} :
      ⊢ ℛ⟦RHeapSpec RUnit -> ℙ⟧ CHeapSpec.run (SHeapSpec.run (w := w)).
    Proof.
      unfold CHeapSpec.run, SHeapSpec.run.
      iIntros (m sm) "Hm".
      iApply "Hm"; rsolve.
    Qed.

    #[export] Instance refine_compat_run {w} :
      RefineCompat (RHeapSpec RUnit -> ℙ) CHeapSpec.run w (SHeapSpec.run (w := w)) _ :=
      MkRefineCompat refine_run.

    Lemma refine_lift_purespec `{RA : Rel SA CA} {w} :
      ⊢ ℛ⟦RPureSpec RA -> RHeapSpec RA⟧
        CHeapSpec.lift_purespec (SHeapSpec.lift_purespec (w := w)).
    Proof.
      unfold SHeapSpec.lift_purespec, CHeapSpec.lift_purespec.
      iIntros (m sm) "Hm %K %sK HK %h %sh Hh".
      iApply "Hm".
      iIntros (w1 ω1) "!> %a %sa Ha".
      iApply ("HK" with "Ha"); rsolve.
    Qed.

    #[export] Instance refine_compat_lift_purespec `{RA : Rel SA CA} {w} :
      RefineCompat (RPureSpec RA -> RHeapSpec RA) CHeapSpec.lift_purespec w (SHeapSpec.lift_purespec (w := w)) _ :=
      MkRefineCompat refine_lift_purespec.

    Lemma refine_pure `{RA : Rel SA CA} {w} :
      ⊢ ℛ⟦RA -> RHeapSpec RA⟧ CHeapSpec.pure (SHeapSpec.pure (w := w)).
    Proof.
      iIntros (v sv) "rv %Φ %sΦ rΦ %h %sh rh".
      iApply (refine_T with "rΦ rv rh").
    Qed.

    #[export] Instance refine_compat_heapspec_pure `{R : Rel AT A} {w} :
      RefineCompat (R -> RHeapSpec R) CHeapSpec.pure w (SHeapSpec.pure (w := w)) _ :=
      MkRefineCompat (HeapSpec.refine_pure (RA := R)).

    Lemma refine_bind `{RA : Rel SA CA, RB : Rel SB CB} {w} :
      ⊢ ℛ⟦RHeapSpec RA -> □ᵣ(RA -> RHeapSpec RB) -> RHeapSpec RB⟧
        CHeapSpec.bind (SHeapSpec.bind (w := w)).
    Proof.
      iIntros (cm sm) "rm %cf %sf rf %Φ %sΦ rΦ %ch %sh rh".
      unfold SHeapSpec.bind, CHeapSpec.bind. iApply ("rm" with "[rf rΦ] rh").
      iIntros (w1 θ1) "!> %ca %sa ra %ch1 %sh1 rh1".
      iApply ("rf" with "ra [rΦ] rh1").
      now iApply (refine_four with "rΦ").
    Qed.

    #[export] Instance refine_compat_heapspec_bind `{RA : Rel AT A} `{RB : Rel BT B} {w} :
      RefineCompat (RHeapSpec RA -> (□ᵣ (RA -> RHeapSpec RB)) -> RHeapSpec RB)
        CHeapSpec.bind w (SHeapSpec.bind (w := w)) _ | (RefineCompat _ _ _ SHeapSpec.bind _) :=
      MkRefineCompat HeapSpec.refine_bind.

    Lemma refine_error `{RA : Rel SA CA} cm {w} :
      ⊢ ℛ⟦RMsg _ (RHeapSpec RA)⟧ cm (SHeapSpec.error (w := w)).
    Proof.
      iIntros (msg cΦ sΦ) "_ %ch %sh rh".
      unfold RProp; now cbn.
    Qed.

    #[export] Program Instance refine_compat_error `{RA : Rel AT A} {w : World} {cm : CHeapSpec A} {msg} :
      RefineCompat (RHeapSpec RA) cm w (SHeapSpec.error (w := w) msg) emp :=
      MkRefineCompat _.
    Next Obligation.
      iIntros (AT A RA w cm msg) "_".
      iApply refine_error.
    Qed.

    Lemma refine_angelic x σ {w} :
      ⊢ ℛ⟦RHeapSpec (RVal σ)⟧
        (CHeapSpec.angelic σ) (SHeapSpec.angelic (w := w) x σ).
    Proof.
      unfold CHeapSpec.angelic, SHeapSpec.angelic.
      iApply (refine_lift_purespec (RA := RVal _)).
      iApply (PureSpec.refine_angelic).
    Qed.

    #[export] Instance refine_compat_heapspec_angelic (x : option LVar) σ {w : World}:
      RefineCompat (RHeapSpec (RVal σ)) (CHeapSpec.angelic σ) w (SHeapSpec.angelic (w := w) x σ) emp :=
      MkRefineCompat (HeapSpec.refine_angelic x σ).

    Lemma refine_demonic x σ {w} :
      ⊢ ℛ⟦RHeapSpec (RVal σ)⟧
        (CHeapSpec.demonic σ) (SHeapSpec.demonic (w := w) x σ).
    Proof.
      unfold CHeapSpec.demonic, SHeapSpec.demonic.
      iApply refine_lift_purespec.
      iApply PureSpec.refine_demonic.
    Qed.

    #[export] Instance refine_compat_heapspec_demonic (x : option LVar) σ {w : World} :
      RefineCompat (RHeapSpec (RVal σ)) (CHeapSpec.demonic σ) w (SHeapSpec.demonic (w := w) x σ) emp :=
      MkRefineCompat (HeapSpec.refine_demonic x σ).

    Lemma refine_angelic_ctx {N : Set} {n : N -> LVar} Δ {w} :
      ⊢ ℛ⟦RHeapSpec (RNEnv N Δ)⟧
          (CHeapSpec.angelic_ctx Δ) (SHeapSpec.angelic_ctx (w := w) n Δ).
    Proof.
      unfold CHeapSpec.angelic_ctx, SHeapSpec.angelic_ctx.
      iApply refine_lift_purespec.
      iApply PureSpec.refine_angelic_ctx.
    Qed.

    #[export] Instance refine_compat_heapspec_angelic_ctx {N : Set} (n : N -> LVar) {w : World} Δ :
      RefineCompat (RHeapSpec (RNEnv N Δ)) (CHeapSpec.angelic_ctx Δ) w (SHeapSpec.angelic_ctx (w := w) n Δ) emp :=
      MkRefineCompat (HeapSpec.refine_angelic_ctx Δ).

    Lemma refine_demonic_ctx {N : Set} {n : N -> LVar} Δ {w} :
      ⊢ ℛ⟦RHeapSpec (RNEnv N Δ)⟧
          (CHeapSpec.demonic_ctx Δ) (SHeapSpec.demonic_ctx (w := w) n Δ).
    Proof.
      unfold CHeapSpec.demonic_ctx, SHeapSpec.demonic_ctx.
      iApply refine_lift_purespec.
      iApply PureSpec.refine_demonic_ctx.
    Qed.

    #[export] Instance refine_compat_heapspec_demonic_ctx {N : Set} (n : N -> LVar) {w : World} Δ :
      RefineCompat (RHeapSpec (RNEnv N Δ)) (CHeapSpec.demonic_ctx Δ) w (SHeapSpec.demonic_ctx (w := w) n Δ) emp :=
      MkRefineCompat (HeapSpec.refine_demonic_ctx Δ).

    Lemma refine_angelic_binary `{RA : Rel SA CA} {w} :
      ⊢ ℛ⟦RHeapSpec RA -> RHeapSpec RA -> RHeapSpec RA⟧
        CHeapSpec.angelic_binary (SHeapSpec.angelic_binary (w := w)).
    Proof.
      unfold CHeapSpec.angelic_binary, SHeapSpec.angelic_binary.
      iIntros (cm1 sm1) "#rm1 %cm2 %sm2 #rm2 %cΦ %sΦ #rΦ %ch %sh #rh".
      iApply refine_symprop_angelic_binary.
      - now iApply "rm1".
      - now iApply "rm2".
    Qed.

    #[export] Instance refine_compat_angelic_binary `{RA : Rel SA CA} {w} :
      RefineCompat (RHeapSpec RA -> RHeapSpec RA -> RHeapSpec RA) CHeapSpec.angelic_binary w (SHeapSpec.angelic_binary (w := w)) _ :=
      MkRefineCompat refine_angelic_binary.
    
    Lemma refine_demonic_binary `{RA : Rel SA CA} {w} :
      ⊢ ℛ⟦RHeapSpec RA -> RHeapSpec RA -> RHeapSpec RA⟧
        CHeapSpec.demonic_binary (SHeapSpec.demonic_binary (w := w)).
    Proof.
      unfold CHeapSpec.demonic_binary, SHeapSpec.demonic_binary.
      iIntros (cm1 sm1) "#rm1 %cm2 %sm2 #rm2 %cΦ %sΦ #rΦ %ch %sh #rh".
      iApply refine_symprop_demonic_binary.
      - now iApply "rm1".
      - now iApply "rm2".
    Qed.

    #[export] Instance refine_compat_demonic_binary `{RA : Rel SA CA} {w} :
      RefineCompat (RHeapSpec RA -> RHeapSpec RA -> RHeapSpec RA) CHeapSpec.demonic_binary w (SHeapSpec.demonic_binary (w := w)) _ :=
      MkRefineCompat refine_demonic_binary.
    
    Lemma refine_debug `{RA : Rel SA CA} {w} :
      ⊢ ℛ⟦RMsg _ (RHeapSpec RA -> RHeapSpec RA)⟧
        CHeapSpec.debug (SHeapSpec.debug (w := w)).
    Proof.
      unfold CHeapSpec.debug, SHeapSpec.debug.
      iIntros (msg cm sm) "rm %cΦ %sΦ #rΦ %ch %sh rh".
      iApply refine_symprop_debug.
      iApply "rm"; auto.
    Qed.

    #[export] Instance refine_compat_debug `{RA : Rel SA CA} {w msg} :
      RefineCompat (RHeapSpec RA -> RHeapSpec RA) CHeapSpec.debug w (SHeapSpec.debug (w := w) msg) emp.
      Proof. constructor. iIntros. iApply refine_debug. Qed.

    Lemma refine_assert_formula {w} :
      ⊢ ℛ⟦RMsg _ (RFormula -> RHeapSpec RUnit)⟧
        CHeapSpec.assert_formula (SHeapSpec.assert_formula (w := w)).
    Proof.
      unfold CHeapSpec.assert_formula, SHeapSpec.assert_formula,
               CHeapSpec.lift_purespec.
      iIntros (msg cF sF) "rF %cΦ %sΦ rΦ %ch %sh rh".
      iApply (PureSpec.refine_assert_formula with "rF").
      iIntros (w1 θ1) "!> %cu %su ru".
      iApply ("rΦ" with "ru"); rsolve.
    Qed.

    #[export] Instance refine_compat_heapspec_assert_formula {w msg} :
      RefineCompat (RFormula -> RHeapSpec RUnit) CHeapSpec.assert_formula w (SHeapSpec.assert_formula (w := w) msg) emp.
    Proof. constructor. iIntros. iApply HeapSpec.refine_assert_formula. Qed.

    Lemma refine_assume_formula {w} :
      ⊢ ℛ⟦RFormula -> RHeapSpec RUnit⟧
        CHeapSpec.assume_formula (SHeapSpec.assume_formula (w := w)).
    Proof.
      unfold CHeapSpec.assume_formula, SHeapSpec.assume_formula.
      iIntros (cF sF) "rF".
      iApply refine_lift_purespec.
      now iApply PureSpec.refine_assume_formula.
    Qed.

    #[export] Instance refine_compat_heapspec_assume_formula {w} :
      RefineCompat (RFormula -> RHeapSpec RUnit) CHeapSpec.assume_formula w (SHeapSpec.assume_formula (w := w)) _ :=
      MkRefineCompat HeapSpec.refine_assume_formula.

    Lemma refine_produce_chunk {w} :
      ⊢ ℛ⟦RChunk -> RHeapSpec RUnit⟧
        CHeapSpec.produce_chunk (SHeapSpec.produce_chunk (w := w)).
    Proof.
      iIntros (cc sc) "rc %cΦ %sΦ rΦ %ch %sh rh".
      unfold SHeapSpec.produce_chunk, CHeapSpec.produce_chunk.
      iApply (PureSpec.refine_produce_chunk with "rc rh").
      iIntros (w1 θ1) "!>".
      now iApply "rΦ".
    Qed.

    #[export] Instance refine_compat_heapspec_produce_chunk {w} :
      RefineCompat (RChunk -> RHeapSpec RUnit) CHeapSpec.produce_chunk w (SHeapSpec.produce_chunk (w := w)) _ :=
      MkRefineCompat HeapSpec.refine_produce_chunk.

    Lemma refine_consume_chunk {w} :
      ⊢ ℛ⟦RChunk -> RHeapSpec RUnit⟧
        CHeapSpec.consume_chunk (SHeapSpec.consume_chunk (w := w)).
    Proof.
      iIntros (cc sc) "rc %cΦ %sΦ rΦ %ch %sh rh".
      unfold SHeapSpec.consume_chunk, CHeapSpec.consume_chunk.
      iApply (PureSpec.refine_consume_chunk with "rc rh").
      iIntros (w1 θ1) "!>".
      now iApply "rΦ".
    Qed.

    #[export] Instance refine_compat_heapspec_consume_chunk {w} :
      RefineCompat (RChunk -> RHeapSpec RUnit) CHeapSpec.consume_chunk w (SHeapSpec.consume_chunk (w := w)) _ :=
      MkRefineCompat HeapSpec.refine_consume_chunk.

    Lemma refine_consume_chunk_angelic {w} :
      ⊢ ℛ⟦RChunk -> RHeapSpec RUnit⟧
        CHeapSpec.consume_chunk (SHeapSpec.consume_chunk_angelic (w := w)).
    Proof.
      iIntros (cc sc) "rc %cΦ %sΦ rΦ %ch %sh rh".
      unfold SHeapSpec.consume_chunk_angelic, CHeapSpec.consume_chunk.
      iApply (PureSpec.refine_consume_chunk_angelic with "rc rh").
      iIntros (w1 θ1) "!>".
      now iApply "rΦ".
    Qed.

    #[export] Instance refine_compat_heapspec_consume_chunk_angelic {w} :
      RefineCompat (RChunk -> RHeapSpec RUnit) CHeapSpec.consume_chunk w (SHeapSpec.consume_chunk_angelic (w := w)) _ :=
      MkRefineCompat HeapSpec.refine_consume_chunk_angelic.

    (* The raw (unhoisted) symbolic produce refines the concrete produce of
       the SAME assertion; `refine_produce` below adds the secLeak hoist. *)
    Lemma refine_produce_raw {Σ} (asn : Assertion Σ) :
      ∀ w, ⊢ ℛ⟦RInst (Sub Σ) (Valuation Σ) -> RHeapSpec RUnit⟧
               (CHeapSpec.produce asn) (SHeapSpec.produce_raw (w := w) asn).
    Proof.
      induction asn; cbn - [RSat]; iIntros (w δ sδ) "#rδ"; rsolve.
      - destruct a as [pc sub].
        destruct ta as [spc ssub].
        iRename select (ℛ⟦RMatchResult pat⟧ (existT pc sub) (existT spc ssub)) into "Hmr".
        iDestruct "Hmr" as "(%e & Hmr)"; subst; cbn -[RSat].
        iApply H; rsolve.
      - now iApply IHasn1.
      - iApply IHasn2; rsolve.
      - now iApply IHasn1.
      - now iApply IHasn2.
      - iApply IHasn; rsolve.
    Qed.

    (* ------------------------------------------------------------------ *)
    (* CONSUME WITH AN AGENDA (PLAN-consume-scheduler).  The concrete      *)
    (* side is the plain angelic `CHeapSpec.consume`; the symbolic agenda   *)
    (* `ag` is related entry by entry (`agrel`) to a context of concrete    *)
    (* propositions `cag` that the continuation must still establish        *)
    (* (`ctx_and cag`).  Deferring, reordering or flushing a formula only   *)
    (* moves a conjunct between `cag` and the consume, so every scheduling  *)
    (* choice is sound.                                                     *)
    (* ------------------------------------------------------------------ *)
    Fixpoint ctx_and (cag : Ctx Prop) : Prop :=
      match cag with ctx.nil => True | ctx.snoc cag C => ctx_and cag /\ C end.
    Fixpoint agrel {w : World} (cag : Ctx Prop) (ag : PathCondition w) : Pred w :=
      match cag , ag with
      | ctx.nil , ctx.nil => True%I
      | ctx.snoc cag C , ctx.snoc ag F => (agrel cag ag ∗ ℛ⟦RFormula⟧ C F)%I
      | _ , _ => False%I
      end.
    Definition RAgOut : Rel SHeapSpec.AgOut (Ctx Prop) := MkRel (fun cag w r => agrel cag (snd r)).
    Definition RRescanOut : Rel SHeapSpec.RescanOut (Ctx Prop) := MkRel (fun cag w r => agrel cag (snd (snd r))).
    Lemma refine_prop_weaken {w : World} (P Q : Prop) (S : SymProp w) :
      (P -> Q) -> ℛ⟦ℙ⟧ P S ⊢ ℛ⟦ℙ⟧ Q S.
    Proof. iIntros (HPQ) "H HS". iDestruct ("H" with "HS") as "%HP". iPureIntro. auto. Qed.
    Arguments refine_prop_weaken {w} P {Q S} _.
    Lemma agrel_persist {w1 w2 : World} (θ : Acc w1 w2) cag (ag : PathCondition w1) :
      forgetting θ (agrel cag ag) ⊢ agrel cag (persist ag θ).
    Proof.
      revert cag; induction ag as [|ag IH F]; intros [|cag C]; rewrite persist_subst; cbn.
      - now iIntros "_".
      - rewrite forgetting_pure. now iIntros "%".
      - rewrite forgetting_pure. now iIntros "%".
      - rewrite forgetting_sep. iIntros "[H1 H2]". iSplitL "H1".
        + rewrite <- persist_subst. now iApply IH.
        + rewrite <- persist_subst. now iApply refine_formula_persist.
    Qed.
    Lemma refine_heapspec_weaken {w : World} `{RA : Rel SA CA} (P : Prop)
      (cm : CHeapSpec CA) (sm : SHeapSpec SA w) cΦ sΦ h sh :
      (cm cΦ h -> P) ->
      ℛ⟦RHeapSpec RA⟧ cm sm ⊢ ℛ⟦□ᵣ(RA -> RHeap -> ℙ)⟧ cΦ sΦ -∗ ℛ⟦RHeap⟧ h sh -∗ ℛ⟦ℙ⟧ P (sm sΦ sh).
    Proof. iIntros (HP) "Hm HΦ Hh". iApply refine_prop_weaken; [exact HP|]. iApply ("Hm" with "HΦ Hh"). Qed.
    Lemma refine_cont_pure_weaken {w : World} `{RA : Rel SA CA} (P : Prop)
      cΦ sΦ (ca : CA) (sa : SA w) h sh :
      (cΦ ca h -> P) ->
      ℛ⟦□ᵣ(RA -> RHeap -> ℙ)⟧ cΦ sΦ ⊢ ℛ⟦RA⟧ ca sa -∗ ℛ⟦RHeap⟧ h sh -∗ ℛ⟦ℙ⟧ P (SHeapSpec.pure sa sΦ sh).
    Proof.
      iIntros (HP) "HΦ Ha Hh".
      iApply (@refine_heapspec_weaken w SA CA RA P (CHeapSpec.pure ca) with "[Ha] HΦ Hh"); [exact HP|].
      now iApply HeapSpec.refine_pure.
    Qed.
    Arguments refine_cont_pure_weaken {w SA CA RA} P {cΦ sΦ} ca {sa h sh} _.

    (* ------------------------------------------------------------------ *)
    (* SECLEAK HOIST (PLAN-consume-scheduler Phase 2).  `SHeapSpec.produce` *)
    (* produces `asn_hoist asn`, which moves every `formula_secLeak` to the *)
    (* front of its sep-spine and out of `exist` binders it does not        *)
    (* mention.  Soundness is one concrete lemma, `produce_hoist`:          *)
    (* producing the hoisted assertion implies producing the original, so  *)
    (* the symbolic side may produce the hoisted one.  The pm case of       *)
    (* `produce_commute` relies on a mismatching pattern match BLOCKING in  *)
    (* the concrete produce (`demonic_pattern_match_blk`).                  *)
    (* ------------------------------------------------------------------ *)
    Fixpoint all_instprop {Σ} (l : list (Formula Σ)) (ι : Valuation Σ) : Prop :=
      match l with nil => True | cons F l => instprop F ι /\ all_instprop l ι end.

    Lemma all_instprop_app {Σ} (l1 l2 : list (Formula Σ)) ι :
      all_instprop (List.app l1 l2) ι <-> all_instprop l1 ι /\ all_instprop l2 ι.
    Proof. induction l1; cbn; intuition. Qed.

    Lemma produce_prepend {Σ} (l : list (Formula Σ)) (r : Assertion Σ) ι Φ h :
      CHeapSpec.produce (SHeapSpec.asn_prepend l r) ι Φ h <->
      (all_instprop l ι -> CHeapSpec.produce r ι Φ h).
    Proof.
      revert h. induction l as [|F l IH]; intros h; cbn.
      - intuition.
      - unfold CHeapSpec.bind, CHeapSpec.assume_formula, CHeapSpec.lift_purespec,
          CPureSpec.assume_formula. cbn.
        unfold CPureSpec.assume_pathcondition.
        change (List.fold_right _ r l) with (SHeapSpec.asn_prepend l r).
        rewrite IH. intuition.
    Qed.

    (* A hypothesis `S` can be pushed into the continuation of a produce. *)
    Lemma produce_commute {Σ} (a : Assertion Σ) (S : Prop) :
      forall ι K h, (S -> CHeapSpec.produce a ι K h) ->
                    CHeapSpec.produce a ι (fun x h' => forall _ : S, K x h') h.
    Proof.
      induction a; intros ι K h HS; cbn in *.
      all: unfold CHeapSpec.bind, CHeapSpec.assume_formula, CHeapSpec.lift_purespec,
             CHeapSpec.produce_chunk, CHeapSpec.demonic_binary, CHeapSpec.demonic,
             CHeapSpec.debug, CHeapSpec.pure in *; cbn in *.
      all: unfold CPureSpec.assume_formula, CPureSpec.assume_pathcondition,
             CPureSpec.produce_chunk, CPureSpec.pure, CPureSpec.demonic,
             CPureSpec.demonic_pattern_match_blk, CPureSpec.block, CPureSpec.bind in *; cbn in *.
      - tauto.
      - exact HS.
      - exact HS.
      - destruct pattern_match_relval as [[pc δpc]|]; cbn in *.
        + apply H. exact HS.
        + exact I.
      - apply IHa1 in HS.
        eapply CHeapSpec.mon_produce; [|exact HS].
        intros ? ? -> h' H'. apply IHa2. exact H'.
      - split; [apply IHa1|apply IHa2]; tauto.
      - intros v. apply IHa. intros s. exact (HS s v).
      - exact HS.
    Qed.

    Lemma lift_zero_sound {Σ b} (l : list (Formula (Σ ▻ b))) (ι : Valuation Σ) v :
      all_instprop l (env.snoc ι b v) ->
      all_instprop (fst (SHeapSpec.lift_zero l)) ι /\
      all_instprop (snd (SHeapSpec.lift_zero l)) (env.snoc ι b v).
    Proof.
      induction l as [|F l IH]; cbn; [easy|].
      destruct SHeapSpec.lift_zero as [o i]; cbn in *.
      intros [HF Hl]. specialize (IH Hl) as [Ho Hi].
      destruct (occurs_check ctx.in_zero F) as [F'|] eqn:Hoc; cbn; [|easy].
      pose proof (occurs_check_sound ctx.in_zero F) as HH.
      unfold OccursCheckSoundPoint in HH. rewrite Hoc in HH.
      inversion HH as [? Heq|]; subst F.
      split; [|easy]. split; [|easy].
      rewrite instprop_subst in HF. rewrite inst_sub_shift in HF. exact HF.
    Qed.

    Lemma produce_pull {Σ} (a : Assertion Σ) :
      forall ι Φ h,
        (all_instprop (fst (SHeapSpec.asn_pull a)) ι ->
         CHeapSpec.produce (snd (SHeapSpec.asn_pull a)) ι Φ h) ->
        CHeapSpec.produce a ι Φ h.
    Proof.
      induction a; intros ι Φ h HP.
      - destruct fml; cbn in *; try (apply HP; exact I).
        unfold CHeapSpec.assume_formula, CHeapSpec.lift_purespec,
          CPureSpec.assume_formula, CPureSpec.assume_pathcondition in *; cbn in *.
        intros Ht. exact (HP (conj Ht I) I).
      - apply HP; exact I.
      - apply HP; exact I.
      - cbn in *. unfold CHeapSpec.bind, CHeapSpec.lift_purespec, CPureSpec.bind in *.
        revert HP. rewrite !CPureSpec.wp_demonic_pattern_match_blk. rewrite !option.wlp_match.
        intros HP. specialize (HP I).
        destruct (pattern_match_relval pat (inst s ι)) as [[pc δpc]|]; [|easy].
        apply H.
        destruct (SHeapSpec.asn_pull (rhs pc)) as [l r] eqn:E. cbn.
        rewrite produce_prepend in HP. exact HP.
      - cbn in *. destruct (SHeapSpec.asn_pull a1) as [l1 r1] eqn:E1.
        destruct (SHeapSpec.asn_pull a2) as [l2 r2] eqn:E2. cbn in *.
        unfold CHeapSpec.bind in *.
        apply IHa1. intros L1.
        eapply CHeapSpec.mon_produce.
        2: { apply (@produce_commute _ r1 (all_instprop l2 ι)). intros L2.
             apply HP. apply all_instprop_app. auto. }
        intros ? ? -> h' H'. apply IHa2. exact H'.
      - cbn in *. unfold CHeapSpec.demonic_binary, CPureSpec.demonic_binary in *.
        specialize (HP I).
        destruct (SHeapSpec.asn_pull a1) as [l1 r1] eqn:E1.
        destruct (SHeapSpec.asn_pull a2) as [l2 r2] eqn:E2. cbn in *.
        rewrite !produce_prepend in HP.
        destruct HP as [H1 H2]. split; [apply IHa1|apply IHa2]; assumption.
      - cbn in *. destruct (SHeapSpec.asn_pull a) as [l r] eqn:E.
        destruct (SHeapSpec.lift_zero l) as [o i] eqn:Ez. cbn in *.
        unfold CHeapSpec.bind, CHeapSpec.lift_purespec, CHeapSpec.demonic,
          CPureSpec.demonic in *; cbn in *.
        intros v. apply IHa. intros Hl.
        pose proof (lift_zero_sound l ι v Hl) as Hz. rewrite Ez in Hz.
        destruct Hz as [Ho Hi].
        specialize (HP Ho v). cbn in HP.
        rewrite produce_prepend in HP. exact (HP Hi).
      - apply HP; exact I.
    Qed.

    Lemma produce_hoist {Σ} (a : Assertion Σ) ι Φ h :
      CHeapSpec.produce (SHeapSpec.asn_hoist a) ι Φ h -> CHeapSpec.produce a ι Φ h.
    Proof.
      unfold SHeapSpec.asn_hoist. intros H. apply produce_pull.
      destruct SHeapSpec.asn_pull as [l r]. cbn.
      now apply produce_prepend.
    Qed.

    Lemma refine_produce {Σ} (asn : Assertion Σ) :
      ∀ w, ⊢ ℛ⟦RInst (Sub Σ) (Valuation Σ) -> RHeapSpec RUnit⟧
               (CHeapSpec.produce asn) (SHeapSpec.produce (w := w) asn).
    Proof.
      iIntros (w δ sδ) "#rδ %cΦ %sΦ rΦ %ch %sh rh".
      iApply (refine_prop_weaken (CHeapSpec.produce (SHeapSpec.asn_hoist asn) δ cΦ ch)).
      { apply produce_hoist. }
      unfold SHeapSpec.produce.
      iApply (refine_produce_raw (SHeapSpec.asn_hoist asn) w with "rδ rΦ rh").
    Qed.

    #[export] Instance refine_compat_heapspec_produce {Σ} (asn : Assertion Σ) {w} :
      RefineCompat (RNEnv LVar Σ -> RHeapSpec RUnit) (CHeapSpec.produce asn) w (SHeapSpec.produce asn (w := w)) _ :=
      MkRefineCompat (HeapSpec.refine_produce asn w).
    Lemma refine_rescan_pass {w : World} (ag : PathCondition w) :
      ∀ (evs : SHeapSpec.EvList w) cag (K : SCHeap -> Prop) sΦ h sh,
        agrel cag ag ⊢ ℛ⟦□ᵣ(RRescanOut -> RHeap -> ℙ)⟧ (fun cag' h' => ctx_and cag' /\ K h') sΦ -∗
        ℛ⟦RHeap⟧ h sh -∗ ℛ⟦ℙ⟧ (ctx_and cag /\ K h) (SHeapSpec.rescan_pass evs ag sΦ sh).
    Proof.
      induction ag as [|ag IH F]; intros evs [|cag C] K sΦ h sh; cbn [agrel SHeapSpec.rescan_pass].
      - iIntros "_ HΦ Hh".
        iApply (refine_cont_pure_weaken (RA := RRescanOut) _ [ctx] with "HΦ [] Hh"); [auto|]. now cbn.
      - iIntros "[]".
      - iIntros "[]".
      - iIntros "[Hag HC] HΦ Hh". unfold SHeapSpec.bind.
        iApply (refine_prop_weaken (ctx_and cag /\ (C /\ K h))); [cbn; tauto|].
        iApply (IH _ _ (fun h => C /\ K h) with "Hag [HC HΦ] Hh").
        iIntros (w1 θ1) "!>".
        iIntros (cag1 [p [evs1 ag1]]) "Hag1 %h1 %sh1 Hh1". cbn [RSat RRescanOut snd].
        iPoseProof (refine_four with "HΦ") as "HΦ".
        iPoseProof (refine_formula_persist with "HC") as "HC".
        destruct SHeapSpec.ready.
        + iApply (@refine_heapspec_weaken _ _ _ RUnit _ (CHeapSpec.assert_formula C) _
                    (fun _ h2 => ctx_and cag1 /\ K h2) with "[HC] [Hag1 HΦ] Hh1").
          { unfold CHeapSpec.assert_formula, CHeapSpec.lift_purespec, CPureSpec.assert_formula, CPureSpec.assert_pathcondition. cbn. tauto. }
          { now iApply HeapSpec.refine_assert_formula. }
          iIntros (w2 θ2) "!> %u %su _ %h2 %sh2 Hh2".
          iPoseProof (refine_four with "HΦ") as "HΦ".
          iApply (refine_cont_pure_weaken (RA := RRescanOut) _ cag1 with "HΦ [Hag1] Hh2"); [auto|].
          cbn. now iApply agrel_persist.
        + iApply (refine_cont_pure_weaken (RA := RRescanOut) _ (cag1 ▻ C) with "HΦ [Hag1 HC] Hh1"); [cbn; tauto|].
          cbn. iFrame.
    Qed.
    Lemma refine_rescan_fuel (n : nat) :
      ∀ {w : World} (evs : SHeapSpec.EvList w) (ag : PathCondition w) cag (K : SCHeap -> Prop) sΦ h sh,
        agrel cag ag ⊢ ℛ⟦□ᵣ(RAgOut -> RHeap -> ℙ)⟧ (fun cag' h' => ctx_and cag' /\ K h') sΦ -∗
        ℛ⟦RHeap⟧ h sh -∗ ℛ⟦ℙ⟧ (ctx_and cag /\ K h) (SHeapSpec.rescan_fuel n evs ag sΦ sh).
    Proof.
      induction n as [|n IH]; intros w evs ag cag K sΦ h sh; cbn [SHeapSpec.rescan_fuel].
      - iIntros "Hag HΦ Hh".
        iApply (refine_cont_pure_weaken (RA := RAgOut) _ cag with "HΦ [Hag] Hh"); [auto|]. now cbn.
      - iIntros "Hag HΦ Hh". unfold SHeapSpec.bind.
        iApply (refine_rescan_pass with "Hag [HΦ] Hh").
        iIntros (w1 θ1) "!> %cag1 %r Hag1 %h1 %sh1 Hh1".
        destruct r as [p [evs1 ag1]]. cbn [RSat RRescanOut snd].
        iPoseProof (refine_four with "HΦ") as "HΦ".
        destruct p.
        + iApply (IH with "Hag1 HΦ Hh1").
        + iApply (refine_cont_pure_weaken (RA := RAgOut) _ cag1 with "HΦ [Hag1] Hh1"); [auto|]. now cbn.
    Qed.
    Lemma refine_rescan {w : World} (evs : SHeapSpec.EvList w) (ag : PathCondition w) cag (K : SCHeap -> Prop) sΦ h sh :
        agrel cag ag ⊢ ℛ⟦□ᵣ(RAgOut -> RHeap -> ℙ)⟧ (fun cag' h' => ctx_and cag' /\ K h') sΦ -∗
        ℛ⟦RHeap⟧ h sh -∗ ℛ⟦ℙ⟧ (ctx_and cag /\ K h) (SHeapSpec.rescan evs ag sΦ sh).
    Proof. apply refine_rescan_fuel. Qed.
    Lemma refine_assert_all {w : World} (ag : PathCondition w) :
      ∀ cag (K : SCHeap -> Prop) sΦ h sh,
        agrel cag ag ⊢ ℛ⟦□ᵣ(RUnit -> RHeap -> ℙ)⟧ (fun _ h' => K h') sΦ -∗
        ℛ⟦RHeap⟧ h sh -∗ ℛ⟦ℙ⟧ (ctx_and cag /\ K h) (SHeapSpec.assert_all ag sΦ sh).
    Proof.
      induction ag as [|ag IH F]; intros [|cag C] K sΦ h sh; cbn [agrel SHeapSpec.assert_all].
      - iIntros "_ HΦ Hh".
        iApply (refine_cont_pure_weaken (RA := RUnit) _ tt with "HΦ [] Hh"); [cbn; auto|]. now cbn.
      - iIntros "[]".
      - iIntros "[]".
      - iIntros "[Hag HC] HΦ Hh". unfold SHeapSpec.bind.
        iApply (refine_prop_weaken (ctx_and cag /\ (C /\ K h))); [cbn; tauto|].
        iApply (IH _ (fun h => C /\ K h) with "Hag [HC HΦ] Hh").
        iIntros (w1 θ1) "!> %u %su _ %h1 %sh1 Hh1".
        iPoseProof (refine_four with "HΦ") as "HΦ".
        iPoseProof (refine_formula_persist with "HC") as "HC".
        iApply (@refine_heapspec_weaken _ _ _ RUnit _ (CHeapSpec.assert_formula C) _
                  (fun _ h2 => K h2) with "[HC] HΦ Hh1").
        { unfold CHeapSpec.assert_formula, CHeapSpec.lift_purespec, CPureSpec.assert_formula, CPureSpec.assert_pathcondition. cbn. tauto. }
        now iApply HeapSpec.refine_assert_formula.
    Qed.
    Lemma refine_flush {w : World} (evs : SHeapSpec.EvList w) (ag : PathCondition w) cag (K : SCHeap -> Prop) sΦ h sh :
        agrel cag ag ⊢ ℛ⟦□ᵣ(RUnit -> RHeap -> ℙ)⟧ (fun _ h' => K h') sΦ -∗
        ℛ⟦RHeap⟧ h sh -∗ ℛ⟦ℙ⟧ (ctx_and cag /\ K h) (SHeapSpec.flush evs ag sΦ sh).
    Proof.
      iIntros "Hag HΦ Hh". unfold SHeapSpec.flush, SHeapSpec.bind.
      iApply (refine_rescan with "Hag [HΦ] Hh").
      iIntros (w1 θ1) "!> %cag1 %r Hag1 %h1 %sh1 Hh1".
      destruct r as [evs1 ag1]. cbn [RSat RAgOut snd].
      iPoseProof (refine_four with "HΦ") as "HΦ".
      iApply (refine_assert_all with "Hag1 HΦ Hh1").
    Qed.
    (* Pins first (PLAN-consume-scheduler (D)): every asserted pin is an EXTRA
       angelic assert, so the concrete side simply drops it (weakening); no
       relation between the pins and the assertion is needed. *)
    Lemma refine_pin_pass {Σ} (Fs : list (Formula Σ)) :
      ∀ {w : World} (ι : Valuation Σ) (ζ : Sub Σ w) (evs : SHeapSpec.EvList w)
        (ag : PathCondition w) (p : bool) cag (K : SCHeap -> Prop) sΦ h sh,
        ℛ⟦RInst (Sub Σ) (Valuation Σ)⟧ ι ζ ⊢ agrel cag ag -∗
        ℛ⟦□ᵣ(RRescanOut -> RHeap -> ℙ)⟧ (fun cag' h' => ctx_and cag' /\ K h') sΦ -∗
        ℛ⟦RHeap⟧ h sh -∗ ℛ⟦ℙ⟧ (ctx_and cag /\ K h) (SHeapSpec.pin_pass Fs ζ evs ag p sΦ sh).
    Proof.
      induction Fs as [|F Fs IH]; intros w ι ζ evs ag p cag K sΦ h sh; cbn [SHeapSpec.pin_pass].
      all: iIntros "#Hι Hag HΦ Hh".
      - iApply (refine_cont_pure_weaken (RA := RRescanOut) _ cag with "HΦ [Hag] Hh"); [auto|]. now cbn.
      - destruct SHeapSpec.is_pin.
        + unfold SHeapSpec.bind.
          iApply (@refine_heapspec_weaken _ _ _ RUnit _ (CHeapSpec.assert_formula (instprop F ι)) _
                    (fun _ h1 => ctx_and cag /\ K h1) with "[] [Hag HΦ] Hh").
          { unfold CHeapSpec.assert_formula, CHeapSpec.lift_purespec, CPureSpec.assert_formula, CPureSpec.assert_pathcondition. cbn. tauto. }
          { iApply HeapSpec.refine_assert_formula. now iApply refine_instprop_subst. }
          iIntros (w1 θ1) "!> %u %su _ %h1 %sh1 Hh1".
          iPoseProof (refine_four with "HΦ") as "HΦ".
          iApply (IH _ ι with "[] [Hag] HΦ Hh1").
          * rsolve.
          * now iApply agrel_persist.
        + iApply (IH _ ι with "Hι Hag HΦ Hh").
    Qed.
    Lemma refine_pins_first {Σ} (asn : Assertion Σ) {w : World} (ι : Valuation Σ) (ζ : Sub Σ w)
        (evs : SHeapSpec.EvList w) (ag : PathCondition w) (p : bool) cag (K : SCHeap -> Prop) sΦ h sh :
        ℛ⟦RInst (Sub Σ) (Valuation Σ)⟧ ι ζ ⊢ agrel cag ag -∗
        ℛ⟦□ᵣ(RAgOut -> RHeap -> ℙ)⟧ (fun cag' h' => ctx_and cag' /\ K h') sΦ -∗
        ℛ⟦RHeap⟧ h sh -∗ ℛ⟦ℙ⟧ (ctx_and cag /\ K h) (SHeapSpec.pins_first asn ζ evs ag p sΦ sh).
    Proof.
      iIntros "#Hι Hag HΦ Hh". unfold SHeapSpec.pins_first, SHeapSpec.bind.
      iApply (refine_pin_pass with "Hι Hag [HΦ] Hh").
      iIntros (w1 θ1) "!> %cag1 %r Hag1 %h1 %sh1 Hh1".
      destruct r as [p1 [evs1 ag1]]. cbn [RSat RRescanOut snd].
      iPoseProof (refine_four with "HΦ") as "HΦ".
      destruct p1.
      + iApply (refine_rescan with "Hag1 HΦ Hh1").
      + iApply (refine_cont_pure_weaken (RA := RAgOut) _ cag1 with "HΦ [Hag1] Hh1"); [auto|]. now cbn.
    Qed.
    Lemma refine_consume' {Σ} (asn : Assertion Σ) :
      ∀ {w : World} (ι : Valuation Σ) (ζ : Sub Σ w) (evs : SHeapSpec.EvList w) (ag : PathCondition w)
        cag (cΦ : unit -> SCHeap -> Prop) sΦ h sh,
        ℛ⟦RInst (Sub Σ) (Valuation Σ)⟧ ι ζ ⊢ agrel cag ag -∗
        ℛ⟦□ᵣ(RAgOut -> RHeap -> ℙ)⟧ (fun cag' h' => ctx_and cag' /\ cΦ tt h') sΦ -∗
        ℛ⟦RHeap⟧ h sh -∗
        ℛ⟦ℙ⟧ (ctx_and cag /\ CHeapSpec.consume asn ι cΦ h) (SHeapSpec.consume' asn ζ evs ag sΦ sh).
    Proof.
      induction asn; intros w ι ζ evs ag cag cΦ sΦ h sh; cbn [SHeapSpec.consume' CHeapSpec.consume].
      all: iIntros "#Hι Hag HΦ Hh".
      - (* formula *)
        destruct SHeapSpec.ready.
        + unfold SHeapSpec.bind.
          iApply (@refine_heapspec_weaken _ _ _ RUnit _ (CHeapSpec.assert_formula (instprop fml ι)) _
                    (fun _ h1 => ctx_and cag /\ cΦ tt h1) with "[] [Hag HΦ] Hh").
          { unfold CHeapSpec.assert_formula, CHeapSpec.lift_purespec, CPureSpec.assert_formula, CPureSpec.assert_pathcondition. cbn. tauto. }
          { iApply HeapSpec.refine_assert_formula. now iApply refine_instprop_subst. }
          iIntros (w1 θ1) "!> %u %su _ %h1 %sh1 Hh1".
          iPoseProof (refine_four with "HΦ") as "HΦ".
          destruct SHeapSpec.is_pin.
          * iApply (@refine_rescan _ _ _ _ (cΦ tt) with "[Hag] HΦ Hh1"). now iApply agrel_persist.
          * iApply (refine_cont_pure_weaken (RA := RAgOut) _ cag with "HΦ [Hag] Hh1"); [auto|].
            cbn. now iApply agrel_persist.
        + iApply (refine_cont_pure_weaken (RA := RAgOut) _ (cag ▻ instprop fml ι) with "HΦ [Hag] Hh").
          { unfold CHeapSpec.assert_formula, CHeapSpec.lift_purespec, CPureSpec.assert_formula, CPureSpec.assert_pathcondition. cbn. tauto. }
          cbn. iFrame. now iApply refine_instprop_subst.
      - (* chunk *)
        unfold SHeapSpec.bind.
        iApply (@refine_heapspec_weaken _ _ _ RUnit _ (CHeapSpec.consume_chunk (inst c ι)) _
                  (fun u h1 => ctx_and cag /\ cΦ u h1) with "[] [Hag HΦ] Hh").
        { apply CHeapSpec.consume_chunk_and_l. }
        { iApply HeapSpec.refine_consume_chunk_angelic. rsolve. }
        iIntros (w1 θ1) "!> %u %su _ %h1 %sh1 Hh1". destruct u.
        iPoseProof (refine_four with "HΦ") as "HΦ".
        iApply (@refine_rescan _ _ _ _ (cΦ tt) with "[Hag] HΦ Hh1"). now iApply agrel_persist.
      - (* chunk_angelic *)
        unfold SHeapSpec.bind.
        iApply (@refine_heapspec_weaken _ _ _ RUnit _ (CHeapSpec.consume_chunk (inst c ι)) _
                  (fun u h1 => ctx_and cag /\ cΦ u h1) with "[] [Hag HΦ] Hh").
        { apply CHeapSpec.consume_chunk_and_l. }
        { iApply HeapSpec.refine_consume_chunk_angelic. rsolve. }
        iIntros (w1 θ1) "!> %u %su _ %h1 %sh1 Hh1". destruct u.
        iPoseProof (refine_four with "HΦ") as "HΦ".
        iApply (@refine_rescan _ _ _ _ (cΦ tt) with "[Hag] HΦ Hh1"). now iApply agrel_persist.
      - (* pattern_match *)
        unfold SHeapSpec.bind.
        match goal with |- context[CPureSpec.angelic_pattern_match pat ?v] => set (cv := v) end.
        iApply (@refine_heapspec_weaken _ _ _ (RMatchResult pat) _
                  (CHeapSpec.lift_purespec (CPureSpec.angelic_pattern_match pat cv)) _
                  (fun '(existT pc δpc) h1 => ctx_and cag /\ CHeapSpec.consume (rhs pc) (ι ►► δpc) cΦ h1)
                  with "[] [Hag HΦ] Hh").
        { unfold CHeapSpec.bind, CHeapSpec.lift_purespec. rewrite !CPureSpec.wp_angelic_pattern_match.
          destruct (pattern_match_relval pat cv) as [[pc δpc]|];
            [rewrite !option.wp_some | rewrite !option.wp_none]; cbn; tauto. }
        { iApply HeapSpec.refine_lift_purespec. iApply PureSpec.refine_angelic_pattern_match; subst cv; rsolve. }
        iIntros (w1 θ1) "!> %mr %smr Hmr %h1 %sh1 Hh1".
        destruct mr as [pc δpc], smr as [spc sδpc].
        iDestruct "Hmr" as "(%e & #Hmr)"; subst; cbn [eq_rect].
        iPoseProof (refine_four with "HΦ") as "HΦ".
        iApply (refine_pins_first (rhs pc) (ι ►► δpc) _ _ _ _ _
                  (fun h => CHeapSpec.consume (rhs pc) (ι ►► δpc) cΦ h) with "[] [Hag] [HΦ] Hh1").
        { rsolve. }
        { now iApply agrel_persist. }
        iIntros (w2 θ2) "!> %cag2 %r Hag2 %h2 %sh2 Hh2".
        destruct r as [evs2 ag2]. cbn [RSat RAgOut snd].
        iPoseProof (refine_four with "HΦ") as "HΦ".
        iApply (H with "[] Hag2 HΦ Hh2").
        rsolve.
      - (* sep *)
        unfold SHeapSpec.bind.
        iApply (IHasn1 _ ι ζ evs ag cag (fun _ h1 => CHeapSpec.consume asn2 ι cΦ h1) with "Hι Hag [HΦ] Hh").
        iIntros (w1 θ1) "!> %cag1 %r Hag1 %h1 %sh1 Hh1".
        destruct r as [evs1 ag1]. cbn [RSat RAgOut snd].
        iPoseProof (refine_four with "HΦ") as "HΦ".
        iApply (IHasn2 with "[] Hag1 HΦ Hh1"). rsolve.
      - (* or *)
        iDestruct "Hag" as "#Hag". iDestruct "HΦ" as "#HΦ". iDestruct "Hh" as "#Hh".
        unfold SHeapSpec.angelic_binary, SHeapSpec.bind.
        iApply (refine_prop_weaken ((ctx_and cag /\ CHeapSpec.consume asn1 ι cΦ h) \/ (ctx_and cag /\ CHeapSpec.consume asn2 ι cΦ h))).
        { unfold CHeapSpec.angelic_binary, CPureSpec.angelic_binary. cbn. tauto. }
        iApply refine_symprop_angelic_binary.
        + iApply (refine_pins_first asn1 ι ζ _ _ _ _ (fun h => CHeapSpec.consume asn1 ι cΦ h)
                    with "Hι Hag [HΦ] Hh").
          iIntros (w1 θ1) "!> %cag1 %r Hag1 %h1 %sh1 Hh1".
          destruct r as [evs1 ag1]. cbn [RSat RAgOut snd].
          iPoseProof (refine_four with "HΦ") as "HΦ'".
          iApply (IHasn1 with "[] Hag1 HΦ' Hh1"). rsolve.
        + iApply (refine_pins_first asn2 ι ζ _ _ _ _ (fun h => CHeapSpec.consume asn2 ι cΦ h)
                    with "Hι Hag [HΦ] Hh").
          iIntros (w1 θ1) "!> %cag1 %r Hag1 %h1 %sh1 Hh1".
          destruct r as [evs1 ag1]. cbn [RSat RAgOut snd].
          iPoseProof (refine_four with "HΦ") as "HΦ'".
          iApply (IHasn2 with "[] Hag1 HΦ' Hh1"). rsolve.
      - (* exist *)
        unfold SHeapSpec.bind.
        iApply (@refine_heapspec_weaken _ _ _ (RVal τ) _ (CHeapSpec.angelic τ) _
                  (fun t h1 => ctx_and cag /\ CHeapSpec.consume asn ι.[ς∷τ ↦ t] cΦ h1) with "[] [Hag HΦ] Hh").
        { unfold CHeapSpec.bind, CHeapSpec.angelic, CHeapSpec.lift_purespec, CPureSpec.angelic. cbn.
          intros [v [Hc Hv]]; split; [exact Hc|exists v; exact Hv]. }
        { iApply HeapSpec.refine_angelic. }
        iIntros (w1 θ1) "!> %t %st #Ht %h1 %sh1 Hh1".
        iPoseProof (refine_four with "HΦ") as "HΦ".
        iApply (refine_pins_first asn ι.[ς∷τ ↦ t] _ _ _ _ _
                  (fun h => CHeapSpec.consume asn ι.[ς∷τ ↦ t] cΦ h) with "[] [Hag] [HΦ] Hh1").
        { rsolve. }
        { now iApply agrel_persist. }
        iIntros (w2 θ2) "!> %cag2 %r Hag2 %h2 %sh2 Hh2".
        destruct r as [evs2 ag2]. cbn [RSat RAgOut snd].
        iPoseProof (refine_four with "HΦ") as "HΦ".
        iApply (IHasn with "[] Hag2 HΦ Hh2"). rsolve.
      - (* debug *)
        unfold SHeapSpec.debug. iApply refine_symprop_debug.
        iApply (refine_cont_pure_weaken (RA := RAgOut) _ cag with "HΦ [Hag] Hh").
        { unfold CHeapSpec.debug, CHeapSpec.pure. cbn. auto. }
        now cbn.
    Qed.
    Lemma refine_cont_unit_eta {w : World} (cΦ : unit -> SCHeap -> Prop) (sΦ : (□(Unit -> SHeap -> 𝕊)) w) :
      ℛ⟦□ᵣ(RUnit -> RHeap -> ℙ)⟧ cΦ sΦ ⊢ ℛ⟦□ᵣ(RUnit -> RHeap -> ℙ)⟧ (fun _ h => cΦ tt h) sΦ.
    Proof.
      iIntros "H" (w1 θ1) "!> %u %su Hu". destruct u.
      iPoseProof (forgetting_unconditionally_drastic with "H") as "H". cbn.
      iApply ("H" with "Hu").
    Qed.
    Lemma refine_consume_ev {Σ} (asn : Assertion Σ) {w : World} (evs : SHeapSpec.EvList w) :
      ⊢ ℛ⟦RInst (Sub Σ) (Valuation Σ) -> RHeapSpec RUnit⟧ (CHeapSpec.consume asn) (SHeapSpec.consume_ev asn evs).
    Proof.
      iIntros (ι ζ) "#Hι %cΦ %sΦ HΦ %h %sh Hh".
      unfold SHeapSpec.consume_ev, SHeapSpec.bind.
      iApply (refine_prop_weaken (ctx_and [ctx] /\ CHeapSpec.consume asn ι cΦ h)); [cbn; tauto|].
      iApply (refine_pins_first asn ι ζ _ _ _ _ (fun h => CHeapSpec.consume asn ι cΦ h)
                with "Hι [] [HΦ] Hh"); [now cbn|].
      iIntros (w0 θ0) "!> %cag0 %r0 Hag0 %h0 %sh0 Hh0". destruct r0 as [evs0 ag0]. cbn [RSat RAgOut snd].
      iPoseProof (refine_four with "HΦ") as "HΦ".
      iApply (refine_consume' with "[] Hag0 [HΦ] Hh0"); [rsolve|].
      iIntros (w1 θ1) "!> %cag1 %r Hag1 %h1 %sh1 Hh1". destruct r as [evs1 ag1]. cbn [RSat RAgOut snd].
      iPoseProof (refine_four with "HΦ") as "HΦ".
      iPoseProof (refine_cont_unit_eta with "HΦ") as "HΦ".
      iApply (refine_flush with "Hag1 HΦ Hh1").
    Qed.
    Lemma refine_consume {Σ} (asn : Assertion Σ) :
      ∀ w, ⊢ ℛ⟦RInst (Sub Σ) (Valuation Σ) -> RHeapSpec RUnit⟧ (CHeapSpec.consume asn) (SHeapSpec.consume asn (w := w)).
    Proof. intros w. exact (refine_consume_ev asn nil). Qed.

    #[export] Instance refine_compat_heapspec_consume_ev {Σ} (asn : Assertion Σ) {w} (evs : SHeapSpec.EvList w) :
      RefineCompat (RNEnv LVar Σ -> RHeapSpec RUnit) (CHeapSpec.consume asn) w (SHeapSpec.consume_ev asn evs) _ :=
      MkRefineCompat (refine_consume_ev asn evs).

    #[export] Instance refine_compat_heapspec_consume {Σ} (asn : Assertion Σ) {w} :
      RefineCompat (RNEnv LVar Σ -> RHeapSpec RUnit) (CHeapSpec.consume asn) w (SHeapSpec.consume asn (w := w)) _ :=
      MkRefineCompat (HeapSpec.refine_consume asn w).

    Lemma refine_read_register {τ} (reg : 𝑹𝑬𝑮 τ) {w} :
      ⊢ ℛ⟦RHeapSpec (RVal τ)⟧ (CHeapSpec.read_register reg) (SHeapSpec.read_register reg (w := w)).
    Proof.
      iIntros (Φ sΦ) "rΦ %ch %sh rh".
      unfold CHeapSpec.read_register, SHeapSpec.read_register.
      iApply (PureSpec.refine_read_register with "rh").
      iIntros (w1 θ1) "!> %vh %svh  Hvh".
      destruct vh as [v h2].
      destruct svh as [sv sh2].
      iDestruct "Hvh" as "[Hv Hh2]".
      now iApply ("rΦ" with "Hv").
    Qed.

    #[export] Instance refine_compat_heapspec_read_register {τ} (r : 𝑹𝑬𝑮 τ) {w} :
      RefineCompat (RHeapSpec (RVal τ)) (CHeapSpec.read_register r) w (SHeapSpec.read_register r (w := w)) _ :=
      MkRefineCompat (HeapSpec.refine_read_register r).

    Lemma refine_write_register {τ} (reg : 𝑹𝑬𝑮 τ) {w} :
      ⊢ ℛ⟦RVal τ -> RHeapSpec (RVal τ)⟧ (CHeapSpec.write_register reg) (SHeapSpec.write_register reg (w := w)).
    Proof.
      iIntros (v sv) "rv %Φ %sΦ rΦ %h %sh rh".
      unfold CHeapSpec.write_register, SHeapSpec.write_register.
      iApply (PureSpec.refine_write_register with "rv rh").
      iIntros (w1 θ1) "!> %vh %svh Hvh".
      destruct vh as [v2 h2].
      destruct svh as [sv2 sh2].
      iDestruct "Hvh" as "[Hv2 Hh2]".
      now iApply ("rΦ" with "Hv2").
    Qed.

    #[export] Instance refine_compat_heapspec_write_register {τ} (r : 𝑹𝑬𝑮 τ) {w} :
      RefineCompat (RVal τ -> RHeapSpec (RVal τ)) (CHeapSpec.write_register r) w (SHeapSpec.write_register r (w := w)) _ :=
      MkRefineCompat (HeapSpec.refine_write_register r).

    Import PureSpec.
    Lemma refine_call_contract {Δ τ} (c : SepContract Δ τ) {w} :
      ⊢  ℛ⟦RInst (SStore Δ) (CStore Δ) -> RHeapSpec (RVal τ)⟧
        (CHeapSpec.call_contract c) (SHeapSpec.call_contract c (w := w)).
    Proof.
      iIntros (cδ sδ) "#rδ". destruct c as [lvars pats req res ens]; cbn; rsolve.
      rewrite !forgetting_trans. iModIntro. iModIntro. rsolve.
    Qed.

    #[export] Instance refine_compat_call_contract {Δ τ} (c : SepContract Δ τ) {w} :
      RefineCompat (RInst (SStore Δ) (CStore Δ) -> RHeapSpec (RVal τ))
        (CHeapSpec.call_contract c) w (SHeapSpec.call_contract c (w := w)) _ :=
      MkRefineCompat (refine_call_contract _).

    Lemma refine_call_lemma {Δ} (lem : Lemma Δ) w :
      ⊢ ℛ⟦RInst (SStore Δ) (CStore Δ) -> RHeapSpec RUnit⟧
          (CHeapSpec.call_lemma lem) (SHeapSpec.call_lemma lem (w := w)).
    Proof.
      iIntros (cδ sδ) "#rδ". destruct lem as [lvars pats req ens]; cbn; rsolve.
      rewrite !forgetting_trans. iModIntro; rsolve.
    Qed.

    #[export] Instance refine_compat_call_lemma {Δ} (lem : Lemma Δ) w :
      RefineCompat (RInst (SStore Δ) (CStore Δ) -> RHeapSpec RUnit)
          (CHeapSpec.call_lemma lem) w (SHeapSpec.call_lemma lem (w := w)) _ :=
      MkRefineCompat (refine_call_lemma _ _).
  End HeapSpec.

End RefinementMonadsOn.

(* Local Variables: *)
(* proof-omit-proofs-option: t *)
(* End: *)
