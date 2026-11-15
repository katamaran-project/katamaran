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
  Strings.String.
From Equations Require Import
  Equations.
From Katamaran Require Import
  Prelude
  Base
  Syntax.Assertions
  Syntax.Chunks
  Syntax.Predicates
  Symbolic.Propositions
  Symbolic.UnifLogic
  Symbolic.Solver
  Symbolic.Worlds.

Import ctx.notations.
Import env.notations.

#[local] Set Implicit Arguments.

Module Type SymbolicMonadsOn (Import B : Base) (Import P : PredicateKit B)
  (Import W : WorldsMixin B P)
  (Import SK : SolverKit B P W)
  (Import SP : SymPropOn B P W)
  (Import UL : UnifLogicOn B P W)
  (Import LSP : LogSymPropOn B P W SP UL)
  (Import GS : GenericSolverOn B P W SK SP UL LSP)
  (Import A : AssertionsOn B P W).

  Import ModalNotations.
  #[local] Open Scope modal.

  #[local] Hint Extern 2 (Persistent (WTerm ?σ)) =>
    refine (@persistent_subst (STerm σ) (@SubstTerm σ)) : typeclass_instances.
  #[local] Hint Extern 2 (Persistent (fun w : World => NamedEnv (Term (wctx w)) ?Γ)) =>
    refine (@persistent_subst (fun Σ : LCtx => NamedEnv (Term Σ) Γ) _) : typeclass_instances.

  Section DebugInfo.

    Import option.notations.

    Record DebugAsn (Σ : LCtx) : Type :=
      MkDebugAsn
        { (* debug_asn_program_context        : PCtx; *)
          debug_asn_pathcondition          : PathCondition Σ;
          (* debug_asn_localstore             : SStore debug_asn_program_context Σ; *)
          debug_asn_heap                   : SHeap Σ;
        }.

    #[export] Instance SubstDebugAsn : Subst DebugAsn :=
      fun Σ0 d Σ1 ζ01 =>
        match d with
        | MkDebugAsn pc (* δ *) h =>
          MkDebugAsn (subst pc ζ01) (* (subst δ ζ01) *) (subst h ζ01)
        end.

    #[export] Instance SubstLawsDebugAsn : SubstLaws DebugAsn.
    Proof.
      constructor.
      - intros ? []; cbn; now rewrite ?subst_sub_id.
      - intros ? ? ? ? ? []; cbn; now rewrite ?subst_sub_comp.
    Qed.

    #[export] Instance OccursCheckDebugAsn : OccursCheck DebugAsn :=
      fun Σ x xIn d =>
        match d with
        | MkDebugAsn pc (* δ *) h =>
            pc' <- occurs_check xIn pc ;;
            (* δ'  <- occurs_check xIn δ ;; *)
            h'  <- occurs_check xIn h ;;
            Some (MkDebugAsn pc' (* δ' *) h')
        end.

    Record DebugConsumeChunk (Σ : LCtx) : Type :=
      MkDebugConsumeChunk
        { (* debug_consume_chunk_program_context        : PCtx; *)
          debug_consume_chunk_pathcondition          : PathCondition Σ;
          (* debug_consume_chunk_localstore             : SStore debug_consume_chunk_program_context Σ; *)
          debug_consume_chunk_heap                   : SHeap Σ;
          debug_consume_chunk_chunk                  : Chunk Σ;
        }.

    #[export] Instance SubstDebugConsumeChunk : Subst DebugConsumeChunk :=
      fun Σ0 d Σ1 ζ01 =>
        match d with
        | MkDebugConsumeChunk pc (* δ *) h c =>
            MkDebugConsumeChunk (subst pc ζ01) (* (subst δ ζ01) *) (subst h ζ01) (subst c ζ01)
        end.

    #[export] Instance SubstLawsDebugConsumeChunk : SubstLaws DebugConsumeChunk.
    Proof.
      constructor.
      - intros ? []; cbn; now rewrite ?subst_sub_id.
      - intros ? ? ? ? ? []; cbn; now rewrite ?subst_sub_comp.
    Qed.

    #[export] Instance OccursCheckDebugConsumeChunk : OccursCheck DebugConsumeChunk :=
      fun Σ x xIn d =>
        match d with
        | MkDebugConsumeChunk pc (* δ *) h c =>
            pc' <- occurs_check xIn pc ;;
            (* δ'  <- occurs_check xIn δ ;; *)
            h'  <- occurs_check xIn h ;;
            c'  <- occurs_check xIn c ;;
            Some (MkDebugConsumeChunk pc' (* δ' *) h'  c')
        end.

    Record DebugReadRegister (Σ : LCtx) : Type :=
      MkDebugReadRegister
        { debug_read_register_pathcondition : PathCondition Σ;
          debug_read_register_heap          : SHeap Σ;
          debug_read_register_type          : Ty;
          debug_read_register_register      : 𝑹𝑬𝑮 debug_read_register_type;
        }.

    #[export] Instance SubstDebugReadRegister : Subst DebugReadRegister :=
      fun Σ0 d Σ1 ζ01 =>
        match d with
        | MkDebugReadRegister pc h r =>
            MkDebugReadRegister (subst pc ζ01) (subst h ζ01) r
        end.

    #[export] Instance SubstLawsDebugReadRegister : SubstLaws DebugReadRegister.
    Proof.
      constructor.
      - intros ? []; cbn; now rewrite ?subst_sub_id.
      - intros ? ? ? ? ? []; cbn; now rewrite ?subst_sub_comp.
    Qed.

    #[export] Instance OccursCheckDebugReadRegister : OccursCheck DebugReadRegister :=
      fun Σ x xIn d =>
        match d with
        | MkDebugReadRegister pc h r =>
            pc' <- occurs_check xIn pc ;;
            h'  <- occurs_check xIn h ;;
            Some (MkDebugReadRegister pc' h' r)
        end.

    Record DebugWriteRegister (Σ : LCtx) : Type :=
      MkDebugWriteRegister
        { debug_write_register_pathcondition : PathCondition Σ;
          debug_write_register_heap          : SHeap Σ;
          debug_write_register_type          : Ty;
          debug_write_register_register      : 𝑹𝑬𝑮 debug_write_register_type;
          debug_write_register_value         : Term Σ debug_write_register_type;
        }.

    #[export] Instance SubstDebugWriteRegister : Subst DebugWriteRegister :=
      fun Σ0 d Σ1 ζ01 =>
        match d with
        | MkDebugWriteRegister pc h r t =>
            MkDebugWriteRegister (subst pc ζ01) (subst h ζ01) r (subst t ζ01)
        end.

    #[export] Instance SubstLawsDebugWriteRegister : SubstLaws DebugWriteRegister.
    Proof.
      constructor.
      - intros ? []; cbn; now rewrite ?subst_sub_id.
      - intros ? ? ? ? ? []; cbn; now rewrite ?subst_sub_comp.
    Qed.

    #[export] Instance OccursCheckDebugWriteRegister : OccursCheck DebugWriteRegister :=
      fun Σ x xIn d =>
        match d with
        | MkDebugWriteRegister pc h r t =>
            pc' <- occurs_check xIn pc ;;
            h'  <- occurs_check xIn h ;;
            t'  <- occurs_check xIn t ;;
            Some (MkDebugWriteRegister pc' h' r t')
        end.

    Record DebugString (Σ : LCtx) : Type :=
      MkDebugString
        { debug_string_pathcondition : PathCondition Σ;
          debug_string_message       : string;
        }.

    #[export] Instance SubstDebugString : Subst DebugString :=
      fun Σ0 d Σ1 ζ01 =>
        match d with
        | MkDebugString pc s =>
            MkDebugString (subst pc ζ01) s
        end.

    #[export] Instance SubstLawsDebugString : SubstLaws DebugString.
    Proof.
      constructor.
      - intros ? []; cbn; now rewrite ?subst_sub_id.
      - intros ? ? ? ? ? []; cbn; now rewrite ?subst_sub_comp.
    Qed.

    #[export] Instance OccursCheckDebugString : OccursCheck DebugString :=
      fun Σ x xIn d =>
        match d with
        | MkDebugString pc s =>
            pc' <- occurs_check xIn pc ;;
            Some (MkDebugString pc' s)
        end.

    Record DebugAssertFormula (Σ : LCtx) : Type :=
      MkDebugAssertFormula
        { debug_assert_formula_pathcondition   : PathCondition Σ;
          debug_assert_formula_heap            : SHeap Σ;
          debug_assert_formula_formula         : Formula Σ;
        }.

    #[export] Instance SubstDebugAssertFormula : Subst DebugAssertFormula :=
      fun Σ0 d Σ1 ζ01 =>
        match d with
        | MkDebugAssertFormula pc h fml =>
          MkDebugAssertFormula (subst pc ζ01) (subst h ζ01) (subst fml ζ01)
        end.

    #[export] Instance SubstLawsDebugAssertFormula : SubstLaws DebugAssertFormula.
    Proof.
      constructor.
      - intros ? []; cbn; now rewrite ?subst_sub_id.
      - intros ? ? ? ? ? []; cbn; now rewrite ?subst_sub_comp.
    Qed.

    #[export] Instance OccursCheckDebugAssertFormula : OccursCheck DebugAssertFormula :=
      fun Σ x xIn d =>
        match d with
        | MkDebugAssertFormula pc h fml =>
            pc' <- occurs_check xIn pc ;;
            h'  <- occurs_check xIn h ;;
            fml'  <- occurs_check xIn fml ;;
            Some (MkDebugAssertFormula pc' h' fml')
        end.

  End DebugInfo.

  Definition SPureSpec (A : TYPE) : TYPE :=
    □(A -> 𝕊) -> 𝕊.

  Module SPureSpec.

    Definition run : ⊢ SPureSpec Unit -> 𝕊 :=
      fun w m => m (fun w1 θ1 _ => SymProp.block).

    Definition pure {A : TYPE} : ⊢ A -> SPureSpec A :=
      fun w0 a Φ => T Φ a.

    Definition bind {A B} :
      ⊢ SPureSpec A -> □(A -> SPureSpec B) -> SPureSpec B :=
      fun w0 m f Φ => m (fun w1 ω01 a1 => f w1 ω01 a1 (four Φ ω01)).
    #[global] Arguments bind {A B} [w] m f _ /.

    Module Import notations.
      Notation "⟨ θ ⟩ ' x <- ma ;; mb" :=
        (bind ma (fun _ θ x => mb))
          (at level 80, x pattern,
             ma at next level, mb at level 200,
               right associativity).
      Notation "⟨ θ ⟩ x <- ma ;; mb" :=
        (bind ma (fun _ θ x => mb))
          (at level 80, x at next level,
             ma at next level, mb at level 200,
               right associativity).
      Notation "x ⟨ θ ⟩" := (persist x θ).
    End notations.

    Definition block {A} : ⊢ SPureSpec A :=
      fun w Φ => SymProp.block.
    #[global] Arguments block {A w}.
    Definition error {A} : ⊢ AMessage -> SPureSpec A :=
      fun w msg Φ => SymProp.error msg.

    Definition angelic (x : option LVar) : ⊢ ∀ σ, SPureSpec (STerm σ) :=
      fun w σ Φ =>
        let y := fresh_lvar w x in
        SymProp.angelicv
          (y∷σ) (Φ (wsnoc w (y∷σ)) acc_snoc_right (@term_var _ y σ ctx.in_zero)).
    #[global] Arguments angelic x [w] σ Φ : rename.

    Definition demonic (x : option LVar) : ⊢ ∀ σ, SPureSpec (STerm σ) :=
      fun w σ Φ =>
        let y := fresh_lvar w x in
        SymProp.demonicv
          (y∷σ) (Φ (wsnoc w (y∷σ)) acc_snoc_right (@term_var _ y σ ctx.in_zero)).
    #[global] Arguments demonic x [w] σ Φ : rename.

    Definition angelic_ctx {N : Set} (n : N -> LVar) :
      ⊢ ∀ Δ : NCtx N Ty, SPureSpec (fun w => NamedEnv (Term w) Δ) :=
      fix rec {w} Δ {struct Δ} :=
        match Δ with
        | []%ctx => pure []%env
        | Γ ▻ x∷σ => ⟨ ω1 ⟩ tΔ <- rec Γ;;
                     ⟨ ω2 ⟩ tσ <- angelic (Some (n x)) σ ;;
                     pure (tΔ⟨ω2⟩ ► (x∷σ ↦ tσ))
        end.
    #[global] Arguments angelic_ctx {N} n [w] Δ : rename.

    Definition demonic_ctx {N : Set} (n : N -> LVar) :
      ⊢ ∀ Δ : NCtx N Ty, SPureSpec (fun w => NamedEnv (Term w) Δ) :=
      fix rec {w} Δ {struct Δ} :=
        match Δ with
        | []%ctx  => pure []%env
        | Δ ▻ x∷σ => ⟨ ω1 ⟩ tΔ <- rec Δ;;
                     ⟨ ω2 ⟩ tσ <- demonic (Some (n x)) σ;;
                     pure (tΔ⟨ω2⟩ ► (x∷σ ↦ tσ))
        end%ctx.
    #[global] Arguments demonic_ctx {_} n [w] Δ : rename.

    Definition assert_pathcondition :
      ⊢ AMessage -> PathCondition -> SPureSpec Unit :=
      fun w msg C POST =>
        match combined_solver w C with
        | Some (existT w1 (ν, C1)) =>
            (* Assert variable equalities and the residual constraints *)
            SymProp.assert_triangular msg ν
              (fun msg' =>
                 SymProp.assert_pathcondition_without_solver msg' C1
                   (* Run POST in the world with the variable and residual *)
                   (* formulas included. This is a critical piece of code *)
                   (* since this is the place where we really meaningfully *)
                   (* change the world. We changed the type of *)
                   (* assume_pathcondition_without_solver just to not forget *)
                   (* adding the new path constraints. *)
                   (POST (wpathcondition w1 C1)
                      (acc_triangular ν ∘ acc_pathcondition_right w1 C1) tt))
        | None =>
            (* The new path constraints are inconsistent with the old path
               constraints. *)
            SymProp.error msg
        end.

    Definition assume_pathcondition :
      ⊢ PathCondition -> SPureSpec Unit :=
      fun w C POST =>
        match combined_solver w C with
        | Some (existT w1 (ν, C1)) =>
            (* Assume variable equalities and the residual constraints *)
            SymProp.assume_triangular ν
              (SymProp.assume_pathcondition_without_solver C1
                 (* Critical code. Like for assert_pathcondition. *)
                 (POST (wpathcondition w1 C1)
                    (acc_triangular ν ∘ acc_pathcondition_right w1 C1) tt))
        | None =>
            (* The new path constraints are inconsistent with the old path *)
            (* constraints. *)
            SymProp.block
        end.

    Definition assert_formula :
      ⊢ AMessage -> Formula -> SPureSpec Unit :=
      fun w0 msg fml0 =>
        assert_pathcondition msg (ctx.nil ▻ fml0 ).
    Definition assume_formula :
      ⊢ Formula -> SPureSpec Unit :=
      fun w F => assume_pathcondition ([ctx] ▻ F).

    Definition angelic_binary {A} :
      ⊢ SPureSpec A -> SPureSpec A -> SPureSpec A :=
      fun w m1 m2 POST =>
        SymProp.angelic_binary (m1 POST) (m2 POST).
    Definition demonic_binary {A} :
      ⊢ SPureSpec A -> SPureSpec A -> SPureSpec A :=
      fun w m1 m2 POST =>
        SymProp.demonic_binary (m1 POST) (m2 POST).

    Definition angelic_list' {A} :
      ⊢ A -> WList A -> SPureSpec A :=
      fun w =>
        fix rec d xs :=
        match xs with
        | nil        => pure d
        | cons x xs  => angelic_binary (pure d) (rec x xs)
        end.
    #[global] Arguments angelic_list' {A} [w].

    Definition angelic_list {A} :
      ⊢ AMessage -> WList A -> SPureSpec A :=
      fun w msg xs =>
        match xs with
        | nil        => error msg
        | cons x xs  => angelic_list' x xs
        end.

    Definition demonic_list' {A} :
      ⊢ A -> WList A -> SPureSpec A :=
      fun w =>
        fix rec d xs :=
        match xs with
        | nil        => pure d
        | cons x xs  => demonic_binary (pure d) (rec x xs)
        end.

    Definition demonic_list {A} :
      ⊢ WList A -> SPureSpec A :=
      fun w xs =>
        match xs with
        | nil        => block
        | cons x xs  => demonic_list' x xs
        end.

    Definition angelic_finite F `{finite.Finite F} :
      ⊢ AMessage -> SPureSpec ⌜F⌝ :=
      fun w msg => angelic_list msg (finite.enum F).
    #[global] Arguments angelic_finite F {_ _ w}.

    Definition demonic_finite F `{finite.Finite F} :
      ⊢ SPureSpec ⌜F⌝ :=
      fun w => demonic_list (finite.enum F).
    #[global] Arguments demonic_finite F {_ _ w}.

    Definition assertSecLeak {σ} :
      ⊢ AMessage -> WTerm σ -> SPureSpec Unit :=
      fun w msg t =>
        assert_formula msg (formula_secLeak t).

    Definition assumeSecLeak {σ} :
      ⊢ WTerm σ -> SPureSpec Unit :=
      fun w t => assume_formula (formula_secLeak t).

    Section PatternMatching.

      Context {N : Set} (n : N -> LVar).

      Definition angelic_pattern_match' {σ} (pat : Pattern (N:=N) σ) :
        ⊢ AMessage -> WTerm σ -> SPureSpec (SMatchResult pat) :=
        fun w0 msg t =>
          ⟨ θ ⟩ _ <- assertSecLeak msg t ;;
          ⟨ θ1 ⟩ pc <- angelic_finite (PatternCase pat) msg⟨θ⟩ ;;
          ⟨ θ2 ⟩ ts <- angelic_ctx n (PatternCaseCtx pc) ;;
          let θ12 := θ ∘ θ1 ∘ θ2 in
          ⟨ θ3 ⟩ _  <- assert_formula (persist msg θ12)
                         (formula_propeq
                            (pattern_match_term_reverse pat pc ts)
                            t⟨θ12⟩);;
          pure (A := SMatchResult pat) (existT pc ts⟨θ3⟩).
      #[global] Arguments angelic_pattern_match' {σ} pat [w].

      Definition angelic_pattern_match :
        forall {σ} (pat : Pattern (N:=N) σ),
          ⊢ AMessage -> WTerm σ -> SPureSpec (SMatchResult pat) :=
        fix angelic {σ} (pat : Pattern (N:=N) σ) {w0} msg {struct pat} :
          WTerm σ w0 -> SPureSpec (SMatchResult pat) w0 :=
          match pat as p0 in Pattern σ0
                return WTerm σ0 w0 -> SPureSpec (SMatchResult p0) w0 with
          | pat_var x =>
              fun scr => pure (A := SMatchResult (pat_var x)) (existT tt [env].[x∷_ ↦ scr])
          (* pat_pair is NON-UNIQUE (a coinciding component makes the raw payload
             contaminated, e.g. NonSyncVal b b vs SyncVal b), so it cannot be
             fast-pathed under method Y — fall through to the secLeak fallback. *)
          | pat_unit => fun scr => pure (A := SMatchResult pat_unit) (existT tt [env])
          | pat_union U p =>
              fun scr =>
                match term_get_union scr with
                | Some (existT K scr') =>
                    ⟨ θ1 ⟩ res <- angelic (p K) msg scr' ;;
                    match res with
                    | existT pc δpc =>
                        pure (A := SMatchResult (pat_union U p)) (existT (existT K pc) δpc)
                    end
                | None => angelic_pattern_match' (pat_union U p) msg scr
                end
          | p0 => fun scr => angelic_pattern_match' p0 msg scr
          end.

        (* fix angelic (σ : Ty) (pat : Pattern σ) {w0} msg {struct pat} : *)
        (*   WTerm σ w0 -> SPureSpec (SMatchResult pat) w0 := *)
        (*   match pat with *)
        (*   | pat_var x => *)
        (*       fun scr => *)
        (*         pure *)
        (*           (A := SMatchResult (pat_var x)) *)
        (*           (existT tt [env].[x∷_ ↦ scr]) *)
        (*   | pat_bool => *)
        (*       fun scr => *)
        (*         match term_get_val scr with *)
        (*         | Some v => pure (A := SMatchResult pat_bool) *)
        (*                       (existT v [env]) *)
        (*         | None => angelic_pattern_match' _ msg scr *)
        (*         end *)
        (*   (* | pat_list _ _ _ => *) *)
        (*   (*     fun scr => *) *)
        (*   (*       angelic_pattern_match' _ msg scr *) *)
        (*   | pat_pair x y => *)
        (*       fun scr => *)
        (*         match term_get_pair scr with *)
        (*         | Some (tl, tr) => *)
        (*             pure (A := SMatchResult (pat_pair x y)) *)
        (*               (existT tt [env].[x∷_ ↦ tl].[y∷_ ↦ tr]) *)
        (*         | None => angelic_pattern_match' _ msg scr *)
        (*         end *)
        (*   (* | pat_sum _ _ _ _ => *) *)
        (*   (*     fun scr => *) *)
        (*   (*       match term_get_sum scr with *) *)
        (*   (*       | Some (inl tl) => pure (A := SMatchResult (pat_sum _ _ _ _)) *) *)
        (*   (*                            (existT true [env].[_∷_ ↦ tl]) *) *)
        (*   (*       | Some (inr tr) => pure (A := SMatchResult (pat_sum _ _ _ _)) *) *)
        (*   (*                            (existT false [env].[_∷_ ↦ tr]) *) *)
        (*   (*       | None => angelic_pattern_match' _ msg scr *) *)
        (*   (*       end *) *)
        (*   | pat_unit => *)
        (*       fun scr => *)
        (*         pure (A := SMatchResult pat_unit) (existT tt [env]) *)
        (*   (* | pat_enum E => *) *)
        (*   (*     fun scr => *) *)
        (*   (*       match term_get_val scr with *) *)
        (*   (*       | Some v => pure (A := SMatchResult (pat_enum E)) *) *)
        (*   (*                     (existT v [env]) *) *)
        (*   (*       | None => angelic_pattern_match' _ msg scr *) *)
        (*   (*       end *) *)
        (*   | pat_bvec_split _ _ _ _ => *)
        (*       fun scr => *)
        (*         angelic_pattern_match' _ msg scr *)
        (*   (* | pat_bvec_exhaustive m => *) *)
        (*   (*     fun scr => *) *)
        (*   (*       match term_get_val scr with *) *)
        (*   (*       | Some v => pure (A := SMatchResult (pat_bvec_exhaustive m)) *) *)
        (*   (*                     (existT v [env]) *) *)
        (*   (*       | None => angelic_pattern_match' _ msg scr *) *)
        (*   (*       end *) *)
        (*   (* | pat_tuple p => *) *)
        (*   (*     fun scr => *) *)
        (*   (*       match term_get_tuple scr with *) *)
        (*   (*       | Some a => pure (A := SMatchResult (pat_tuple p)) *) *)
        (*   (*                     (existT tt (tuple_pattern_match_env p a)) *) *)
        (*   (*       | None => angelic_pattern_match' (pat_tuple p) msg scr *) *)
        (*   (*       end *) *)
        (*   (* | pat_record R Δ p => *) *)
        (*   (*     fun scr => *) *)
        (*   (*       match term_get_record scr with *) *)
        (*   (*       | Some a => pure (A := SMatchResult (pat_record R Δ p)) *) *)
        (*   (*                     (existT tt (record_pattern_match_env p a)) *) *)
        (*   (*       | None => angelic_pattern_match' (pat_record R Δ p) msg scr *) *)
        (*   (*       end *) *)
        (*   (* | pat_union U p => *) *)
        (*   (*     fun scr => *) *)
        (*   (*       match term_get_union scr with *) *)
        (*   (*       | Some (existT K scr') => *) *)
        (*   (*           ⟨ θ1 ⟩ res <- angelic (unionk_ty U K) (p K) msg scr' ;; *) *)
        (*   (*           match res with *) *)
        (*   (*           | existT pc δpc => *) *)
        (*   (*               pure (A := SMatchResult (pat_union U p)) *) *)
        (*   (*                 (existT (existT K pc) δpc) *) *)
        (*   (*           end *) *)
        (*   (*       | None => angelic_pattern_match' (pat_union U p) msg scr *) *)
        (*   (*       end *) *)
        (*   end. *)
      #[global] Arguments angelic_pattern_match {σ} pat [w].

      Definition demonic_pattern_match' {σ} (pat : Pattern (N:=N) σ) :
        ⊢ WTerm σ -> SPureSpec (SMatchResult pat) :=
        fun w0 t =>
          ⟨ θ ⟩ _ <- assertSecLeak (amsg.mk
                                      {| debug_string_pathcondition := wco _;
                                        debug_string_message       :=
                                          "Pattern matched term is not secLeak";
                                      |}) t ;;
          ⟨ θ1 ⟩ pc <- demonic_finite (PatternCase pat) ;;
          ⟨ θ2 ⟩ ts <- demonic_ctx n (PatternCaseCtx pc) ;;
          let θ12 := θ ∘ θ1 ∘ θ2 in
          ⟨ θ3 ⟩ _  <- assume_formula
                         (formula_propeq
                            (pattern_match_term_reverse pat pc ts)
                            t⟨θ12⟩);;
          pure (A := SMatchResult pat) (existT pc ts⟨θ3⟩).
      #[global] Arguments demonic_pattern_match' {σ} pat [w].

      Definition demonic_pattern_match :
        forall {σ} (pat : Pattern (N:=N) σ),
          ⊢ WTerm σ -> SPureSpec (SMatchResult pat) :=
        fix demonic {σ} (pat : Pattern (N:=N) σ) {w0} {struct pat} :
          WTerm σ w0 -> SPureSpec (SMatchResult pat) w0 :=
          match pat as p0 in Pattern σ0
                return WTerm σ0 w0 -> SPureSpec (SMatchResult p0) w0 with
          | pat_var x =>
              fun scr => pure (A := SMatchResult (pat_var x)) (existT tt [env].[x∷_ ↦ scr])
          (* pat_pair is NON-UNIQUE (a coinciding component makes the raw payload
             contaminated, e.g. NonSyncVal b b vs SyncVal b), so it cannot be
             fast-pathed under method Y — fall through to the secLeak fallback. *)
          | pat_unit => fun scr => pure (A := SMatchResult pat_unit) (existT tt [env])
          | pat_union U p =>
              fun scr =>
                match term_get_union scr with
                | Some (existT K scr') =>
                    ⟨ θ1 ⟩ res <- demonic (p K) scr' ;;
                    match res with
                    | existT pc δpc =>
                        pure (A := SMatchResult (pat_union U p)) (existT (existT K pc) δpc)
                    end
                | None => demonic_pattern_match' (pat_union U p) scr
                end
          | p0 => fun scr => demonic_pattern_match' p0 scr
          end.
      #[global] Arguments demonic_pattern_match {σ} pat [w].

      (* Definition new_pattern_match_regular {σ} (pat : Pattern (N:=N) σ) : *)
      (*   ⊢ STerm σ -> SPureSpec (SMatchResult pat) := *)
      (*   fun w0 scr POST => *)
      (*     SymProp.pattern_match scr (freshen_pattern n w0 pat) *)
      (*       (fun pc : PatternCase _ => *)
      (*          let w1 : World   := wmatch w0 scr _ pc in *)
      (*          let r1 : w0 ⊒ w1 := acc_match_right pc in *)
      (*          POST w1 r1 *)
      (*            (existT *)
      (*               (unfreshen_patterncase n w0 pat pc) *)
      (*               (unfreshen_patterncaseenv n pat pc (sub_cat_right _)))). *)
      (* #[global] Arguments new_pattern_match_regular {σ} pat [w] t. *)

      (* Definition new_pattern_match_var {σ} (x : LVar) (pat : Pattern (N:=N) σ) : *)
      (*   ⊢ ctx.In (x∷σ) -> SPureSpec (SMatchResult pat) := *)
      (*   fun w0 xIn POST => *)
      (*     let pat' := freshen_pattern n w0 pat in *)
      (*     SymProp.pattern_match_var x pat' *)
      (*       (fun pc : PatternCase _ => *)
      (*          POST (wmatchvar w0 xIn pat' pc) (acc_matchvar_right pc) *)
      (*            (existT *)
      (*               (unfreshen_patterncase n w0 pat pc) *)
      (*               (unfreshen_patterncaseenv (D := Term (wmatchvar w0 xIn pat' pc)) n pat pc (wmatchvar_patternvars pc)))). *)
      (* #[global] Arguments new_pattern_match_var [σ x] pat [w] xIn : rename. *)

      (* Definition new_pattern_match' {σ} (pat : Pattern (N:=N) σ) : *)
      (*   ⊢ STerm σ -> SPureSpec (SMatchResult pat) := *)
      (*   fun w0 scr => *)
      (*     match scr with *)
      (*     | @term_var _ x σ xIn => fun pat => new_pattern_match_var pat xIn *)
      (*     | t => fun pat => new_pattern_match_regular pat t *)
      (*     end pat. *)
      (* #[global] Arguments new_pattern_match' {σ} pat [w] t. *)

      (* Definition new_pattern_match {σ} (pat : Pattern (N:=N) σ) : *)
      (*   ⊢ WTerm σ -> SPureSpec (SMatchResult pat) := *)
      (*   fun w0 : World => *)
      (*     match pat as p in (Pattern t) *)
      (*           return (forall _ : Term (wctx w0) t, *)
      (*                      SPureSpec (@SMatchResult N t p) w0) with *)
      (*     | pat_var x       => fun scr => pure (existT tt [env].[x∷_ ↦ scr]) *)
      (*     | pat_bool        => *)
      (*         fun scr => match term_get_val scr with *)
      (*                    | Some a => pure (existT a [env]) *)
      (*                    | None => new_pattern_match' pat_bool scr *)
      (*                    end *)
      (*     (* | pat_list σ x y  => *) *)
      (*     (*     fun scr => new_pattern_match' (pat_list σ x y) scr *) *)
      (*     | pat_pair x y    => *)
      (*         fun scr => *)
      (*           match term_get_pair scr with *)
      (*           | Some (a, b) => pure (existT tt [env].[x∷_ ↦ a].[y∷_ ↦ b]) *)
      (*           | None        => new_pattern_match' (pat_pair x y) scr *)
      (*           end *)
      (*     (* | pat_sum σ τ x y => *) *)
      (*     (*     fun scr => match term_get_sum scr with *) *)
      (*     (*                | Some (inl a) => pure (existT true [env].[x∷σ ↦ a]) *) *)
      (*     (*                | Some (inr b) => pure (existT false [env].[y∷τ ↦ b]) *) *)
      (*     (*                | None => new_pattern_match' (pat_sum σ τ x y) scr *) *)
      (*     (*                end *) *)
      (*     | pat_unit        => fun _ => pure (existT tt [env]) *)
      (*     (* | pat_enum E      => *) *)
      (*     (*     fun scr => match term_get_val scr with *) *)
      (*     (*                | Some a => pure (existT a [env]) *) *)
      (*     (*                | None => new_pattern_match' (pat_enum E) scr *) *)
      (*     (*                end *) *)
      (*     | pat_bvec_split m k x y => *)
      (*         fun scr => new_pattern_match' (pat_bvec_split m k x y) scr *)
      (*     | pat_bvec_exhaustive m => *)
      (*         fun scr => *)
      (*           match term_get_val scr with *)
      (*           | Some a => pure (existT a [env]) *)
      (*           | None => new_pattern_match' (pat_bvec_exhaustive m) scr *)
      (*           end *)
      (*     (* | @pat_tuple _ σs Δ p => *) *)
      (*     (*     fun scr => *) *)
      (*     (*       match term_get_tuple scr with *) *)
      (*     (*       | Some a => pure (existT tt (tuple_pattern_match_env p a)) *) *)
      (*     (*       | None => new_pattern_match' (pat_tuple p) scr *) *)
      (*     (*       end *) *)
      (*     (* | pat_record R Δ p => *) *)
      (*     (*     fun scr => *) *)
      (*     (*       match term_get_record scr with *) *)
      (*     (*       | Some a => pure (existT tt (record_pattern_match_env p a)) *) *)
      (*     (*       | None => new_pattern_match' (pat_record R Δ p) scr *) *)
      (*     (*       end *) *)
      (*     (* | pat_union U p => *) *)
      (*     (*     fun scr => *) *)
      (*     (*       match term_get_union scr with *) *)
      (*     (*       | Some (existT K scr') => *) *)
      (*     (*           ⟨ θ1 ⟩ '(existT pc ts) <- @new_pattern_match _ (p K) _ scr' ;; *) *)
      (*     (*           pure (@existT (PatternCase (pat_union U p)) *) *)
      (*     (*                   (fun pc => NamedEnv (Term _) (PatternCaseCtx pc)) *) *)
      (*     (*                   (existT (P := fun K => PatternCase (p K)) K pc) ts) *) *)
      (*     (*       | None => new_pattern_match' (pat_union U p) scr *) *)
      (*     (*       end *) *)
      (*     end. *)
      (* #[global] Arguments new_pattern_match {σ} pat [w]. *)

    End PatternMatching.

    Definition debug {A} : ⊢ AMessage -> SPureSpec A -> SPureSpec A :=
      fun w msg m Φ => SymProp.debug msg (m Φ).

    Equations(noeqns) assert_eq_env :
      let E Δ := fun w : World => Env (Term w) Δ in
      ⊢ ∀ Δ : Ctx Ty, AMessage -> E Δ -> E Δ -> SPureSpec Unit :=
    assert_eq_env msg env.nil          env.nil            := pure tt;
    assert_eq_env msg (env.snoc δ _ t) (env.snoc δ' _ t') :=
      ⟨ θ ⟩ _ <- assert_eq_env msg δ δ' ;;
      assert_formula (persist msg θ) (formula_propeq t t')⟨θ⟩.

    Equations(noeqns) assert_eq_nenv {N} :
      let E Δ := fun w : World => NamedEnv (Term w) Δ in
      ⊢ ∀ Δ : NCtx N Ty, AMessage -> E Δ -> E Δ -> SPureSpec Unit :=
    assert_eq_nenv msg env.nil          env.nil            := pure tt;
    assert_eq_nenv msg (env.snoc δ _ t) (env.snoc δ' _ t') :=
      ⟨ θ ⟩ _ <- assert_eq_nenv msg δ δ' ;;
      assert_formula (persist msg θ) (formula_propeq t t')⟨θ⟩.

    Definition assert_eq_chunk : ⊢ AMessage -> Chunk -> Chunk -> □(SPureSpec Unit) :=
      fix assert_eq w0 msg c1 c2 w1 θ1 {struct c1} :=
        match c1 , c2 with
        | chunk_user p1 vs1 , chunk_user p2 vs2 =>
            match eq_dec p1 p2 with
            | left e => assert_eq_env (persist msg θ1)
                          (eq_rect p1 (fun p => Env (Term w1) (𝑯_Ty p)) vs1⟨θ1⟩ p2 e)
                          (persist (A := fun w => (fun Σ => Env (Term Σ) _) (wctx w)) vs2 θ1)
            | right _ => error msg⟨θ1⟩
            end
        | chunk_ptsreg r1 v1 , chunk_ptsreg r2 v2 =>
            match eq_dec_het r1 r2 with
            | left e => assert_formula (persist msg θ1)
                          (formula_propeq (eq_rect _ (Term w1) v1⟨θ1⟩ _ (f_equal projT1 e)) v2⟨θ1⟩)
            | right _ => error msg⟨θ1⟩
            end
        | chunk_conj c11 c12 , chunk_conj c21 c22 =>
            ⟨ θ2 ⟩ _ <- assert_eq _ msg c11 c21 w1 θ1 ;;
            assert_eq _ msg c12 c22 _ (θ1 ∘ θ2)
        | chunk_wand c11 c12 , chunk_wand c21 c22 =>
            ⟨ θ2 ⟩ _ <- assert_eq _ msg c11 c21 w1 θ1 ;;
            assert_eq _ msg c12 c22 _ (θ1 ∘ θ2)
        | _ , _ => error msg⟨θ1⟩
        end.

    Definition replay_aux :
      forall {Σ} (s : 𝕊 Σ), ⊢ Sub Σ -> SPureSpec Unit :=
      fix replay {Σ} s {w0} δ {struct s} :=
        match s with
        | SymProp.angelic_binary o1 o2 =>
            SPureSpec.angelic_binary (replay o1 δ) (replay o2 δ)
        | SymProp.demonic_binary o1 o2 =>
            SPureSpec.demonic_binary (replay o1 δ) (replay o2 δ)
        | SymProp.block => block
        | SymProp.error msg =>
            error (subst msg δ)
        | SymProp.assertk fml msg k =>
            ⟨ θ ⟩ _ <- assert_formula (subst msg δ) (subst fml δ) ;;
            replay k (persist δ θ)
        | SymProp.assumek fml k =>
            ⟨ θ ⟩ _ <- assume_formula (subst fml δ) ;;
            replay k (persist δ θ)
        | SymProp.angelicv b k =>
            ⟨ θ ⟩ t <- angelic (Some (name b)) (type b) ;;
            replay k (env.snoc (persist δ θ) b t)
        | SymProp.demonicv b k =>
            ⟨ θ ⟩ t <- demonic (Some (name b)) (type b) ;;
            replay k (env.snoc (persist δ θ) b t)
        | SymProp.assert_vareq x t msg k =>
            let ζ    := sub_shift (b:=x∷_) _ in
            let msg  := subst msg ζ in
            let fml  := formula_propeq (subst t ζ) (term_var x) in
            ⟨ θ ⟩ _ <- assert_formula (subst msg δ) (subst fml δ) ;;
            replay k (env.remove (x∷_) δ⟨θ⟩ _)
        | SymProp.assume_vareq x t k =>
            let ζ    := sub_shift (b:=x∷_) _ in
            let fml  := formula_propeq (subst t ζ) (term_var x) in
            ⟨ θ ⟩ _ <- assume_formula (subst fml δ) ;;
            replay k (env.remove (x∷_) δ⟨θ⟩ _)
        (* No formula: the drop imposes no constraint, it only projects δ. *)
        | SymProp.dropk x k =>
            replay k (env.remove (x∷_) δ _)
        (* | SymProp.pattern_match s pat rhs => *)
        (*     (* FIXME *) *)
        (*     (* ⟨ θ ⟩ '(existT pc δpc) <- new_pattern_match id pat (subst s δ) ;; *) *)
        (*     (* replay (rhs pc) (persist δ θ ►► δpc) *) *)
        (*     error (amsg.mk *)
        (*              {| debug_string_pathcondition := wco _; *)
        (*                 debug_string_message       := *)
        (*                   "NOT IMPLEMENTED: replay_aux.pattern_match"; *)
        (*              |}) *)
        (* | SymProp.pattern_match_var x pat rhs => *)
        (*     (* FIXME *) *)
        (*     (* ⟨ θ ⟩ '(existT pc δpc) <- new_pattern_match id pat (subst (term_var x) δ) ;; *) *)
        (*     (* replay (rhs pc) (env.remove _ (δ⟨θ⟩ ►► δpc) _) *) *)
        (*     error (amsg.mk *)
        (*              {| debug_string_pathcondition := wco _; *)
        (*                 debug_string_message       := *)
        (*                   "NOT IMPLEMENTED: replay_aux.pattern_match_var"; *)
        (*              |}) *)
        | SymProp.debug msg k =>
            debug (subst msg δ) (replay k δ)
        (* Public binders: un-fuse, i.e. replay as the plain binder followed
           by the secLeak assertion / assumption that fuse_pub removed. *)
        | SymProp.angelicv_pub b k =>
            ⟨ θ ⟩ t <- angelic (Some (name b)) (type b) ;;
            ⟨ θ2 ⟩ _ <- assert_formula amsg.empty (formula_secLeak t) ;;
            replay k (persist (env.snoc (persist δ θ) b t) θ2)
        | SymProp.demonicv_pub b k =>
            ⟨ θ ⟩ t <- demonic (Some (name b)) (type b) ;;
            ⟨ θ2 ⟩ _ <- assume_formula (formula_secLeak t) ;;
            replay k (persist (env.snoc (persist δ θ) b t) θ2)
        end.

    Definition replay : ⊢ 𝕊 -> 𝕊 :=
      fun w P => run (replay_aux P (sub_id w)).

    Definition produce_chunk :
      ⊢ Chunk -> SHeap -> SPureSpec SHeap :=
      fun w0 c h => pure (cons (peval_chunk c) h).

    Definition consume_chunk : ⊢ Chunk -> SHeap -> SPureSpec SHeap :=
      fun w0 c h =>
        let c1 := peval_chunk c in
        match try_consume_chunk_exact h c1 with
        | Some h' => pure h'
        | None =>
            match try_consume_chunk_precise h c1 with
            | Some (h', Fs) =>
                ⟨ θ ⟩ _ <-
                  assert_pathcondition
                    (amsg.mk
                       {| debug_consume_chunk_pathcondition := wco _;
                          debug_consume_chunk_heap := h;
                          debug_consume_chunk_chunk := c1;
                       |})
                    Fs ;;
                pure h'⟨θ⟩
            | None =>
                error
                  (amsg.mk
                     {| debug_consume_chunk_pathcondition := wco _;
                        debug_consume_chunk_heap := h;
                        debug_consume_chunk_chunk := c1;
                     |})
            end
        end.

    Definition consume_chunk_angelic : ⊢ Chunk -> SHeap -> SPureSpec SHeap :=
      fun w0 c h =>
        let c1 := peval_chunk c in
        match try_consume_chunk_exact h c1 with
        | Some h' => pure h'
        | None =>
            match try_consume_chunk_precise h c1 with
            | Some (h', Fs) =>
                ⟨ θ ⟩ _ <-
                  assert_pathcondition
                    (amsg.mk
                       {| debug_consume_chunk_pathcondition := wco _;
                          debug_consume_chunk_heap := h;
                          debug_consume_chunk_chunk := c1;
                       |})
                    Fs ;;
                pure h'⟨θ⟩
            | None =>
                ⟨ θ2 ⟩ '(c',h') <-
                  angelic_list
                    (A := Pair Chunk SHeap)
                    (amsg.mk
                       {| debug_consume_chunk_pathcondition := wco _;
                          debug_consume_chunk_heap := h ;
                          debug_consume_chunk_chunk := c1;
                       |})
                    (heap_extractions h) ;;
                let c2 := c1⟨θ2⟩ in
                ⟨ θ3 ⟩ _ <-
                  assert_eq_chunk
                    (amsg.mk
                       {| debug_consume_chunk_pathcondition := wco _;
                          debug_consume_chunk_heap := persist (A := SHeap) h θ2;
                          debug_consume_chunk_chunk := c2;
                       |})
                    c2 c' acc_refl ;;
                pure (persist (A := SHeap) h' θ3)
            end
          end.

    Definition read_register {τ} (reg : 𝑹𝑬𝑮 τ) :
      ⊢ SHeap -> SPureSpec (Pair (STerm τ) SHeap) :=
      fun w h =>
        match find_chunk_ptsreg_precise reg h with
        | Some (t', h') => pure (t', cons (chunk_ptsreg reg t') h')
        | None => error (amsg.mk (MkDebugReadRegister (wco w) h reg))
        end.

    Definition write_register {τ} (reg : 𝑹𝑬𝑮 τ) :
      ⊢ WTerm τ -> SHeap -> SPureSpec (Pair (STerm τ) SHeap) :=
      fun w t h =>
        match find_chunk_ptsreg_precise reg h with
        | Some (_, h') => pure (t, cons (chunk_ptsreg reg t) h')
        | None => error (amsg.mk (MkDebugWriteRegister (wco w) h reg t))
        end.

    (* ================================================================== *)
    (* CONTINUATION EXTENSIONALITY (2026-08-28).                           *)
    (*                                                                    *)
    (* `PExt m` says: m produces the same tree from pointwise-equal        *)
    (* continuations.  With functional extensionality this would be free;  *)
    (* it is proved combinator-by-combinator instead because this project  *)
    (* admits exactly two axioms (Machine.pure_decode, Base.mmioenv), both *)
    (* DOMAIN axioms, and funext is a logical one that could not be        *)
    (* confined -- it would surface in all fourteen end theorems.          *)
    (*                                                                    *)
    (* WHY IT IS NEEDED: the dead-logical-variable drop (PLAN-dropk.md).   *)
    (* A dropk node's forward accessibility carries a WITNESS term, and the *)
    (* soundness proof must move between the witness read off the          *)
    (* valuation (which makes the fibre inhabited, so `assuming` does not   *)
    (* go vacuous) and the fixed witness baked into the tree.  Those two    *)
    (* give pointwise-equal continuations, never syntactically equal ones,  *)
    (* and the executor consumes its continuation as a FUNCTION argument.   *)
    (* See PLAN-dropk.md §16.                                              *)
    (* ================================================================== *)
    Definition PExt {A} {w : World} (m : SPureSpec A w) : Prop :=
      forall (P1 P2 : (□(A -> 𝕊))%modal w),
        (forall w' (th : Acc w w') (a : A w'), P1 w' th a = P2 w' th a) ->
        m P1 = m P2.

    Lemma pext_bind {A B} {w : World} (m : SPureSpec A w)
        (f : (□(A -> SPureSpec B))%modal w) :
      PExt m -> (forall w' (th : Acc w w') (a : A w'), PExt (f w' th a)) ->
      PExt (bind m f).
    Proof.
      intros Hm Hf P1 P2 HP. unfold bind.
      apply Hm. intros w' th a. apply Hf. intros w'' th'' a''. unfold four. apply HP.
    Qed.

    Lemma pext_angelic {w : World} (x : option LVar) (σ : Ty) :
      PExt (angelic x σ (w := w)).
    Proof. intros P1 P2 HP. unfold angelic. cbn. now rewrite HP. Qed.

    Lemma pext_demonic {w : World} (x : option LVar) (σ : Ty) :
      PExt (demonic x σ (w := w)).
    Proof. intros P1 P2 HP. unfold demonic. cbn. now rewrite HP. Qed.

    (* The solver-backed case, and the one that looked hardest.  It is five
       lines: the residual `fun msg' => ...` binder does NOT capture the
       continuation's occurrence, so a plain `rewrite HP` still fires under it. *)
    Lemma pext_assert_pathcondition {w : World} msg (C : PathCondition w) :
      PExt (assert_pathcondition msg C).
    Proof.
      intros P1 P2 HP. unfold assert_pathcondition.
      destruct (combined_solver w C) as [[w1 [ζ C1]]|]; [|reflexivity].
      cbn. f_equal. f_equal. now rewrite HP.
    Qed.

    Lemma pext_assume_pathcondition {w : World} (C : PathCondition w) :
      PExt (assume_pathcondition C).
    Proof.
      intros P1 P2 HP. unfold assume_pathcondition.
      destruct (combined_solver w C) as [[w1 [ζ C1]]|]; cbn; now rewrite ?HP.
    Qed.

    Lemma pext_pure {A} {w : World} (a : A w) : PExt (pure a).
    Proof. intros P1 P2 HP. unfold pure, T. apply HP. Qed.

    Lemma pext_block {A} {w : World} : PExt (block (A := A) (w := w)).
    Proof. intros P1 P2 HP. reflexivity. Qed.

    Lemma pext_error {A} {w : World} (msg : AMessage w) : PExt (error (A := A) msg).
    Proof. intros P1 P2 HP. reflexivity. Qed.

    Lemma pext_angelic_binary {A} {w : World} (m1 m2 : SPureSpec A w) :
      PExt m1 -> PExt m2 -> PExt (angelic_binary m1 m2).
    Proof.
      intros H1 H2 P1 P2 HP. unfold angelic_binary.
      f_equal; [apply H1|apply H2]; exact HP.
    Qed.

    Lemma pext_demonic_binary {A} {w : World} (m1 m2 : SPureSpec A w) :
      PExt m1 -> PExt m2 -> PExt (demonic_binary m1 m2).
    Proof.
      intros H1 H2 P1 P2 HP. unfold demonic_binary.
      f_equal; [apply H1|apply H2]; exact HP.
    Qed.

    Lemma pext_debug {A} {w : World} msg (m : SPureSpec A w) :
      PExt m -> PExt (debug msg m).
    Proof. intros Hm P1 P2 HP. unfold debug. f_equal. now apply Hm. Qed.

    Lemma pext_assert_formula {w : World} msg (fml : Formula w) :
      PExt (assert_formula msg fml).
    Proof. intros P1 P2 HP. unfold assert_formula. now apply pext_assert_pathcondition. Qed.

    Lemma pext_assume_formula {w : World} (fml : Formula w) :
      PExt (assume_formula fml).
    Proof. intros P1 P2 HP. unfold assume_formula. now apply pext_assume_pathcondition. Qed.

    Lemma pext_angelic_list' {A} {w : World} (d : A w) (xs : list (A w)) :
      PExt (angelic_list' d xs).
    Proof.
      revert d. induction xs as [|x xs IH]; intros d; cbn.
      - intros P1 P2 HP. apply HP.
      - apply pext_angelic_binary; [apply pext_pure | apply IH].
    Qed.

    Lemma pext_angelic_list {A} {w : World} msg (xs : list (A w)) :
      PExt (angelic_list msg xs).
    Proof.
      destruct xs as [|x xs]; cbn; [apply pext_error | apply pext_angelic_list'].
    Qed.

    Lemma pext_demonic_list' {A} {w : World} (d : A w) (xs : list (A w)) :
      PExt (demonic_list' d xs).
    Proof.
      revert d. induction xs as [|x xs IH]; intros d; cbn.
      - intros P1 P2 HP. apply HP.
      - apply pext_demonic_binary; [apply pext_pure | apply IH].
    Qed.

    Lemma pext_demonic_list {A} {w : World} (xs : list (A w)) :
      PExt (demonic_list xs).
    Proof.
      destruct xs as [|x xs]; cbn; [apply pext_block | apply pext_demonic_list'].
    Qed.

    Lemma pext_angelic_finite {w : World} F `{finite.Finite F} msg :
      PExt (angelic_finite (w := w) F msg).
    Proof. unfold angelic_finite. apply pext_angelic_list. Qed.

    Lemma pext_demonic_finite {w : World} F `{finite.Finite F} :
      PExt (demonic_finite (w := w) F).
    Proof. unfold demonic_finite. apply pext_demonic_list. Qed.

    Lemma pext_angelic_ctx {N : Set} (nf : N -> LVar) {w : World} (Δ : NCtx N Ty) :
      PExt (angelic_ctx nf (w := w) Δ).
    Proof.
      revert w. induction Δ as [|Δ IH [x σ]]; intros w; cbn.
      - apply pext_pure.
      - apply pext_bind; [apply IH|]. intros w1 th1 tD.
        apply pext_bind; [apply pext_angelic|]. intros w2 th2 ts. apply pext_pure.
    Qed.

    Lemma pext_demonic_ctx {N : Set} (nf : N -> LVar) {w : World} (Δ : NCtx N Ty) :
      PExt (demonic_ctx nf (w := w) Δ).
    Proof.
      revert w. induction Δ as [|Δ IH [x σ]]; intros w; cbn.
      - apply pext_pure.
      - apply pext_bind; [apply IH|]. intros w1 th1 tD.
        apply pext_bind; [apply pext_demonic|]. intros w2 th2 ts. apply pext_pure.
    Qed.

    Lemma pext_assertSecLeak {σ} {w : World} msg (t : WTerm σ w) :
      PExt (assertSecLeak msg t).
    Proof. unfold assertSecLeak. apply pext_assert_formula. Qed.

    Lemma pext_assumeSecLeak {σ} {w : World} (t : WTerm σ w) :
      PExt (assumeSecLeak t).
    Proof. unfold assumeSecLeak. apply pext_assume_formula. Qed.

    Section PExtPatternMatching.
      Context {N : Set} (nf : N -> LVar).

      Lemma pext_demonic_pattern_match' {σ} (pat : Pattern (N:=N) σ)
          {w : World} (t : WTerm σ w) :
        PExt (demonic_pattern_match' nf pat t).
      Proof.
        unfold demonic_pattern_match'.
        apply pext_bind; [apply pext_assertSecLeak|]. intros w1 th1 _.
        apply pext_bind; [apply pext_demonic_finite|]. intros w2 th2 pc.
        apply pext_bind; [apply pext_demonic_ctx|]. intros w3 th3 ts.
        apply pext_bind; [apply pext_assume_formula|]. intros w4 th4 _.
        apply pext_pure.
      Qed.

      Lemma pext_angelic_pattern_match' {σ} (pat : Pattern (N:=N) σ)
          {w : World} msg (t : WTerm σ w) :
        PExt (angelic_pattern_match' nf pat msg t).
      Proof.
        unfold angelic_pattern_match'.
        apply pext_bind; [apply pext_assertSecLeak|]. intros w1 th1 _.
        apply pext_bind; [apply pext_angelic_finite|]. intros w2 th2 pc.
        apply pext_bind; [apply pext_angelic_ctx|]. intros w3 th3 ts.
        apply pext_bind; [apply pext_assert_formula|]. intros w4 th4 _.
        apply pext_pure.
      Qed.

      Lemma pext_demonic_pattern_match {σ} (pat : Pattern (N:=N) σ) :
        forall {w : World} (t : WTerm σ w), PExt (demonic_pattern_match nf pat t).
      Proof.
        induction pat; intros w t; cbn.
        all: try apply pext_demonic_pattern_match'.
        all: try apply pext_pure.
        destruct (term_get_union t) as [[K t']|]; [|apply pext_demonic_pattern_match'].
        apply pext_bind; [apply H|]. intros w1 th1 [pc dpc]. apply pext_pure.
      Qed.

      Lemma pext_angelic_pattern_match {σ} (pat : Pattern (N:=N) σ) :
        forall {w : World} msg (t : WTerm σ w),
          PExt (angelic_pattern_match nf pat msg t).
      Proof.
        induction pat; intros w msg t; cbn.
        all: try apply pext_angelic_pattern_match'.
        all: try apply pext_pure.
        destruct (term_get_union t) as [[K t']|]; [|apply pext_angelic_pattern_match'].
        apply pext_bind; [apply H|]. intros w1 th1 [pc dpc]. apply pext_pure.
      Qed.
    End PExtPatternMatching.

    (* `destruct (env.view E2)` per BRANCH, not as one combined intro pattern:
       once Delta is fixed by the induction the view type has a single
       constructor, so `as [|E2 t2]` is rejected for wrong arity. *)
    Lemma pext_assert_eq_env {w : World} (Δ : Ctx Ty) msg (E1 E2 : Env (Term w) Δ) :
      PExt (assert_eq_env msg E1 E2).
    Proof.
      induction E1 as [|Δ E1 IH σ t].
      - destruct (env.view E2). cbn. apply pext_pure.
      - destruct (env.view E2) as [E2 t2]. cbn.
        apply pext_bind; [apply IH|]. intros w1 th1 _. apply pext_assert_formula.
    Qed.

    Lemma pext_assert_eq_nenv {N} {w : World} (Δ : NCtx N Ty) msg
        (E1 E2 : NamedEnv (Term w) Δ) :
      PExt (assert_eq_nenv msg E1 E2).
    Proof.
      induction E1 as [|Δ E1 IH σ t].
      - destruct (env.view E2). cbn. apply pext_pure.
      - destruct (env.view E2) as [E2 t2]. cbn.
        apply pext_bind; [apply IH|]. intros w1 th1 _. apply pext_assert_formula.
    Qed.

    (* assert_eq_chunk is □-valued, and its target world is IMPLICIT -- write
       `assert_eq_chunk msg c1 c2 th1`, not `... c2 w1 th1`. *)
    Lemma pext_assert_eq_chunk {w0 : World} msg (c1 : Chunk w0) :
      forall (c2 : Chunk w0) {w1 : World} (th1 : Acc w0 w1),
        PExt (assert_eq_chunk msg c1 c2 th1).
    Proof.
      induction c1; intros c2 w1 th1; destruct c2; cbn.
      all: try apply pext_error.
      - destruct (eq_dec p p0); [apply pext_assert_eq_env | apply pext_error].
      - destruct (eq_dec_het r r0); [apply pext_assert_formula | apply pext_error].
      - apply pext_bind; [apply IHc1_1|]. intros w2 th2 _. apply IHc1_2.
      - apply pext_bind; [apply IHc1_1|]. intros w2 th2 _. apply IHc1_2.
    Qed.

    Lemma pext_produce_chunk {w : World} (c : Chunk w) (h : SHeap w) :
      PExt (produce_chunk c h).
    Proof. unfold produce_chunk. apply pext_pure. Qed.

    Lemma pext_consume_chunk {w : World} (c : Chunk w) (h : SHeap w) :
      PExt (consume_chunk c h).
    Proof.
      unfold consume_chunk.
      destruct (try_consume_chunk_exact h (peval_chunk c)) as [h'|]; [apply pext_pure|].
      destruct (try_consume_chunk_precise h (peval_chunk c)) as [[h' Fs]|];
        [|apply pext_error].
      apply pext_bind; [apply pext_assert_pathcondition|].
      intros w1 th1 _. apply pext_pure.
    Qed.

    Lemma pext_consume_chunk_angelic {w : World} (c : Chunk w) (h : SHeap w) :
      PExt (consume_chunk_angelic c h).
    Proof.
      unfold consume_chunk_angelic.
      destruct (try_consume_chunk_exact h (peval_chunk c)) as [h'|]; [apply pext_pure|].
      destruct (try_consume_chunk_precise h (peval_chunk c)) as [[h' Fs]|].
      - apply pext_bind; [apply pext_assert_pathcondition|].
        intros w1 th1 _. apply pext_pure.
      - apply pext_bind; [apply pext_angelic_list|]. intros w1 th1 [c' h''].
        apply pext_bind; [apply pext_assert_eq_chunk|]. intros w2 th2 _. apply pext_pure.
    Qed.

    Lemma pext_read_register {τ} (reg : 𝑹𝑬𝑮 τ) {w : World} (h : SHeap w) :
      PExt (read_register reg h).
    Proof.
      unfold read_register.
      destruct (find_chunk_ptsreg_precise reg h) as [[t' h']|];
        [apply pext_pure|apply pext_error].
    Qed.

    Lemma pext_write_register {τ} (reg : 𝑹𝑬𝑮 τ) {w : World} (t : STerm τ w)
        (h : SHeap w) :
      PExt (write_register reg t h).
    Proof.
      unfold write_register.
      destruct (find_chunk_ptsreg_precise reg h) as [[t' h']|];
        [apply pext_pure|apply pext_error].
    Qed.

    (* NOT covered, deliberately: replay_aux / replay / run.  They sit at the
       top of the VC pipeline, not inside the executor's continuation flow, so
       the drop never needs them.  Add them only if that changes. *)

  End SPureSpec.
  Export (hints) SPureSpec.

  Definition SHeapSpec (A : TYPE) : TYPE :=
    □(A -> SHeap -> 𝕊) -> SHeap -> 𝕊.

  Module SHeapSpec.

    Definition run : ⊢ SHeapSpec Unit -> 𝕊 :=
      fun w m => m (fun w1 θ1 _ h1 => SymProp.block) List.nil.

    Definition lift_purespec {A} : ⊢ SPureSpec A -> SHeapSpec A :=
      fun w0 m Φ h0 =>
        m (fun w1 ω01 a1 => Φ w1 ω01 a1 (persist h0 ω01)).

    Definition pure {A} : ⊢ A -> SHeapSpec A :=
      fun w a Φ h => T Φ a h.

    Definition bind {A B} : ⊢ SHeapSpec A -> □(A -> SHeapSpec B) -> SHeapSpec B :=
      fun w m f Φ => m (fun w1 θ1 a1 => f w1 θ1 a1 (four Φ θ1)).

    Module Import notations.
      Notation "⟨ ω ⟩ ' x <- ma ;; mb" :=
        (bind ma (fun _ ω x => mb))
          (at level 80, x pattern,
             ma at next level, mb at level 200,
               right associativity).
      Notation "⟨ ω ⟩ x <- ma ;; mb" :=
        (bind ma (fun _ ω x => mb))
          (at level 80, x at next level,
             ma at next level, mb at level 200,
               right associativity).
      Notation "x ⟨ ω ⟩" := (persist x ω).
    End notations.

    Definition error {A} : ⊢ (SHeap -> AMessage) -> SHeapSpec A :=
      fun w msg Φ h => SymProp.error (msg h).

    Definition angelic (x : option LVar) : ⊢ ∀ σ, SHeapSpec (STerm σ) :=
      fun w σ => lift_purespec (SPureSpec.angelic x σ).
    #[global] Arguments angelic x [w] σ Φ : rename.
    Definition demonic (x : option LVar) : ⊢ ∀ σ, SHeapSpec (STerm σ) :=
      fun w σ => lift_purespec (SPureSpec.demonic x σ).
    #[global] Arguments demonic x [w] σ Φ : rename.

    Definition angelic_ctx {N : Set} (n : N -> LVar) :
      ⊢ ∀ Δ : NCtx N Ty, SHeapSpec (fun w => NamedEnv (Term w) Δ) :=
    fun w Δ => lift_purespec (SPureSpec.angelic_ctx n Δ).
    #[global] Arguments angelic_ctx {N} n [w] Δ : rename.

    Definition demonic_ctx {N : Set} (n : N -> LVar) :
      ⊢ ∀ Δ : NCtx N Ty, SHeapSpec (fun w => NamedEnv (Term w) Δ) :=
    fun w Δ => lift_purespec (SPureSpec.demonic_ctx n Δ).
    #[global] Arguments demonic_ctx {N} n [w] Δ : rename.

    Definition angelic_binary {A} : ⊢ SHeapSpec A -> SHeapSpec A -> SHeapSpec A :=
      fun w m1 m2 Φ h =>
        SymProp.angelic_binary (m1 Φ h) (m2 Φ h).
    Definition demonic_binary {A} : ⊢ SHeapSpec A -> SHeapSpec A -> SHeapSpec A :=
      fun w m1 m2 Φ h =>
        SymProp.demonic_binary (m1 Φ h) (m2 Φ h).

    Definition debug {A} : ⊢ (SHeap -> AMessage) -> SHeapSpec A -> SHeapSpec A :=
      fun w msg m Φ h => SymProp.debug (msg h) (m Φ h).

    Definition assert_formula :
      ⊢ (SHeap -> AMessage) -> Formula -> SHeapSpec Unit :=
      fun w msg C Φ h =>
        SPureSpec.assert_formula (msg h) C
          (fun w1 θ1 x => Φ w1 θ1 x h⟨θ1⟩).
    Definition assume_formula :
      ⊢ Formula -> SHeapSpec Unit :=
      fun w fml => lift_purespec (@SPureSpec.assume_formula w fml).

    Definition produce_chunk : ⊢ Chunk -> SHeapSpec Unit :=
      fun w0 c Φ h => SPureSpec.produce_chunk c h
                        (fun w1 θ1 => Φ w1 θ1 tt).
    Definition consume_chunk : ⊢ Chunk -> SHeapSpec Unit :=
      fun w0 c Φ h => SPureSpec.consume_chunk c h
                        (fun w1 θ1 => Φ w1 θ1 tt).
    Definition consume_chunk_angelic : ⊢ Chunk -> SHeapSpec Unit :=
      fun w0 c Φ h => SPureSpec.consume_chunk_angelic c h
                        (fun w1 θ1 => Φ w1 θ1 tt).

    Definition read_register {τ} (reg : 𝑹𝑬𝑮 τ) : ⊢ SHeapSpec (WTerm τ) :=
      fun w0 Φ h => SPureSpec.read_register reg h
                      (fun w1 θ1 '(t,h') => Φ w1 θ1 t h').
    #[global] Arguments read_register {τ} reg {w}.

    Definition write_register {τ} (reg : 𝑹𝑬𝑮 τ) :
      ⊢ WTerm τ -> SHeapSpec (WTerm τ) :=
      fun w0 t Φ h => SPureSpec.write_register reg t h
                        (fun w1 θ1 '(t',h') => Φ w1 θ1 t' h').

    (* ================================================================== *)
    (* HOIST `secLeak` IN PRODUCE (PLAN-consume-scheduler Phase 2).        *)
    (*                                                                    *)
    (* Before producing, every `formula_secLeak` is moved to the front of  *)
    (* its `∗`-spine (leaving `formula_true` behind) and lifted out of an  *)
    (* `asn.exist` whose binder it does not mention.  It is never moved    *)
    (* out of an `or` or `pattern_match` branch, but is hoisted inside     *)
    (* each branch.  Why: the solver's linear rule S2 (`pick_pref`)        *)
    (* chooses which variable an assumed equation eliminates from the       *)
    (* secLeak facts known WHEN the equation is assumed; hoisting makes     *)
    (* that choice independent of where a contract author wrote the        *)
    (* `secLeak`.  Soundness needs produce to commute with an assumed       *)
    (* proposition, which is why the concrete produce BLOCKS (instead of    *)
    (* failing) on a branch-disagreeing pattern match                       *)
    (* (CPureSpec.demonic_pattern_match_blk).                               *)
    (* ================================================================== *)
    Definition asn_prepend {Σ} (l : list (Formula Σ)) (r : Assertion Σ) : Assertion Σ :=
      List.fold_right (fun F acc => asn.sep (asn.formula F) acc) r l.

    (* Split off the formulas that do not mention the innermost binder,
       strengthened into the outer context. *)
    Fixpoint lift_zero {Σ b} (l : list (Formula (Σ ▻ b))) :
      list (Formula Σ) * list (Formula (Σ ▻ b)) :=
      match l with
      | nil => (nil, nil)
      | cons F l =>
          let '(o, i) := lift_zero l in
          match occurs_check ctx.in_zero F with
          | Some F' => (cons F' o, i)
          | None    => (o, cons F i)
          end
      end.

    Fixpoint asn_pull {Σ} (a : Assertion Σ) : list (Formula Σ) * Assertion Σ :=
      match a with
      | asn.formula (formula_secLeak t) =>
          (cons (formula_secLeak t) nil, asn.formula formula_true)
      | asn.sep a1 a2 =>
          let '(l1, r1) := asn_pull a1 in
          let '(l2, r2) := asn_pull a2 in
          (List.app l1 l2, asn.sep r1 r2)
      | asn.or a1 a2 =>
          (nil, asn.or (let '(l, r) := asn_pull a1 in asn_prepend l r)
                       (let '(l, r) := asn_pull a2 in asn_prepend l r))
      | asn.pattern_match s pat rhs =>
          (nil, asn.pattern_match s pat
                  (fun pc => let '(l, r) := asn_pull (rhs pc) in asn_prepend l r))
      | asn.exist ς τ a =>
          let '(l, r) := asn_pull a in
          let '(o, i) := lift_zero l in
          (o, asn.exist ς τ (asn_prepend i r))
      | a => (nil, a)
      end.

    Definition asn_hoist {Σ} (a : Assertion Σ) : Assertion Σ :=
      let '(l, r) := asn_pull a in asn_prepend l r.

    Definition produce_raw :
      forall {Σ} (asn : Assertion Σ), ⊢ Sub Σ -> SHeapSpec Unit :=
    fix produce {Σ} asn {w} ζ :=
      match asn with
      | asn.formula fml =>
          assume_formula (subst fml ζ)
      | asn.chunk c =>
          produce_chunk (subst c ζ)
      | asn.chunk_angelic c =>
          produce_chunk (subst c ζ)
      | asn.pattern_match s pat rhs =>
          ⟨ θ ⟩ '(existT pc δpc) <-
            lift_purespec
              (SPureSpec.demonic_pattern_match id pat (subst s ζ)) ;;
          produce (rhs pc) (persist ζ θ ►► δpc)
      | asn.sep a1 a2 =>
          ⟨ θ ⟩ _ <- produce a1 ζ ;;
          produce a2 (persist ζ θ)
      | asn.or a1 a2 =>
          demonic_binary (produce a1 ζ) (produce a2 ζ)
      | asn.exist ς τ a =>
          ⟨ θ ⟩ t <- demonic (Some ς) τ ;;
          produce a (env.snoc (persist ζ θ) (ς∷τ) t)
      | asn.debug =>
          debug
            (fun h1 =>
               amsg.mk
                 {| debug_asn_pathcondition := wco _;
                    debug_asn_heap := h1;
                 |})
            (pure tt)
      end.

    Definition produce :
      forall {Σ} (asn : Assertion Σ), ⊢ Sub Σ -> SHeapSpec Unit :=
      fun Σ asn w ζ => produce_raw (asn_hoist asn) ζ.

    (* ================================================================== *)
    (* CONSUME WITH AN AGENDA (PLAN-consume-scheduler, 2026-11-15).        *)
    (*                                                                    *)
    (* `consume'` threads two pieces of state through an assertion:        *)
    (* - `evs`: the UNPINNED evars, i.e. angelic variables (from an        *)
    (*   `asn.exist`, or seeded by the caller via `consume_ev`) that are    *)
    (*   still a bare `term_var`.  `persist_evs` drops an entry as soon as  *)
    (*   a substitution turns it into anything else (it is then pinned).    *)
    (* - `ag`: the AGENDA, formulas deferred because they mention an        *)
    (*   unpinned evar and are not a pin (`x = t`, t free of unpinned       *)
    (*   evars).                                                           *)
    (* A formula is asserted at once when it is `ready`; a pin, a chunk and *)
    (* a pattern match are followed by a `rescan` of the agenda.  `flush`   *)
    (* rescans to a fixpoint, then asserts the rest in insertion order      *)
    (* (`assert_all`).                                                     *)
    (* All scheduling choices (pin test, evs, deferral, order) are free     *)
    (* parameters of the refinement proof: they cost completeness or speed, *)
    (* never soundness (concrete consume is purely angelic).                *)
    (* ================================================================== *)
    Definition EvList : TYPE := fun w => list {σ & STerm σ w}.

    Definition ev_is_var {w} (e : {σ & STerm σ w}) : bool :=
      match projT2 e with term_var _ => true | _ => false end.

    Definition persist_evs {w w'} (evs : EvList w) (θ : Acc w w') : EvList w' :=
      List.filter ev_is_var
        (List.map (fun '(existT σ t) => existT σ (persist__term t θ) : {σ & STerm σ w'})
           evs).

    Fixpoint evs_of_env' {N : Set} {Δ : NCtx N Ty} {w : World}
      (E : NamedEnv (Term w) Δ) : EvList w :=
      match E in Env _ Δ return EvList w with
      | env.nil => nil
      | env.snoc E b t => @cons {σ & STerm σ w} (existT (type b) t) (evs_of_env' E)
      end.

    Definition evs_of_env {N : Set} {Δ : NCtx N Ty} {w : World}
      (E : NamedEnv (Term w) Δ) : EvList w :=
      List.filter ev_is_var (evs_of_env' E).

    Definition mentions_ev {T : LCtx -> Type} `{OccursCheck T} {w : World}
      (evs : EvList w) (t : T w) : bool :=
      List.existsb
        (fun e => match projT2 e with
                  | term_var_in xIn =>
                      match occurs_check xIn t with None => true | Some _ => false end
                  | _ => false
                  end) evs.

    (* A pin: `x = t` (either orientation, relop eq or propeq) with `x` an
       unpinned evar and `t` free of unpinned evars. *)
    Definition is_pin {w : World} (evs : EvList w) (F : Formula w) : bool :=
      let pin {σ} (t1 t2 : STerm σ w) :=
        orb (ev_is_var (existT σ t1) && mentions_ev evs t1 && negb (mentions_ev evs t2))
            (ev_is_var (existT σ t2) && mentions_ev evs t2 && negb (mentions_ev evs t1)) in
      match F with
      | formula_relop op t1 t2 => bop.is_eq op && pin t1 t2
      | formula_propeq t1 t2 => pin t1 t2
      | _ => false
      end.

    Definition ready {w : World} (evs : EvList w) (F : Formula w) : bool :=
      orb (negb (mentions_ev evs F)) (is_pin evs F).

    Definition assert_ag {w : World} (F : Formula w) : SHeapSpec Unit w :=
      assert_formula
        (fun h =>
           amsg.mk
             {| debug_assert_formula_pathcondition := wco _;
                debug_assert_formula_heap          := h;
                debug_assert_formula_formula       := F;
             |})
        F.

    Definition AgOut : TYPE := fun w => (EvList w * PathCondition w)%type.
    Definition RescanOut : TYPE := fun w => (bool * (EvList w * PathCondition w))%type.

    (* One pass, oldest entry first, asserting every `ready` entry.  The bool
       says whether anything was asserted. *)
    Fixpoint rescan_pass {w : World} (evs : EvList w)
      (ag : PathCondition w) : SHeapSpec RescanOut w :=
      match ag with
      | ctx.nil => pure (A := RescanOut) (false, (evs, ctx.nil))
      | ctx.snoc ag' F =>
          bind (A := RescanOut) (B := RescanOut) (rescan_pass evs ag')
            (fun w1 (θ1 : Acc w w1) (r : RescanOut w1) =>
               let '(p, (evs1, ag1)) := r in
               let F1 : Formula w1 := persist F θ1 in
               if ready evs1 F1
               then bind (A := Unit) (B := RescanOut) (assert_ag F1)
                      (fun w2 (θ2 : Acc w1 w2) _ =>
                         pure (A := RescanOut)
                           (true, (persist_evs evs1 θ2,
                                   persist (A := PathCondition) ag1 θ2)))
               else pure (A := RescanOut) (p, (evs1, ctx.snoc ag1 F1)))
      end.

    Fixpoint rescan_fuel (n : nat) {w : World} (evs : EvList w)
      (ag : PathCondition w) : SHeapSpec AgOut w :=
      match n with
      | O => pure (A := AgOut) (evs, ag)
      | S n =>
          bind (A := RescanOut) (B := AgOut) (rescan_pass evs ag)
            (fun w1 (θ1 : Acc w w1) (r : RescanOut w1) =>
               let '(p, (evs1, ag1)) := r in
               if p then rescan_fuel n evs1 ag1 else pure (A := AgOut) (evs1, ag1))
      end.

    Fixpoint ag_len {w : World} (ag : PathCondition w) : nat :=
      match ag with ctx.nil => O | ctx.snoc ag _ => S (ag_len ag) end.

    (* Each productive pass asserts at least one entry, so |ag|+1 passes reach
       the fixpoint. *)
    Definition rescan {w : World} (evs : EvList w) (ag : PathCondition w) :
      SHeapSpec AgOut w :=
      rescan_fuel (S (ag_len ag)) evs ag.

    (* Assert every entry, oldest first. *)
    Fixpoint assert_all {w : World} (ag : PathCondition w) : SHeapSpec Unit w :=
      match ag with
      | ctx.nil => pure (A := Unit) tt
      | ctx.snoc ag' F =>
          bind (A := Unit) (B := Unit) (assert_all ag')
            (fun w1 (θ1 : Acc w w1) _ => assert_ag (persist F θ1))
      end.

    Definition flush {w : World} (evs : EvList w) (ag : PathCondition w) :
      SHeapSpec Unit w :=
      bind (A := AgOut) (B := Unit) (rescan evs ag)
        (fun w1 (θ1 : Acc w w1) (r : AgOut w1) =>
           let '(evs1, ag1) := r in assert_all ag1).

    (* PINS FIRST (PLAN-consume-scheduler (D), Emiel 2026-11-15).  On entry
       to a sep-spine (the top of a consume, an `asn.exist` body, a pattern
       match branch, an `or` branch), assert every formula conjunct of that
       spine that is a pin under the current `evs`, before any chunk of the
       spine is consumed.  Without it a chunk whose input mentions an
       evar that a LATER conjunct pins (`arrv (ln_back e c0) c0 ∗ c0 = 0`)
       searches the heap with the evar unpinned: one angelic branch per
       candidate chunk.  The pins stay in place, so each is asserted again
       when consume' reaches it, as the trivial `t = t`.  Soundness: an
       extra angelic assert only strengthens the symbolic side
       (`refine_pins_first`). *)
    Fixpoint spine_formulas {Σ} (asn : Assertion Σ) : list (Formula Σ) :=
      match asn with
      | asn.formula F => cons F nil
      | asn.sep a1 a2 => spine_formulas a1 ++ spine_formulas a2
      | _ => nil
      end.

    (* `p`: whether a rescan is due afterwards (set by every asserted pin). *)
    Fixpoint pin_pass {Σ} (Fs : list (Formula Σ)) {w : World} (ζ : Sub Σ w)
      (evs : EvList w) (ag : PathCondition w) (p : bool) : SHeapSpec RescanOut w :=
      match Fs with
      | nil => pure (A := RescanOut) (p, (evs, ag))
      | cons F Fs =>
          let F' := subst F ζ in
          if is_pin evs F'
          then bind (A := Unit) (B := RescanOut) (assert_ag F')
                 (fun w1 (θ1 : Acc w w1) _ =>
                    pin_pass Fs (persist ζ θ1) (persist_evs evs θ1)
                      (persist (A := PathCondition) ag θ1) true)
          else pin_pass Fs ζ evs ag p
      end.

    Definition pins_first {Σ} (asn : Assertion Σ) {w : World} (ζ : Sub Σ w)
      (evs : EvList w) (ag : PathCondition w) (p : bool) : SHeapSpec AgOut w :=
      bind (A := RescanOut) (B := AgOut) (pin_pass (spine_formulas asn) ζ evs ag p)
        (fun w1 (θ1 : Acc w w1) (r : RescanOut w1) =>
           let '(p1, (evs1, ag1)) := r in
           if p1 then rescan evs1 ag1 else pure (A := AgOut) (evs1, ag1)).

    (* A precise chunk is consumed like an angelic one: exact match, then
       the precise (syntactic) match as a fast path, then the angelic search
       over the heap modulo the solver instead of `error`.  The shallow
       consume_chunk is fully angelic, so the precise miss was only an
       incompleteness -- and it made success depend on the ORDER of `∗`
       (whether, and through which equation, a precise input was pinned).
       PLAN-order-free-consume T1 (2026-11-14).
       A `pattern_match` on an unpinned scrutinee still splits at once: the
       rest of the assertion lives in its branches (PLAN-consume-scheduler
       Q6).  `or` branches inherit the agenda (Q3). *)
    Definition consume' :
      forall {Σ} (asn : Assertion Σ) {w : World},
        Sub Σ w -> EvList w -> PathCondition w -> SHeapSpec AgOut w :=
      fix consume' {Σ} asn {w} ζ evs ag :=
      match asn with
      | asn.formula fml =>
          let F := subst fml ζ in
          if ready evs F
          then bind (A := Unit) (B := AgOut) (assert_ag F)
                 (fun w1 (θ1 : Acc w w1) _ =>
                    let evs1 := persist_evs evs θ1 in
                    let ag1  := persist (A := PathCondition) ag θ1 in
                    if is_pin evs F then rescan evs1 ag1
                    else pure (A := AgOut) (evs1, ag1))
          else pure (A := AgOut) (evs, ctx.snoc ag F)
      | asn.chunk c =>
          bind (A := Unit) (B := AgOut) (consume_chunk_angelic (subst c ζ))
            (fun w1 (θ1 : Acc w w1) _ =>
               rescan (persist_evs evs θ1) (persist (A := PathCondition) ag θ1))
      | asn.chunk_angelic c =>
          bind (A := Unit) (B := AgOut) (consume_chunk_angelic (subst c ζ))
            (fun w1 (θ1 : Acc w w1) _ =>
               rescan (persist_evs evs θ1) (persist (A := PathCondition) ag θ1))
      | asn.pattern_match s pat rhs =>
          ⟨ θ1 ⟩ '(existT pc δpc) <-
            lift_purespec
              (SPureSpec.angelic_pattern_match id pat
                 (amsg.mk
                    {| debug_string_pathcondition := wco _;
                       debug_string_message       :=
                        "SHeapSpec.consume.pattern_match";
                    |})
                 (subst s ζ)) ;;
          (* rescan forced (p = true): the match may have pinned an evar *)
          bind (A := AgOut) (B := AgOut)
            (pins_first (rhs pc) (persist ζ θ1 ►► δpc)
               (persist_evs evs θ1) (persist (A := PathCondition) ag θ1) true)
            (fun w2 (θ2 : Acc _ w2) (r : AgOut w2) =>
               let '(evs2, ag2) := r in
               consume' (rhs pc) (persist ζ (θ1 ∘ θ2) ►► persist δpc θ2) evs2 ag2)
      | asn.sep a1 a2 =>
          bind (A := AgOut) (B := AgOut) (consume' a1 ζ evs ag)
            (fun w1 (θ1 : Acc w w1) (r : AgOut w1) =>
               let '(evs1, ag1) := r in
               consume' a2 (persist ζ θ1) evs1 ag1)
      | asn.or a1 a2 =>
          angelic_binary
            (bind (A := AgOut) (B := AgOut) (pins_first a1 ζ evs ag false)
               (fun w1 (θ1 : Acc w w1) (r : AgOut w1) =>
                  let '(evs1, ag1) := r in consume' a1 (persist ζ θ1) evs1 ag1))
            (bind (A := AgOut) (B := AgOut) (pins_first a2 ζ evs ag false)
               (fun w1 (θ1 : Acc w w1) (r : AgOut w1) =>
                  let '(evs1, ag1) := r in consume' a2 (persist ζ θ1) evs1 ag1))
      | asn.exist ς τ a =>
          bind (A := STerm τ) (B := AgOut) (angelic (Some ς) τ)
            (fun w1 (θ1 : Acc w w1) (t : STerm τ w1) =>
               bind (A := AgOut) (B := AgOut)
                 (pins_first a (env.snoc (persist ζ θ1) (ς∷τ) t)
                    (@cons {σ & STerm σ w1} (existT τ t) (persist_evs evs θ1))
                    (persist (A := PathCondition) ag θ1) false)
                 (fun w2 (θ2 : Acc w1 w2) (r : AgOut w2) =>
                    let '(evs2, ag2) := r in
                    consume' a (env.snoc (persist ζ (θ1 ∘ θ2)) (ς∷τ) (persist t θ2))
                      evs2 ag2))
      | asn.debug =>
          debug
            (fun h1 =>
               amsg.mk
                 {| debug_asn_pathcondition := wco _;
                    debug_asn_heap := h1;
                 |})
            (pure (A := AgOut) (evs, ag))
      end.

    (* `evs`: caller-created evars the scheduler may wait on (Q1(b)). *)
    Definition consume_ev {Σ} (asn : Assertion Σ) {w : World}
      (evs : EvList w) (ζ : Sub Σ w) : SHeapSpec Unit w :=
      bind (A := AgOut) (B := Unit) (pins_first asn ζ evs ctx.nil false)
        (fun w0 (θ0 : Acc w w0) (r0 : AgOut w0) =>
           let '(evs0, ag0) := r0 in
           bind (A := AgOut) (B := Unit) (consume' asn (persist ζ θ0) evs0 ag0)
             (fun w1 (θ1 : Acc w0 w1) (r : AgOut w1) =>
                let '(evs1, ag1) := r in flush evs1 ag1)).

    Definition consume {Σ} (asn : Assertion Σ) {w : World} (ζ : Sub Σ w) :
      SHeapSpec Unit w :=
      consume_ev asn nil ζ.

    Definition call_contract {Δ τ} (c : SepContract Δ τ) :
      ⊢ SStore Δ -> SHeapSpec (STerm τ) :=
      fun w0 args =>
        match c with
        | MkSepContract _ _ Σe δe req result ens =>
            ⟨ θ1 ⟩ evars <-
              lift_purespec (SPureSpec.angelic_ctx id Σe) ;;
            ⟨ θ2 ⟩ _     <-
              lift_purespec
                (SPureSpec.assert_eq_nenv
                   (amsg.mk
                      {| debug_string_pathcondition := wco _;
                         debug_string_message       := "SHeapSpec.call_contract";
                      |})
                   (subst δe evars) args⟨θ1⟩) ;;
            let evars2 := persist (A := Sub _) evars θ2 in
            ⟨ θ3 ⟩ _     <- consume_ev req (evs_of_env evars2) evars2 ;;
            ⟨ θ4 ⟩ res   <- demonic (Some result) τ ;;
            let evars4 := persist (A := Sub _) evars2 (θ3 ∘ θ4) in
            ⟨ θ5 ⟩ _     <- produce ens (sub_snoc evars4 (result∷τ) res) ;;
            pure res⟨θ5⟩
        end.

    Definition call_lemma {Δ} (lem : Lemma Δ) :
      ⊢ SStore Δ -> SHeapSpec Unit :=
      fun w0 args =>
        match lem with
        | MkLemma _ Σe δe req ens =>
            ⟨ θ1 ⟩ evars <-
              lift_purespec (SPureSpec.angelic_ctx id Σe) ;;
            ⟨ θ2 ⟩ _     <-
              lift_purespec
                (SPureSpec.assert_eq_nenv
                   (amsg.mk
                      {| debug_string_pathcondition := wco _;
                         debug_string_message       := "SHeapSpec.call_lemma";
                      |})
                   (subst δe evars) args⟨θ1⟩) ;;
            let evars2 := persist (A := Sub _) evars θ2 in
            ⟨ θ3 ⟩ _     <- consume_ev req (evs_of_env evars2) evars2 ;;
            let evars3 := persist (A := Sub _) evars2 θ3 in
            produce ens evars3
        end.

    (* ================================================================== *)
    (* CONTINUATION EXTENSIONALITY at heap level -- see SPureSpec.PExt      *)
    (* above for what this is and why it is not just funext.               *)
    (* ================================================================== *)
    Definition CExt {A} {w : World} (m : SHeapSpec A w) : Prop :=
      forall (P1 P2 : (□(A -> SHeap -> 𝕊))%modal w),
        (forall w' (th : Acc w w') (a : A w') (h : SHeap w'),
           P1 w' th a h = P2 w' th a h) ->
        forall h, m P1 h = m P2 h.

    Lemma cext_pure {A} {w : World} (a : A w) : CExt (pure a).
    Proof. intros P1 P2 HP h. unfold pure, T. apply HP. Qed.

    Lemma cext_error {A} {w : World} (msg : (SHeap -> AMessage)%modal w) :
      CExt (A := A) (error msg).
    Proof. intros P1 P2 HP h. reflexivity. Qed.

    Lemma cext_bind {A B} {w : World} (m : SHeapSpec A w)
        (f : (□(A -> SHeapSpec B))%modal w) :
      CExt m -> (forall w' (th : Acc w w') (a : A w'), CExt (f w' th a)) ->
      CExt (bind m f).
    Proof.
      intros Hm Hf P1 P2 HP h. unfold bind.
      apply Hm. intros w' th a h'. apply Hf.
      intros w'' th'' a'' h''. unfold four. apply HP.
    Qed.

    Lemma cext_angelic_binary {A} {w : World} (m1 m2 : SHeapSpec A w) :
      CExt m1 -> CExt m2 -> CExt (angelic_binary m1 m2).
    Proof.
      intros H1 H2 P1 P2 HP h. unfold angelic_binary.
      f_equal; [apply H1|apply H2]; exact HP.
    Qed.

    Lemma cext_demonic_binary {A} {w : World} (m1 m2 : SHeapSpec A w) :
      CExt m1 -> CExt m2 -> CExt (demonic_binary m1 m2).
    Proof.
      intros H1 H2 P1 P2 HP h. unfold demonic_binary.
      f_equal; [apply H1|apply H2]; exact HP.
    Qed.

    Lemma cext_debug {A} {w : World} msg (m : SHeapSpec A w) :
      CExt m -> CExt (debug msg m).
    Proof. intros Hm P1 P2 HP h. unfold debug. f_equal. now apply Hm. Qed.

    Lemma cext_lift_purespec {A} {w : World} (m : SPureSpec A w) :
      SPureSpec.PExt m -> CExt (lift_purespec m).
    Proof.
      intros Hm P1 P2 HP h. unfold lift_purespec.
      apply Hm. intros w' th a. apply HP.
    Qed.

    Lemma cext_angelic {w : World} (x : option LVar) (σ : Ty) :
      CExt (angelic x (w := w) σ).
    Proof. apply cext_lift_purespec, SPureSpec.pext_angelic. Qed.

    Lemma cext_demonic {w : World} (x : option LVar) (σ : Ty) :
      CExt (demonic x (w := w) σ).
    Proof. apply cext_lift_purespec, SPureSpec.pext_demonic. Qed.

    Lemma cext_angelic_ctx {N : Set} (nf : N -> LVar) {w : World} (Δ : NCtx N Ty) :
      CExt (angelic_ctx nf (w := w) Δ).
    Proof. apply cext_lift_purespec, SPureSpec.pext_angelic_ctx. Qed.

    Lemma cext_demonic_ctx {N : Set} (nf : N -> LVar) {w : World} (Δ : NCtx N Ty) :
      CExt (demonic_ctx nf (w := w) Δ).
    Proof. apply cext_lift_purespec, SPureSpec.pext_demonic_ctx. Qed.

    Lemma cext_assume_formula {w : World} (fml : Formula w) :
      CExt (assume_formula fml).
    Proof. apply cext_lift_purespec, SPureSpec.pext_assume_formula. Qed.

    (* assert_formula is NOT a lift_purespec -- it threads the heap into the
       message -- so it goes through pext_assert_formula by hand. *)
    Lemma cext_assert_formula {w : World} msg (C : Formula w) :
      CExt (assert_formula msg C).
    Proof.
      intros P1 P2 HP h. unfold assert_formula.
      apply SPureSpec.pext_assert_formula. intros w1 th1 a. apply HP.
    Qed.

    Lemma cext_produce_chunk {w : World} (c : Chunk w) : CExt (produce_chunk c).
    Proof.
      intros P1 P2 HP h. unfold produce_chunk.
      apply SPureSpec.pext_produce_chunk. intros w1 th1 h'. apply HP.
    Qed.

    Lemma cext_consume_chunk {w : World} (c : Chunk w) : CExt (consume_chunk c).
    Proof.
      intros P1 P2 HP h. unfold consume_chunk.
      apply SPureSpec.pext_consume_chunk. intros w1 th1 h'. apply HP.
    Qed.

    Lemma cext_consume_chunk_angelic {w : World} (c : Chunk w) :
      CExt (consume_chunk_angelic c).
    Proof.
      intros P1 P2 HP h. unfold consume_chunk_angelic.
      apply SPureSpec.pext_consume_chunk_angelic. intros w1 th1 h'. apply HP.
    Qed.

    Lemma cext_read_register {τ} (reg : 𝑹𝑬𝑮 τ) {w : World} :
      CExt (read_register reg (w := w)).
    Proof.
      intros P1 P2 HP h. unfold read_register.
      apply SPureSpec.pext_read_register. intros w1 th1 [t h']. apply HP.
    Qed.

    Lemma cext_write_register {τ} (reg : 𝑹𝑬𝑮 τ) {w : World} (t : WTerm τ w) :
      CExt (write_register reg t).
    Proof.
      intros P1 P2 HP h. unfold write_register.
      apply SPureSpec.pext_write_register. intros w1 th1 [t' h']. apply HP.
    Qed.

    Lemma cext_produce_raw {Sg : LCtx} (asn : Assertion Sg) :
      forall {w : World} (sub : Sub Sg w), CExt (produce_raw asn sub).
    Proof.
      induction asn; intros w sub; cbn.
      - apply cext_assume_formula.
      - apply cext_produce_chunk.
      - apply cext_produce_chunk.
      - apply cext_bind;
          [apply cext_lift_purespec, SPureSpec.pext_demonic_pattern_match|].
        intros w1 th1 [pc dpc]. apply H.
      - apply cext_bind; [apply IHasn1|]. intros w1 th1 _. apply IHasn2.
      - apply cext_demonic_binary; [apply IHasn1|apply IHasn2].
      - apply cext_bind; [apply cext_demonic|]. intros w1 th1 t. apply IHasn.
      - apply cext_debug, cext_pure.
    Qed.

    Lemma cext_produce {Sg : LCtx} (asn : Assertion Sg) :
      forall {w : World} (sub : Sub Sg w), CExt (produce asn sub).
    Proof. intros w sub. apply cext_produce_raw. Qed.

    Lemma cext_assert_ag {w : World} (F : Formula w) : CExt (assert_ag F).
    Proof. apply cext_assert_formula. Qed.

    Lemma cext_rescan_pass {w : World} (evs : EvList w)
        (ag : PathCondition w) :
      CExt (rescan_pass evs ag).
    Proof.
      revert evs. induction ag as [|ag IH F]; intros evs; cbn.
      - apply cext_pure.
      - apply cext_bind; [apply IH|]. intros w1 th1 [p [evs1 ag1]].
        destruct ready.
        + apply cext_bind; [apply cext_assert_ag|]. intros w2 th2 _.
          apply cext_pure.
        + apply cext_pure.
    Qed.

    Lemma cext_rescan_fuel (n : nat) :
      forall {w : World} (evs : EvList w) (ag : PathCondition w),
        CExt (rescan_fuel n evs ag).
    Proof.
      induction n as [|n IH]; intros w evs ag; cbn.
      - apply cext_pure.
      - apply cext_bind; [apply cext_rescan_pass|]. intros w1 th1 [p [evs1 ag1]].
        destruct p; [apply IH|apply cext_pure].
    Qed.

    Lemma cext_rescan {w : World} (evs : EvList w) (ag : PathCondition w) :
      CExt (rescan evs ag).
    Proof. apply cext_rescan_fuel. Qed.

    Lemma cext_assert_all {w : World} (ag : PathCondition w) :
      CExt (assert_all ag).
    Proof.
      induction ag as [|ag IH F]; cbn.
      - apply cext_pure.
      - apply cext_bind; [apply IH|]. intros w1 th1 _. apply cext_assert_ag.
    Qed.

    Lemma cext_flush {w : World} (evs : EvList w) (ag : PathCondition w) :
      CExt (flush evs ag).
    Proof.
      unfold flush. apply cext_bind; [apply cext_rescan|].
      intros w1 th1 [evs1 ag1]. apply cext_assert_all.
    Qed.

    Lemma cext_pin_pass {Sg : LCtx} (Fs : list (Formula Sg)) :
      forall {w : World} (sub : Sub Sg w) (evs : EvList w) (ag : PathCondition w) (p : bool),
        CExt (pin_pass Fs sub evs ag p).
    Proof.
      induction Fs as [|F Fs IH]; intros w sub evs ag p; cbn.
      - apply cext_pure.
      - destruct is_pin; [|apply IH].
        apply cext_bind; [apply cext_assert_ag|]. intros w1 th1 _. apply IH.
    Qed.

    Lemma cext_pins_first {Sg : LCtx} (asn : Assertion Sg) {w : World}
        (sub : Sub Sg w) (evs : EvList w) (ag : PathCondition w) (p : bool) :
      CExt (pins_first asn sub evs ag p).
    Proof.
      unfold pins_first. apply cext_bind; [apply cext_pin_pass|].
      intros w1 th1 [p1 [evs1 ag1]]. destruct p1; [apply cext_rescan|apply cext_pure].
    Qed.

    Lemma cext_consume' {Sg : LCtx} (asn : Assertion Sg) :
      forall {w : World} (sub : Sub Sg w) (evs : EvList w) (ag : PathCondition w),
        CExt (consume' asn sub evs ag).
    Proof.
      induction asn; intros w sub evs ag; cbn.
      - destruct ready; [|apply cext_pure].
        apply cext_bind; [apply cext_assert_ag|]. intros w1 th1 _.
        destruct is_pin; [apply cext_rescan|apply cext_pure].
      - apply cext_bind; [apply cext_consume_chunk_angelic|]. intros w1 th1 _.
        apply cext_rescan.
      - apply cext_bind; [apply cext_consume_chunk_angelic|]. intros w1 th1 _.
        apply cext_rescan.
      - apply cext_bind;
          [apply cext_lift_purespec, SPureSpec.pext_angelic_pattern_match|].
        intros w1 th1 [pc dpc].
        apply cext_bind; [apply cext_pins_first|]. intros w2 th2 [evs2 ag2].
        apply H.
      - apply cext_bind; [apply IHasn1|]. intros w1 th1 [evs1 ag1]. apply IHasn2.
      - apply cext_angelic_binary.
        + apply cext_bind; [apply cext_pins_first|]. intros w1 th1 [evs1 ag1]. apply IHasn1.
        + apply cext_bind; [apply cext_pins_first|]. intros w1 th1 [evs1 ag1]. apply IHasn2.
      - apply cext_bind; [apply cext_angelic|]. intros w1 th1 t.
        apply cext_bind; [apply cext_pins_first|]. intros w2 th2 [evs2 ag2]. apply IHasn.
      - apply cext_debug, cext_pure.
    Qed.

    Lemma cext_consume_ev {Sg : LCtx} (asn : Assertion Sg) {w : World}
        (evs : EvList w) (sub : Sub Sg w) :
      CExt (consume_ev asn evs sub).
    Proof.
      unfold consume_ev. apply cext_bind; [apply cext_pins_first|].
      intros w0 th0 [evs0 ag0].
      apply cext_bind; [apply cext_consume'|].
      intros w1 th1 [evs1 ag1]. apply cext_flush.
    Qed.

    Lemma cext_consume {Sg : LCtx} (asn : Assertion Sg) :
      forall {w : World} (sub : Sub Sg w), CExt (consume asn sub).
    Proof. intros w sub. apply cext_consume_ev. Qed.

    Lemma cext_call_contract {Δ τ} (c : SepContract Δ τ) {w : World}
        (args : SStore Δ w) :
      CExt (call_contract c args).
    Proof.
      destruct c; cbn.
      apply cext_bind; [apply cext_lift_purespec, SPureSpec.pext_angelic_ctx|].
      intros w1 th1 evars.
      apply cext_bind; [apply cext_lift_purespec, SPureSpec.pext_assert_eq_nenv|].
      intros w2 th2 _.
      apply cext_bind; [apply cext_consume_ev|]. intros w3 th3 _.
      apply cext_bind; [apply cext_demonic|]. intros w4 th4 res.
      apply cext_bind; [apply cext_produce|]. intros w5 th5 _.
      apply cext_pure.
    Qed.

    Lemma cext_call_lemma {Δ} (lem : Lemma Δ) {w : World} (args : SStore Δ w) :
      CExt (call_lemma lem args).
    Proof.
      destruct lem; cbn.
      apply cext_bind; [apply cext_lift_purespec, SPureSpec.pext_angelic_ctx|].
      intros w1 th1 evars.
      apply cext_bind; [apply cext_lift_purespec, SPureSpec.pext_assert_eq_nenv|].
      intros w2 th2 _.
      apply cext_bind; [apply cext_consume_ev|]. intros w3 th3 _.
      apply cext_produce.
    Qed.

  End SHeapSpec.

End SymbolicMonadsOn.
