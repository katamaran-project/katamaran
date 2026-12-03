(******************************************************************************)
(* Copyright (c) 2020 Steven Keuchel, Dominique Devriese, Sander Huyghebaert  *)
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

(* A block verifier that is generic in the case study.

   A block verifier symbolically executes a straight-line block of
   instructions, one instruction at a time, and checks a Hoare triple

     {{ req a }} b {{ ens a an }}

   where [a] is the pc value at which the block starts and [an] the pc value
   after executing it. It was derived from the RISC-V PMP block verifier, and
   is instantiated in case_study/RiscvPmp/BlockVer/Verifier.v and
   case_study/MinimalCaps/BlockVer/Verifier.v. What differs between case
   studies is collected in a [BlockVerifierKit]:

   - the type of instructions and of pc values;
   - the statement that executes one instruction (e.g. the fetch-decode-execute
     loop body, or just the execution of a given instruction) and the
     arguments it gets;
   - a prologue and epilogue: what is produced before, and consumed after,
     executing one instruction (typically the pc register, and possibly the
     instruction in memory);
   - how to compute the pc value of the next instruction in the block;
   - the specification (contracts and lemmas) used during block verification.

   This file only contains the symbolic and shallow verifiers. The relational
   proofs are in BlockVerifierRefine.v. The soundness proofs are case-study
   specific (for RISC-V PMP: PartialVerifier.v and TotalVerifier.v, both
   about the same instance). *)

From Stdlib Require Import
     Classes.Morphisms
     Lists.List
     Relations.Relation_Definitions
     Strings.String.
From Katamaran Require Import
     Prelude
     Base
     Signature
     Program
     Sep.Hoare
     Symbolic.Worlds
     Symbolic.Propositions
     MicroSail.ShallowExecutor
     MicroSail.SymbolicExecutor.
From Katamaran Require Export
     MicroSail.BlockVerifierAnnot.

Import ctx.notations.
Import env.notations.
Import ListNotations.

Set Implicit Arguments.

(* What a case study provides to instantiate the block verifier. *)
Module Type BlockVerifierKit
  (Import B    : Base)
  (Import SIG  : Signature B)
  (Import PROG : Program B)
  (Import PLOG : ProgramLogic B SIG PROG).

  Import ModalNotations.

  (* The instructions of a block. *)
  Parameter Instr : Set.
  (* The type of pc values. A block starts at pc value [a_var] and ends at pc
     value [an_var]; pre- and postconditions of blocks can refer to them. These
     are parameters because logic variable names are abstract here (typically
     "a" and "an"). *)
  Parameter ty_pc : Ty.
  Parameter a_var an_var : LVar.

  (* The statement that executes one instruction, and its arguments. *)
  Parameter instr_ctx : PCtx.
  Parameter instr_ret : Ty.
  Parameter instr_stm : Stm instr_ctx instr_ret.
  Parameter instr_args : Instr -> CStore instr_ctx.

  (* What is produced before, and consumed after, executing an instruction at
     pc value [a_var] that leaves the pc at [an_var]. *)
  Parameter instr_prologue : Instr -> Assertion [a_var∷ty_pc].
  Parameter instr_epilogue : Instr -> Assertion [a_var∷ty_pc; an_var∷ty_pc].

  (* The pc value of the next instruction in the block, symbolically and
     shallowly. Both are monadic, so that e.g. a capability can be taken apart
     by a pattern match on both sides; the relational proofs need [snext_pc]
     to refine [cnext_pc_m]. The shallow verifiers need [cnext_pc_m] to be
     monotone. *)
  Parameter snext_pc :
    forall {M : TYPE -> TYPE} {sm : SHeapSpecM.SHeapSpecM M},
      ⊢ STerm ty_pc -> M (STerm ty_pc).
  Parameter cnext_pc_m :
    forall {M : Type -> Type} {cm : CHeapSpecM.CHeapSpecM M},
      Val ty_pc -> M (Val ty_pc).
  Parameter mon_cnext_pc_m :
    forall {M : Type -> Type} {cm : CHeapSpecM.CHeapSpecM M}
      {RM : forall {A}, relation A -> relation (M A)}
      {mm : MHeapSpecM.MHeapSpecM M (@RM)} (a : Val ty_pc),
      Proper (RM eq) (cnext_pc_m a).

  (* The specification used for block verification, and how many levels of
     calls to functions without a contract are inlined. *)
  Parameter blockver_spec : Specification.
  Parameter inline_fuel : nat.

End BlockVerifierKit.

Module Type BlockVerifierOn
  (Import B    : Base)
  (Import SIG  : Signature B)
  (Import PROG : Program B)
  (Import PLOG : ProgramLogic B SIG PROG)
  (Import SHAL : ShallowExecOn B SIG PROG PLOG)
  (Import SYMB : SymbolicExecOn B SIG PROG PLOG)
  (Import ANN  : BlockVerifierAnnotOn B PROG)
  (Import KIT  : BlockVerifierKit B SIG PROG PLOG).

  #[local] Existing Instance blockver_spec.
  #[local] Existing Instance mon_cnext_pc_m.

  Definition safeE {Σ} : 𝕊 Σ -> Prop :=
    fun P => VerificationConditionWithErasure (Erasure.erase_symprop P).

  Definition safeE_safe (p : 𝕊 wnil) (ι : Valuation wnil) : safeE p -> SymProp.safe p [].
  Proof.
    unfold safeE.
    destruct 1 as [H].
    now apply Erasure.erase_safe'.
  Qed.

  Section Debug.

    Import option.notations.

    Record DebugBlockver (Σ : LCtx) : Type :=
      MkDebugBlockver
        { debug_blockver_pathcondition          : PathCondition Σ;
          debug_blockver_heap                   : SHeap Σ;
        }.
    Record EDebugBlockver : Type :=
      MkEDebugBlockver
        { edebug_blockver_pathcondition          : list EFormula;
          edebug_blockver_heap                   : list EChunk;
        }.
    #[export] Instance EraseDebugBlockver : Erase DebugBlockver EDebugBlockver :=
      fun _ '(MkDebugBlockver pcv h) => MkEDebugBlockver (erase pcv) (erase h).
    #[export] Instance SubstDebugBlockver : Subst DebugBlockver :=
      fun Σ0 d Σ1 ζ01 =>
        match d with
        | MkDebugBlockver pc1 h => MkDebugBlockver (subst pc1 ζ01) (subst h ζ01)
        end.
    #[export] Instance SubstSUDebugBlockver `{SubstUniv Sb} : SubstSU Sb DebugBlockver :=
      fun Σ0 Σ1 d ζ01 =>
        match d with
        | MkDebugBlockver pc1 h => MkDebugBlockver (substSU pc1 ζ01) (substSU h ζ01)
        end.

    #[export] Instance SubstLawsDebugBlockver : SubstLaws DebugBlockver.
    Proof.
      constructor.
      - intros ? []; cbn; now rewrite ?subst_sub_id.
      - intros ? ? ? ? ? []; cbn; now rewrite ?subst_sub_comp.
    Qed.

    #[export] Instance SubstSULawsDebugBlockver `{SubstUnivLaws Sb} :
      SubstSULaws Sb DebugBlockver.
    Proof.
      intros ? ? ? ? ? [pc h]; cbn; f_equal; now apply substSU_trans.
    Qed.

    #[export] Instance OccursCheckDebugBlockver : OccursCheck DebugBlockver :=
      fun Σ x xIn d =>
        match d with
        | MkDebugBlockver pc1 h =>
            pc' <- occurs_check xIn pc1 ;;
            h'  <- occurs_check xIn h ;;
            Some (MkDebugBlockver pc' h')
        end.

    (* Reported when an instruction other than the last one of a block does
       not continue at the next instruction: [debug_jump_expected] is the pc
       value of the next instruction, [debug_jump_actual] the pc value after
       the previous one. *)
    Record DebugBlockverJump (Σ : LCtx) : Type :=
      MkDebugBlockverJump
        { debug_jump_pathcondition : PathCondition Σ;
          debug_jump_heap          : SHeap Σ;
          debug_jump_expected      : Term Σ ty_pc;
          debug_jump_actual        : Term Σ ty_pc;
        }.
    Record EDebugBlockverJump : Type :=
      MkEDebugBlockverJump
        { edebug_jump_pathcondition : list EFormula;
          edebug_jump_heap          : list EChunk;
          edebug_jump_expected      : ETerm ty_pc;
          edebug_jump_actual        : ETerm ty_pc;
        }.
    #[export] Instance EraseDebugBlockverJump : Erase DebugBlockverJump EDebugBlockverJump :=
      fun _ '(MkDebugBlockverJump pcv h e a) =>
        MkEDebugBlockverJump (erase pcv) (erase h) (erase e) (erase a).
    #[export] Instance SubstDebugBlockverJump : Subst DebugBlockverJump :=
      fun Σ0 d Σ1 ζ01 =>
        match d with
        | MkDebugBlockverJump pc1 h e a =>
            MkDebugBlockverJump (subst pc1 ζ01) (subst h ζ01) (subst e ζ01) (subst a ζ01)
        end.
    #[export] Instance SubstSUDebugBlockverJump `{SubstUniv Sb} : SubstSU Sb DebugBlockverJump :=
      fun Σ0 Σ1 d ζ01 =>
        match d with
        | MkDebugBlockverJump pc1 h e a =>
            MkDebugBlockverJump (substSU pc1 ζ01) (substSU h ζ01) (substSU e ζ01) (substSU a ζ01)
        end.

    #[export] Instance SubstLawsDebugBlockverJump : SubstLaws DebugBlockverJump.
    Proof.
      constructor.
      - intros ? []; cbn; now rewrite ?subst_sub_id.
      - intros ? ? ? ? ? []; cbn; now rewrite ?subst_sub_comp.
    Qed.

    #[export] Instance SubstSULawsDebugBlockverJump `{SubstUnivLaws Sb} :
      SubstSULaws Sb DebugBlockverJump.
    Proof.
      intros ? ? ? ? ? []; cbn; f_equal; now apply substSU_trans.
    Qed.

    #[export] Instance OccursCheckDebugBlockverJump : OccursCheck DebugBlockverJump :=
      fun Σ x xIn d =>
        match d with
        | MkDebugBlockverJump pc1 h e a =>
            pc' <- occurs_check xIn pc1 ;;
            h'  <- occurs_check xIn h ;;
            e'  <- occurs_check xIn e ;;
            a'  <- occurs_check xIn a ;;
            Some (MkDebugBlockverJump pc' h' e' a')
        end.

  End Debug.

  Definition msg_jumped {w : World} (ainstr apc : Term w ty_pc) : SHeap w -> AMessage w :=
    fun h =>
      amsg.mk
        {| debug_jump_pathcondition := wco w;
           debug_jump_heap          := h;
           debug_jump_expected      := ainstr;
           debug_jump_actual        := apc;
        |}.

  Section Symbolic.

    Import ModalNotations.
    Import SStoreT (evalStoreT).
    Import SHeapSpecM SHeapSpecM.notations.

    Section Generic.

    Context {M : TYPE -> TYPE} {sm : SHeapSpecM M}.

    (* inputs:
     * - i: instruction to be executed
     * - a: term representing current pc value.
     * output: term representing the pc value after executing the instruction.
     *)
    Definition sexec_instruction (i : Instr) :
      ⊢ STerm ty_pc -> M (STerm ty_pc) :=
      fun _ a =>
        ⟨ θ1 ⟩ _  <- produce (instr_prologue i) [env].[a_var∷_ ↦ a] ;;
        ⟨ θ2 ⟩ _  <- evalStoreT (sexec default_config inline_fuel instr_stm _)
                       (lift (instr_args i)) ;;
        ⟨ θ3 ⟩ na <- angelic None _ ;;
        let a3 := persist__term a (θ1 ∘ θ2 ∘ θ3) in
        ⟨ θ4 ⟩ _  <- consume (instr_epilogue i) [env].[a_var∷_ ↦ a3].[an_var∷_ ↦ na] ;;
        pure (persist__term na θ4).

    (* inputs:
     * - b : list of instructions to be executed
     * - ainstr: term representing pc value at which the next instruction can be found in memory
     * - apc: term representing pc value after executing previous instruction
     * output: term representing the pc value after executing the sequence of instructions.
     *
     * This definition passes around code addresses in a clever way to simplify the recursive definition.
     * While symbolically executing the list of instructions, ainstr is advanced to the next instruction
     * (with [snext_pc]) at every step, while apc is obtained from the execution of the instruction.
     * As long as the list of instructions is non-empty (i.e. we don't reach the end of the block), we
     * require that ainstr and apc are the same (i.e. the previous instruction did not jump).
     * If b is empty, then we simply return apc.
     *)
    Fixpoint sexec_block_addr (b : list Instr) :
      ⊢ STerm ty_pc -> STerm ty_pc -> M (STerm ty_pc) :=
      fun w0 ainstr apc =>
        match b with
        | nil       => pure apc
        | cons i b' =>
            ⟨ θ1 ⟩ _       <- assert_formula (msg_jumped ainstr apc)
                                (formula_relop bop.eq ainstr apc) ;;
            ⟨ θ2 ⟩ apc'    <- sexec_instruction i (persist__term apc θ1) ;;
            ⟨ θ3 ⟩ ainstr' <- snext_pc (persist__term ainstr (θ1 ∘ θ2)) ;;
            sexec_block_addr b' ainstr' (persist__term apc' θ3)
        end.

    (* Apply symbolic execution to verify a Hoare triple for a block of instructions.
     * The precondition can mention the pc value a where the block starts.
     * The postcondition can additionally mention the pc value an after execution.
     *)
    Definition sexec_triple_addr {Σ : LCtx}
      (req : Assertion (Σ ▻ a_var∷ty_pc)) (b : list Instr)
      (ens : Assertion (Σ ▻ a_var∷ty_pc ▻ an_var∷ty_pc)) :
      ⊢ M Unit :=
      fun w =>
        ⟨ θ0 ⟩ δ <- demonic_ctx id Σ ;;
        ⟨ θ1 ⟩ a <- demonic (Some a_var) _ ;;
        let δ1 := env.snoc (persist (A := Sub Σ) δ θ1) _ a in
        ⟨ θ2 ⟩ _ <- produce req δ1 ;;
        let a2 := persist__term a θ2 in
        ⟨ θ3 ⟩ na <- sexec_block_addr b a2 a2 ;;
        let δ3 := persist δ1 (θ2 ∘ θ3) in
        consume ens δ3.[an_var∷ty_pc ↦ na].

    End Generic.

    Definition sblock_verification_condition {Σ : LCtx}
      (req : Assertion (Σ ▻ a_var∷ty_pc)) (b : list Instr)
      (ens : Assertion (Σ ▻ a_var∷ty_pc ▻ an_var∷ty_pc)) : ⊢ 𝕊 :=
      fun w =>
        (* SHeapSpec does not perform a leakcheck. We could include one here. *)
        SHeapSpec.run (sexec_triple_addr (M := SHeapSpec) req b ens w).

  End Symbolic.

  Section Shallow.

    Import CStoreT (evalStoreT).
    Import CHeapSpecM CHeapSpecM.notations.

    Section Generic.

    Context {M : Type -> Type} {cm : CHeapSpecM M}.

    Definition cexec_instruction (i : Instr) :
      Val ty_pc -> M (Val ty_pc) :=
      fun a =>
        _ <- produce (instr_prologue i) [env].[a_var∷_ ↦ a] ;;
        _ <- evalStoreT (cexec default_config inline_fuel instr_stm) (instr_args i) ;;
        na <- angelic _ ;;
        _ <- consume (instr_epilogue i) [env].[a_var∷ty_pc ↦ a].[an_var∷_ ↦ na] ;;
        pure na.

    Fixpoint cexec_block_addr (b : list Instr) :
      Val ty_pc -> Val ty_pc -> M (Val ty_pc) :=
      fun ainstr apc =>
        match b with
        | nil       => pure apc
        | cons i b' =>
            _ <- assert_formula (ainstr = apc) ;;
            apc' <- cexec_instruction i apc ;;
            ainstr' <- cnext_pc_m ainstr ;;
            cexec_block_addr b' ainstr' apc'
        end.

    Definition cexec_triple_addr {Σ : LCtx}
      (req : Assertion (Σ ▻ a_var∷ty_pc)) (b : list Instr)
      (ens : Assertion (Σ ▻ a_var∷ty_pc ▻ an_var∷ty_pc)) :
      M unit :=
      lenv <- demonic_ctx Σ ;;
      a    <- demonic _ ;;
      _    <- produce req lenv.[a_var∷ty_pc ↦ a] ;;
      na   <- cexec_block_addr b a a ;;
      consume ens lenv.[a_var∷ty_pc ↦ a].[an_var∷ty_pc ↦ na].

    Import (hints) CStoreT.

    Context {RM : forall {A}, relation A -> relation (M A)} {mm : MHeapSpecM M (@RM)}.

    #[export] Instance mon_cexec_instruction {i a} :
      Proper (RM eq) (cexec_instruction i a).
    Proof. unfold cexec_instruction. solve_monotonic. Qed.

    #[export] Instance mon_cexec_block_addr {instrs ainstr apc} :
      Proper (RM eq) (cexec_block_addr instrs ainstr apc).
    Proof. revert ainstr apc. induction instrs; cbn [cexec_block_addr]; solve_monotonic. Qed.

    End Generic.

    Definition cblock_verification_condition {Σ : LCtx}
      (req : Assertion (Σ ▻ a_var∷ty_pc)) (b : list Instr)
      (ens : Assertion (Σ ▻ a_var∷ty_pc ▻ an_var∷ty_pc)) : Prop :=
      (* CHeapSpec.run does not perform a leakcheck. We could include one here. *)
      CHeapSpec.run (cexec_triple_addr (M := CHeapSpec) req b ens).

  End Shallow.

  Section AnnotatedBlockVerification.

    (* What a debug break does: see [DebugBreakMode]. *)
    Context (mode : DebugBreakMode).

    Section Symbolic.

      Import ModalNotations.
      Import SHeapSpecM SHeapSpecM.notations.

      Section Generic.

      Context {M : TYPE -> TYPE} {sm : SHeapSpecM M}.

      (* Like [sexec_block_addr], but also executes ghost code. A debug break
         reports the current path condition and heap, and then either ends
         the block or fails, depending on [mode]. *)
      Fixpoint sexec_annotated_block_addr (b : list (AnnotInstr Instr)) :
        ⊢ STerm ty_pc -> STerm ty_pc -> M (STerm ty_pc) :=
        fun w0 ainstr apc =>
          match b with
          | nil       => pure apc
          | cons instr b' =>
              match instr with
              | AnnotInstruction i =>
                  ⟨ θ1 ⟩ _       <- assert_formula (msg_jumped ainstr apc)
                                      (formula_relop bop.eq ainstr apc) ;;
                  ⟨ θ2 ⟩ apc'    <- sexec_instruction i (persist__term apc θ1) ;;
                  ⟨ θ3 ⟩ ainstr' <- snext_pc (persist__term ainstr (θ1 ∘ θ2)) ;;
                  sexec_annotated_block_addr b' ainstr' (persist__term apc' θ3)
              | AnnotDebugBreak =>
                  let msg (h0 : SHeap w0) :=
                    amsg.mk
                      {| debug_blockver_pathcondition := wco w0;
                         debug_blockver_heap := h0
                      |} in
                  match mode with
                  | BreakEndsBlock => debug msg (pure apc)
                  | BreakFails     => error msg
                  end
              | AnnotLemmaInvocation l es =>
                  let args := seval_exps [env] es in
                  ⟨ θ1 ⟩ _ <- call_lemma (LEnv l) args ;;
                  sexec_annotated_block_addr b'
                    (persist__term ainstr θ1)
                    (persist__term apc θ1)
              end
          end.

      Definition sexec_annotated_block_triple_addr {Σ : LCtx}
        (req : Assertion (Σ ▻ a_var∷ty_pc)) (b : list (AnnotInstr Instr))
        (ens : Assertion (Σ ▻ a_var∷ty_pc ▻ an_var∷ty_pc)) :
        ⊢ M Unit :=
        fun _ =>
          ⟨ θ1 ⟩ lenv1 <- demonic_ctx id Σ ;;
          ⟨ θ2 ⟩ a2 <- demonic (Some a_var) _ ;;
          let lenv2 := env.snoc (persist (A := Sub Σ) lenv1 θ2) _ a2 in
          ⟨ θ3 ⟩ _ <- produce req lenv2 ;;
          let a3 := persist__term a2 θ3 in
          ⟨ θ4 ⟩ na <- sexec_annotated_block_addr b a3 a3 ;;
          let lenv4 := persist lenv2 (θ3 ∘ θ4) in
          consume ens lenv4.[an_var∷ty_pc ↦ na].

      End Generic.

      (* This is a VC for triples, for doubles we probably need to talk
       about the continuation of a block. *)
      Definition sannotated_block_verification_condition {Σ : LCtx}
        (req : Assertion (Σ ▻ a_var∷ty_pc)) (b : list (AnnotInstr Instr))
        (ens : Assertion (Σ ▻ a_var∷ty_pc ▻ an_var∷ty_pc)) : ⊢ 𝕊 :=
        (* SHeapSpec does not perform a leakcheck. We could include one here. *)
        fun w => SHeapSpec.run (sexec_annotated_block_triple_addr (M := SHeapSpec) req b ens w).

    End Symbolic.

    Section Shallow.

      Import CHeapSpecM CHeapSpecM.notations.

      Section Generic.

      Context {M : Type -> Type} {cm : CHeapSpecM M}.

      Fixpoint cexec_annotated_block_addr (b : list (AnnotInstr Instr)) :
        Val ty_pc -> Val ty_pc -> M (Val ty_pc) :=
        fun ainstr apc =>
          match b with
          | nil       => pure apc
          | cons instr b' =>
              match instr with
              | AnnotInstruction i =>
                  _ <- assert_formula (ainstr = apc) ;;
                  apc' <- cexec_instruction i apc ;;
                  ainstr' <- cnext_pc_m ainstr ;;
                  cexec_annotated_block_addr b' ainstr' apc'
              | AnnotDebugBreak =>
                  match mode with
                  | BreakEndsBlock => debug (pure apc)
                  | BreakFails     => error
                  end
              | AnnotLemmaInvocation l es =>
                  let args := evals es [env] in
                  _ <- call_lemma (LEnv l) args ;;
                  cexec_annotated_block_addr b' ainstr apc
              end
          end.

      Definition cexec_annotated_block_triple_addr {Σ}
        (req : Assertion (Σ ▻ a_var∷ty_pc)) (b : list (AnnotInstr Instr))
        (ens : Assertion (Σ ▻ a_var∷ty_pc ▻ an_var∷ty_pc)) :
        M unit :=
        lenv <- demonic_ctx Σ ;;
        a  <- demonic _ ;;
        _  <- produce req lenv.[a_var∷ty_pc ↦ a] ;;
        na <- cexec_annotated_block_addr b a a ;;
        consume ens lenv.[a_var∷ty_pc ↦ a].[an_var∷ty_pc ↦ na].

      Import (hints) CStoreT.

      Context {RM : forall {A}, relation A -> relation (M A)} {mm : MHeapSpecM M (@RM)}.

      #[export] Instance mon_cexec_annotated_block_addr {instrs ainstr apc} :
        Proper (RM eq) (cexec_annotated_block_addr instrs ainstr apc).
      Proof.
        revert ainstr apc.
        induction instrs; cbn [cexec_annotated_block_addr]; try solve_monotonic.
        destruct a; try destruct mode; solve_monotonic.
      Qed.

      End Generic.

      Definition cannotated_block_verification_condition {Σ : LCtx}
        (req : Assertion (Σ ▻ a_var∷ty_pc)) (b : list (AnnotInstr Instr))
        (ens : Assertion (Σ ▻ a_var∷ty_pc ▻ an_var∷ty_pc)) : Prop :=
        (* CHeapSpec.run does not perform a leakcheck. We could include one here. *)
        CHeapSpec.run (cexec_annotated_block_triple_addr (M := CHeapSpec) req b ens).

    End Shallow.

  End AnnotatedBlockVerification.

End BlockVerifierOn.

Module MakeBlockVerifier
  (Import B    : Base)
  (Import SIG  : Signature B)
  (Import PROG : Program B)
  (Import PLOG : ProgramLogic B SIG PROG)
  (Import SHAL : ShallowExecOn B SIG PROG PLOG)
  (Import SYMB : SymbolicExecOn B SIG PROG PLOG)
  (Import ANN  : BlockVerifierAnnotOn B PROG)
  (Import KIT  : BlockVerifierKit B SIG PROG PLOG).

  Include BlockVerifierOn B SIG PROG PLOG SHAL SYMB ANN KIT.

End MakeBlockVerifier.
