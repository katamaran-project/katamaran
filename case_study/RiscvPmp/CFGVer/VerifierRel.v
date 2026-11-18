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

(* ======================================================================== *)

(* CFGVer/VerifierRel.v — concrete mirror, relational bridge, soundness.    *)
(*                                                                          *)
(* Split out of Verifier.v (2026-07-27): everything in the verifier that    *)
(* needs the binary Iris model or the shallow/refine executors.             *)
(*   Shallow    — cexec_cfg_addr (concrete, propositional)                  *)
(*   Relational — rexec_cfg_addr, the soundness bridge via rsolve, plus the *)
(*                RefineCompat instances and itable_rel/etable_rel          *)
(*   Soundness  — ptsto_instrs + the pieces Adequacy.v's myWP2 chain reuses *)
(*                (sound_exec_instruction, ptsto_instrs_lookup)             *)
(*                                                                          *)
(* Kept OUT of Verifier.v so Contracts.v / GenContract.v / Example/*.v pay  *)
(* neither the ~0.98 GB Iris model nor the ~0.31 GB shallow/refine stack.   *)
(* Required by TablesRel.v, Adequacy.v and EndToEnd.v.                      *)
(* ======================================================================== *)

From Coq Require Import
     Classes.Morphisms_Prop
     ZArith.ZArith
     Lists.List
     micromega.Lia
     Strings.String.
From Equations Require Import
     Equations.
From Katamaran Require Import
  (* Iris.Instance *) Iris.BinaryInstance
     Iris.Base
     Notations
     Semantics
     Bitvector
     Refinement.Monads
     Sep.Hoare
     Specification
     Symbolic.Propositions
     Symbolic.Solver
     Symbolic.Worlds
     MicroSail.ShallowExecutor
     MicroSail.ShallowSoundness
     MicroSail.SymbolicExecutor
     MicroSail.RefineExecutor
     MicroSail.Soundness
     RiscvPmp.CFGVer.Spec
     RiscvPmp.CFGVer.SpecIris
     RiscvPmp.CFGVer.Verifier
     RiscvPmp.CFGVer.TablesRel
     RiscvPmp.IrisModel
     RiscvPmp.IrisModelBinary
     RiscvPmp.IrisInstance
     RiscvPmp.IrisInstanceBinary
     RiscvPmp.Machine
     RiscvPmp.Sig.
From iris.base_logic Require lib.gen_heap lib.iprop invariants.
From iris.bi Require interface big_op.
From iris.algebra Require dfrac.
From iris.program_logic Require weakestpre adequacy.
From iris.proofmode Require string_ident tactics.
From stdpp Require namespaces.
From stdpp Require Import gmap.

Import RiscvPmpProgram.

Set Implicit Arguments.
Import ctx.resolution.
Import ctx.notations.
Import env.notations.
Import ListNotations.
Open Scope string_scope.
Open Scope ctx_scope.
Open Scope Z_scope.


Import RiscvPmpIrisBase2 RiscvPmpIrisInstance2.

Section CFGVerificationDerived.

  Import RiscvPmpCFGVerifExecutor.
  Import RiscvPmpCFGVerifShalExecutor.

  Section Shallow.

    Import CStoreSpec (evalStoreSpec).
    Import CHeapSpec CHeapSpec.notations.

    Definition cexec_instruction (i : AST) :
      RelVal ty_xlenbits -> RelVal ty_xlenbits -> RelVal ty_word ->
      CHeapSpec (RelVal ty_xlenbits) :=
      let inline_fuel := 10%nat in
      fun a np w =>
        _ <- produce
               (exec_instruction_prologue i)
               [env].["a"∷_ ↦ a].["np"∷_ ↦ np].["w"∷_ ↦ w] ;;
        _ <- evalStoreSpec (cexec inline_fuel (FunDef step)) [env] ;;
        na <- angelic _ ;;
        _ <- consume
               (exec_instruction_epilogue i)
               [env].["a"∷ty_xlenbits ↦ a].["an"∷_ ↦ na].["w"∷_ ↦ w] ;;
        pure na.

    Definition cgc_heap (h : SCHeap) : SCHeap :=
      List.filter (fun c => negb (is_encodes_instr c)) h.

    Definition cchunk_gc : CHeapSpec unit :=
      fun POST h => POST tt (cgc_heap h).

    (* The whole content of refine_chunk_gc (plan step 2d): instantiation      *)
    (* commutes with the chunk filter.  Nearly free because `inst` preserves   *)
    (* chunk_user's PREDICATE HEAD (Chunks.v: inst (chunk_user p ts) ι =       *)
    (* chunk_user p (inst ts ι)) and is_encodes_instr inspects only that head, *)
    (* so the filter predicate is invariant under `inst` and List.filter       *)
    (* commutes with List.map.                                                 *)
    (* Generic; belongs in a list library (theories/Prelude.v) rather than    *)
    (* here.  Kept local for now to avoid a framework-wide rebuild — move it  *)
    (* together with Verifier.v's find_map/ctx_len when those go up.          *)
    Lemma filter_map_comm {A B : Type} (f : A -> B) (p : A -> bool) (q : B -> bool) :
      (forall a, q (f a) = p a) ->
      forall l, List.filter q (List.map f l) = List.map f (List.filter p l).
    Proof.
      intros Hpq l. induction l as [|a l IHl]; cbn; [reflexivity|].
      rewrite Hpq. destruct (p a); cbn; [f_equal|]; exact IHl.
    Qed.

    Lemma inst_gc_heap {Σ} (sh : SHeap Σ) (ι : Valuation Σ) :
      inst (gc_heap sh) ι = cgc_heap (inst sh ι).
    Proof.
      unfold gc_heap, cgc_heap.
      symmetry. apply filter_map_comm.
      intros c. destruct c; reflexivity.
    Qed.

    #[export] Instance mono_cchunk_gc :
      Monotonic (MHeapSpec eq) cchunk_gc.
    Proof. firstorder. Qed.

    (* The GC bind inserted into cexec_cfg_addr's step rewrites the heap and never inspects
       the postcondition, so the equation holds definitionally. *)
    Lemma cgc_binds_heap {A} (k : CHeapSpec A) (Φ : A -> SCHeap -> Prop) (h : SCHeap) :
      (_ <- cchunk_gc ;; k) Φ h = k Φ (cgc_heap h).
    Proof. reflexivity. Qed.

    (* USE THIS ONE, not the equality above, to discharge a hypothesis. *)
    (* `rewrite cgc_binds_heap in H` FAILS: rewrite matches keyed on the LHS *)
    (* head symbol (CHeapSpec.bind), whereas the occurrence actually *)
    (* produced by cexec_instruction's postcondition is already beta-reduced *)
    (* to `cchunk_gc (fun _ h1 => ...) h`.  `apply … in H` unifies up to *)
    (* full conversion instead, so it goes through. *)
    Lemma cgc_binds_heap_fwd {A} (k : CHeapSpec A) (Φ : A -> SCHeap -> Prop) (h : SCHeap) :
      (_ <- cchunk_gc ;; k) Φ h ->
      k Φ (cgc_heap h).
    Proof. now rewrite cgc_binds_heap. Qed.

    (* `words` gives the raw instruction word at each address — the concrete
       counterpart of the word column of the symbolic SInstrTableW
       (Verifier.v).  It stays a SEPARATE gmap from `instrs` (rather than
       fusing it into `instrs`) because `instrs` is what the trusted statement
       surface and TablesRel.v's faith lemmas talk about, whereas `words` is
       supplied by Adequacy.v out of the `∃ v` inside interp_ptsto_instr.  It
       is a total FUNCTION, not a gmap, so the lookup is
       total, so there is no "no word here" case to carry. *)
    (* ---------------------------------------------------------------- *)
    (* Concrete mirrors of Verifier.v's sexec_ghost/sexec_ghosts.        *)
    (*                                                                   *)
    (* AnnotDebugBreak is the IDENTITY here — CHeapSpec.debug is         *)
    (* `fun m => m` (theories/Shallow/Monads.v:1112) — which is exactly  *)
    (* why the symbolic debug node needs no concrete content.  The lemma *)
    (* case is real and mirrors the symbolic call_lemma one-for-one,     *)
    (* which is what makes binding it refinable by ordinary refine_bind. *)
    (* LEnv is qualified for the same reason as in Verifier.v: the       *)
    (* executor functor does not re-export its Specification argument.   *)
    (* ---------------------------------------------------------------- *)
    Definition cexec_ghost (a : Annot) : CHeapSpec unit :=
      match a with
      | AnnotDebugBreak           => debug (pure tt)
      (* REAL as of Phase 4.  Mirrors sexec_ghost's `call_lemma` one-for-one,
         which is what lets ordinary refine_bind dispatch it (rexec_ghosts
         below) instead of needing a bespoke lemma.  `es` lives at the empty
         program context, so the store to evaluate against is `[env]`.
         Previously `pure tt`, matching the symbolic `error` stub; making THIS
         side real while the symbolic side stayed stubbed is the 2026-08-21
         mistake, because then the concrete executor has a heap effect the
         symbolic VC does not account for.  Both sides move together or
         neither does. *)
      | AnnotLemmaInvocation l es =>
          call_lemma (RiscvPmpCFGVerifSpec.LEnv l) (evals es [env])
      (* The CFGVer-local catalogue (Verifier.clem_lemma), mirroring
         sexec_ghost's arm one-for-one; soundness is SpecIris.clemSem. *)
      | AnnotCLemma k =>
          call_lemma (clem_lemma k) [env]
      end.

    (* List.nil/List.cons spelled out rather than []/:: — ctx.notations (in
       scope throughout this file) hijacks list cons, the same trap Tables.v
       and Verifier.v each carry a note about.  Those files fix it with a
       file-wide `Open Scope list_scope`; doing that HERE would change parsing
       across 1400 lines of existing proofs, so the local fix is better. *)
    Fixpoint cexec_ghosts (gs : list Annot) : CHeapSpec unit :=
      match gs with
      | List.nil        => pure tt
      | List.cons a gs' => _ <- cexec_ghost a ;; cexec_ghosts gs'
      end.

    (* cexec_ghosts_pure USED TO LIVE HERE and is DELETED, on purpose.  It
       said `cexec_ghosts gs = pure tt` — true only while every ghost was
       concretely the identity, which the real call_lemma above ends.  Its one
       user, sound_exec_cfg_addr_myWP2 (Adequacy.v), absorbed the two ghost
       binds by rewriting with it; that is now done by sound_cexec_ghosts
       there, an induction over the ghost list resting on call_lemma_sound
       (MicroSail/ShallowSoundness.v) and lemSemCFGVerif (SpecIris.v).  This is
       the Phase 4 soundness obligation PLAN-annotinstr.md said would land
       here, and it lands there instead — the shallow layer has no access to
       the Iris instance, so the obligation cannot be discharged in this
       section at all. *)

    (* ===================================================================== *)
    (* THE CONCRETE MIRROR of the block hook (plans/PLAN-executor-composition) *)
    (*                                                                       *)
    (* `cexec_block` mirrors `sexec_block` (Verifier.v) step for step:        *)
    (* instantiate the block's logic variables angelically, CONSUME its        *)
    (* precondition, PRODUCE its postcondition, resume at the contract's exit. *)
    (* The  *)
    (* angelic_ctx is kept even though BlkAnnot fixes the context to [ctx] (so it  *)
    (* yields [env]) precisely BECAUSE the symbolic side has one: refinement   *)
    (* pairs structurally, and dropping a step here would force a bespoke      *)
    (* lemma where refine_bind would otherwise dispatch.  Same reasoning as    *)
    (* cexec_ghost's `call_lemma` mirroring sexec_ghost's.                     *)
    (*                                                                       *)
    (* The exit pc is the contract's `cfg_exit` INSTANTIATED at the chosen    *)
    (* valuation, mirroring the symbolic `subst (cfg_exit c) evars2`           *)
    (* (PLAN-exit-targets.md; it was `v + blk_off`).  It is a RelVal and is    *)
    (* returned as is: nothing here needs it to be SyncVal, because the       *)
    (* resumed executor's own RVToOption probe is where that is decided.      *)
    (* ===================================================================== *)
    (* AT GIVEN FIXED PARAMETERS (PLAN-arrv-auto D1/D5, R2 "pinned
       mirror"): mirrors Verifier.sexec_block_at -- only the ENTRY
       parameters are angelic, the fixed ones are `fx`.  A loop's self-call
       (cexec_cfg_addr's self arm) supplies the caller's own fixed
       parameters, read off the run's valuation (cself_of). *)
    Definition cexec_block_at (b : BlkAnnot) (fx : Valuation (blk_fixed b))
        (v : bv xlenbits) : CHeapSpec (RelVal ty_xlenbits) :=
      ent <- lift_purespec (CPureSpec.angelic_ctx (blk_entry b)) ;;
      let ι := env.cat fx ent in
      _ <- consume (extend_to_minimal_pre (cfg_precondition (blk_contract b))) ι.["a"∷ty_xlenbits ↦ ty.SyncVal v] ;;
      let ex := inst (T := fun Σ => Term Σ ty_xlenbits)
                  (cfg_exit (blk_contract b)) ι in
      _ <- produce (cfg_postcondition (blk_contract b))
             ι.["a"∷ty_xlenbits ↦ ty.SyncVal v].["an"∷ty_xlenbits ↦ ex] ;;
      pure ex.

    (* An ordinary firing: every parameter angelic, the fixed ones first,
       mirroring Verifier.sexec_block. *)
    Definition cexec_block (b : BlkAnnot) (v : bv xlenbits) :
      CHeapSpec (RelVal ty_xlenbits) :=
      fx <- lift_purespec (CPureSpec.angelic_ctx (blk_fixed b)) ;;
      cexec_block_at b fx v.

    (* THE CONCRETE SELF-CALL (R2): the loop's block with its fixed
       parameters already instantiated.  The symbolic side's
       `SelfCall Σ0` carries them as terms over the run's context; the
       concrete side reads them off the run's valuation `ι0`, which is what
       rexec_cfg_addr relates to `trans`. *)
    Definition CSelf : Type := option {b : BlkAnnot & Valuation (blk_fixed b)}.

    Definition cself_of {Σ0 : LCtx} (self : option (SelfCall Σ0))
        (ι0 : Valuation Σ0) : CSelf :=
      option_map (fun sc => existT (sc_blk sc) (inst (sc_fix sc) ι0)) self.

    (* THE CONCRETE AUTO GHOSTS (PLAN-arrv-auto D6a, Emiel "Angelic ghost
       list").  The symbolic auto_open / auto_close only CHOOSE ghosts from a
       scan of the symbolic heap; the concrete side has no such heap, so it
       chooses the ghost list ANGELICALLY.  The refinement (rauto_open,
       rauto_close) instantiates `gs` with the symbolic choice, which is a
       closed `list Annot` (a CLem carries only nat/Z/string/RegIdx).  A local `∃`,
       not CHeapSpec.angelic: that ranges over RelVal only. *)
    Definition cauto_ghosts : CHeapSpec unit :=
      fun Φ h => exists gs, cexec_ghosts gs Φ h.

    (* sexec_before's mirror, as ONE action, so that it pairs with
       sexec_before by one lemma (rexec_before). *)
    Definition cexec_before (ai : AnnotInstr) : CHeapSpec unit :=
      _ <- cexec_ghosts (ai_ghost_before ai) ;; cauto_ghosts.

    (* auto_close runs only at a LOOP VC's stop (Emiel "Only when self =
       Some"), as on the symbolic side. *)
    Definition cauto_close (self : CSelf) : CHeapSpec unit :=
      match self with
      | Some _ => cauto_ghosts
      | None   => pure tt
      end.

    (* THE CONCRETE MIRROR of Verifier.blk_code_in (PLAN-valid-blk-annot.md
       §1c), pointwise: each block instruction is the program's instruction at
       its address, stepping `bv.add v 4` as instrs_of_list does.  Stated
       pointwise rather than as `instrs_of_list v l ⊆ …` so that this file
       need not require Tables.v and so that blk_code_in_sound is a plain
       induction; Adequacy.cblk_code_in_sub turns it into the ⊆ that
       blockSound_span_to_whole takes. *)
    Fixpoint cblk_code_in (instrs : gmap (bv xlenbits) AnnotInstr)
        (v : bv xlenbits) (l : list AST) : Prop :=
      (* List.nil/List.cons spelled out: ctx.notations' `_ :: _` hijacks
         cons here, as for cexec_ghosts above. *)
      match l with
      | List.nil       => True
      | List.cons i l' => (ai_instr <$> instrs) !! v = Some i /\
                          cblk_code_in instrs (bv.add v (bv.of_N 4)) l'
      end.

    (* The block step WITH its containment check, mirroring
       Verifier.sexec_block_chk: an ASSERT here where the symbolic side has an
       `if … else error`, so the concrete run carries the containment fact the
       soundness proof reads (Adequacy.v, the BLOCK branch). *)
    Definition cexec_block_chk (instrs : gmap (bv xlenbits) AnnotInstr)
        (b : BlkAnnot) (v : bv xlenbits) :
      CHeapSpec (RelVal ty_xlenbits) :=
      _ <- assert_formula (cblk_code_in instrs v
             (cfg_instrs
                (blk_contract b))) ;;
      cexec_block b v.

    (* `instrs` is AnnotInstr-valued, mirroring the symbolic SInstrTable.
       Ghosts are FUSED here rather than given a separate channel: they share
       the AST's origin (the `list AnnotInstr` the author wrote), so splitting
       them out would mean proving two halves agree.  Contrast `words` above,
       which is separate precisely because its origin IS separate (supplied by
       Adequacy.v out of interp_ptsto_instr's ∃v) — that split already costs a
       whole wtable_rel/itable_relW_zip family and is not a pattern to copy
       without the same justification.  MEMORY still speaks AST: see
       ptsto_instrs in Section Soundness, fed `ai_instr <$> instrs`. *)
    (* THE CONCRETE STOP TEST (PLAN-exit-targets.md): the pc is exactly the
       exit.  `cexit` is a RelVal so that a block can pass its exit term's
       instantiation through unchanged; a NonSyncVal exit is never hit. *)
    Definition exit_hit (cexit : RelVal ty_xlenbits) (v : bv xlenbits) : bool :=
      bv.eqb v (ty.projLeft cexit) && bv.eqb v (ty.projRight cexit).

    Lemma exit_hit_spec (cexit : RelVal ty_xlenbits) (v : bv xlenbits) :
      exit_hit cexit v = true <-> cexit = ty.SyncVal v.
    Proof.
      destruct cexit as [l r]; unfold exit_hit; cbn -[bv.eqb].
      rewrite andb_true_iff. split.
      - intros [H1 H2].
        apply (reflect_iff _ _ (bv.eqb_spec v l)) in H1.
        apply (reflect_iff _ _ (bv.eqb_spec v r)) in H2. now subst.
      - intros H. injection H as -> ->.
        split; now apply (reflect_iff _ _ (bv.eqb_spec v v)).
    Qed.

    (* RVToOption is an agreement test on the pair; on a public value it is
       [Some].  (It no longer reduces by [cbn]: it decides an equality.) *)
    Lemma RVToOption_sync {A} {eqA : EqDec A} (v : A) : ty.RVToOption (ty.SyncVal v) = Some v.
    Proof. unfold ty.RVToOption; cbn. destruct (eq_dec v v); [reflexivity|congruence]. Qed.

    Fixpoint cexec_cfg_addr (instrs : gmap (bv xlenbits) AnnotInstr)
      (words : bv xlenbits -> bv word) (cexit : RelVal ty_xlenbits) (fuel : nat)
      (* mirror sexec_cfg_addr's arguments.  `self` is the loop's SELF-CALL
         (PLAN-arrv-auto D5, R2 "pinned mirror"), its fixed parameters
         already instantiated (cself_of).  The concrete STOP and SELF-CALL are
         ANGELIC choices, where the symbolic side decides (is_exit / is_head):
         both symbolic tests are sound one way only, so the symbolic side may
         be strictly more decisive.  `first` forbids stopping or calling at
         the entry step, which the soundness side needs: the entry step always
         takes a machine step (Adequacy.v). *)
      (self : CSelf) (first : bool) :
      RelVal ty_xlenbits -> RelVal ty_xlenbits -> CHeapSpec (RelVal ty_xlenbits) :=
      fun apc anp =>
        match fuel with
        | O    => error
        | S n' =>
            match ty.RVToOption apc with
            | None   => error
            | Some v =>
                angelic_binary
                  (if negb first && exit_hit cexit v
                   then (_ <- cauto_close self ;; pure apc) else error)
                (angelic_binary
                  (* THE SELF-CALL: the loop's own block at the caller's fixed
                     parameters, then on at its exit with a demonic nextpc
                     (as for any block firing).  No containment check: the
                     block's code is this very program's. *)
                  (match self with
                   | Some (existT b fx) =>
                       if first then error else
                       apc' <- cexec_block_at b fx v ;;
                       np'  <- demonic _ ;;
                       cexec_cfg_addr instrs words cexit n' self false apc' np'
                   | None => error
                   end)
                  (match instrs !! v with
                   | None    => error
                   | Some ai =>
                     (* BLOCK branch.  A RIGID match, not an angelic choice:
                        both executors read `ai_block` off the SAME `ai`
                        (itable_rel already gives `instrs !! v = Some ai` for
                        the matched symbolic entry), so unlike the exit/execute
                        choice there is nothing one-way to accommodate.  That
                        is the payoff of putting the contract in the payload
                        instead of a parallel table. *)
                     match ai_block ai with
                     | Some b =>
                         apc' <- cexec_block_chk instrs b v ;;
                         (* DEMONIC nextpc, mirroring the symbolic side: no
                            epilogue was consumed here, so nothing forces the
                            nextpc register's value -- see Verifier.v. *)
                         np'  <- demonic _ ;;
                         cexec_cfg_addr instrs words cexit n' self false apc' np'
                     | None =>
                         _ <- cchunk_gc ;;
                         _ <- cexec_before ai ;;
                         apc' <- cexec_instruction (ai_instr ai) apc anp
                                   (ty.SyncVal (words v)) ;;
                         _ <- cexec_ghosts (ai_ghost_after ai) ;;
                         cexec_cfg_addr instrs words cexit n' self false apc' apc'
                     end
                   end))
            end
        end.

    Import (hints) CStoreSpec.

    #[export] Instance mono_cexec_instruction {i a np w} :
      Monotonic (MHeapSpec eq) (cexec_instruction i a np w).
    Proof. typeclasses eauto. Qed.

    (* mono_cexec_cfg_addr's `typeclasses eauto` needs these for the two ghost
       binds, exactly as it needs mono_cchunk_gc for chunk_gc's. *)
    #[export] Instance mono_cexec_ghost {a} :
      Monotonic (MHeapSpec eq) (cexec_ghost a).
    Proof. destruct a; typeclasses eauto. Qed.

    #[export] Instance mono_cexec_ghosts {gs} :
      Monotonic (MHeapSpec eq) (cexec_ghosts gs).
    Proof. induction gs; cbn; typeclasses eauto. Qed.

    #[export] Instance mono_cauto_ghosts :
      Monotonic (MHeapSpec eq) cauto_ghosts.
    Proof.
      intros P Q PQ h [gs H]. exists gs.
      exact (mono_cexec_ghosts PQ h H).
    Qed.

    #[export] Instance mono_cexec_before {ai} :
      Monotonic (MHeapSpec eq) (cexec_before ai).
    Proof. unfold cexec_before. typeclasses eauto. Qed.

    #[export] Instance mono_cauto_close {self} :
      Monotonic (MHeapSpec eq) (cauto_close self).
    Proof. destruct self; cbn; typeclasses eauto. Qed.

    #[export] Instance mono_cexec_block_at {b fx v} :
      Monotonic (MHeapSpec eq) (cexec_block_at b fx v).
    Proof. unfold cexec_block_at. typeclasses eauto. Qed.

    #[export] Instance mono_cexec_block {b v} :
      Monotonic (MHeapSpec eq) (cexec_block b v).
    Proof. unfold cexec_block. typeclasses eauto. Qed.

    #[export] Instance mono_cexec_block_chk {instrs b v} :
      Monotonic (MHeapSpec eq) (cexec_block_chk instrs b v).
    Proof. unfold cexec_block_chk, cexec_block. typeclasses eauto. Qed.

    #[export] Instance mono_cexec_cfg_addr {instrs words cexit fuel self first apc anp} :
      Monotonic (MHeapSpec eq) (cexec_cfg_addr instrs words cexit fuel self first apc anp).
    Proof.
      revert first apc anp. induction fuel; intros first apc anp.
      - typeclasses eauto.
      - cbn [cexec_cfg_addr]. destruct (ty.RVToOption apc) as [v|].
        + cbn [CHeapSpec.angelic_binary].
          destruct (negb first && exit_hit cexit v);
            destruct self as [[b fx]|]; destruct first;
            cbn [CHeapSpec.pure CHeapSpec.error bind];
            try destruct (instrs !! v) as [ai|]; try destruct (ai_block ai);
            unfold cexec_block_chk, cexec_block; typeclasses eauto.
        + typeclasses eauto.
    Qed.

  End Shallow.

  (* ====================================================================== *)
  (* Relational layer                                                        *)
  (*                                                                         *)
  (* The relational layer connects the concrete (C) and symbolic (S)        *)
  (* executors via ℛ⟦R⟧, the logical relation used by `rsolve`.             *)
  (*                                                                         *)
  (* rexec_cfg_addr: the key lemma, refining the gmap concrete executor  *)
  (*   by the term-table symbolic executor under table faithfulness.        *)
  (*   Proved by iInduction on fuel; the is_exit/lookup_instr double         *)
  (*   destruct is discharged sequentially across its four subgoals.        *)
  (*                                                                         *)
  (* RefineCompat instances export the relational lemmas for use by rsolve:  *)
  (*   refine_compat_cfg_verification_condition — key instance that    *)
  (*   lets rsolve close goals of the form                                  *)
  (*   RSat RProp (ccfg_vc ...) (scfg_vc ...)                     *)
  (* ====================================================================== *)
  Section Relational.

    Import iris.proofmode.tactics logicalrelation logicalrelation.notations.
    Import RiscvPmpIrisInstanceWithContracts.StoreSpec.
    Import RiscvPmpIrisInstanceWithContracts.
    Import RiscvPmpSignature.HeapSpec.
    Import RSolve HeapSpec.

    (* Second RVal argument: the incoming nextpc value, a PARAMETER rather   *)
    (* than a per-step existential (exec_instruction_prologue, Verifier.v).  *)
    (* Note this is CHEAPER than the pre-2026-07-31 version despite the      *)
    (* extra arrow — the prologue's demonic/refine_demonic pairing is gone,  *)
    (* replaced by an env entry rsolve discharges from the new hypothesis.   *)
    Lemma rexec_instruction (i : AST) {w} :
      ⊢ ℛ⟦RVal ty_xlenbits -> RVal ty_xlenbits -> RVal ty_word ->
           RHeapSpec (RVal ty_xlenbits)⟧
          (cexec_instruction i)
          (sexec_instruction (w := w) i).
    Proof.
      unfold cexec_instruction, sexec_instruction. rsolve.
    Qed.

    #[export] Instance refine_compat_exec_instruction {i : AST} {w} :
      RefineCompat (RVal ty_xlenbits -> RVal ty_xlenbits -> RVal ty_word ->
                    RHeapSpec (RVal ty_xlenbits))
        (cexec_instruction i) w (sexec_instruction (w := w) i) _ :=
      MkRefineCompat (rexec_instruction i).

    (* refine_chunk_gc: the GC step is sound relationally for any chunk,
       not just encodes_instr — its whole content is inst_gc_heap
       (Shallow section above), lifted from the inst/valuation level to the
       Iris/Pred level via RHeap = RInst SHeap SCHeap.  chunk_gc uses
       acc_refl (no world motion), which is why refine_T (not refine_four)
       is enough to discharge the □ᵣ box. *)
    Lemma refine_chunk_gc {w} :
      ⊢ ℛ⟦RHeapSpec RUnit⟧ cchunk_gc (chunk_gc (w := w)).
    Proof.
      unfold cchunk_gc, chunk_gc.
      iIntros (cΦ sΦ) "#rΦ %ch %sh #rh".
      iPoseProof (refine_T with "rΦ") as "rΦ'".
      iApply ("rΦ'" $! tt tt with "[] [rh]").
      - done.
      - iStopProof.
        unfold RHeap, RInst; crushPredEntails3.
        rewrite inst_gc_heap H2.
        reflexivity.
    Qed.

    #[export] Instance refine_compat_chunk_gc {w} :
      RefineCompat (RHeapSpec RUnit) cchunk_gc w (chunk_gc (w := w)) _ :=
      MkRefineCompat refine_chunk_gc.


    Import PureSpec.

    (* THE BLOCK CONTAINMENT CHECK IS SOUND: a passing symbolic blk_code_in
       gives the concrete cblk_code_in at the pc's value.  Per address it is
       lookup_instr_sound; the address steps as `apc + 4` on both sides. *)
    Lemma blk_code_in_at_sound {w} (instrs : gmap (bv xlenbits) AnnotInstr)
        (words : bv xlenbits -> bv word) (tbl : SInstrTableW w) (ι : Valuation w)
        (l : list AST) :
      forall (apc : STerm ty_xlenbits w) (v : bv xlenbits) (k : N),
      blk_code_in_at tbl apc k l = true ->
      itable_relW instrs words tbl ι ->
      inst apc ι = ty.SyncVal v ->
      cblk_code_in instrs (bv.add v (bv.of_N k)) l.
    Proof.
      induction l as [|i l IH]; intros apc v k Hc Hrel Hv; [exact I|].
      cbn [blk_code_in_at] in Hc. cbn [cblk_code_in].
      destruct (lookup_instr tbl _) as [[x ai]|] eqn:Hlk; [|discriminate].
      destruct (eq_dec (ai_instr ai) i) as [<-|]; [|discriminate].
      destruct (lookup_instr_sound _ Hlk Hrel) as (v' & Hv' & Hm & _).
      assert (Ha : inst (T := fun Σ => Term Σ ty_xlenbits)
                     (term_bvadd apc (term_val ty_xlenbits (bv.of_N k))) ι
                   = ty.SyncVal (bv.add v (bv.of_N k)))
        by (cbn; rewrite Hv; reflexivity).
      rewrite Ha in Hv'. injection Hv' as <- _.
      split.
      - rewrite lookup_fmap Hm. reflexivity.
      - assert (E : bv.of_N (n := xlenbits) (k + 4) = bv.add (bv.of_N k) (bv.of_N 4))
          by now rewrite bv.of_N_add.
        pose proof (IH _ _ _ Hc Hrel Hv) as H. rewrite E bv.add_assoc in H. exact H.
    Qed.

    Lemma blk_code_in_sound {w} (instrs : gmap (bv xlenbits) AnnotInstr)
        (words : bv xlenbits -> bv word) (tbl : SInstrTableW w) (ι : Valuation w)
        (l : list AST) :
      forall (apc : STerm ty_xlenbits w) (v : bv xlenbits),
      blk_code_in tbl apc l = true ->
      itable_relW instrs words tbl ι ->
      inst apc ι = ty.SyncVal v ->
      cblk_code_in instrs v l.
    Proof.
      intros apc v Hc Hrel Hv.
      pose proof (@blk_code_in_at_sound w instrs words tbl ι l apc v 0 Hc Hrel Hv) as H.
      change (bv.of_N (n := xlenbits) 0) with (@bv.zero xlenbits) in H.
      rewrite bv.add_zero_r in H. exact H.
    Qed.


    Lemma blk_code_in_sound_repₚ {w} (instrs : gmap (bv xlenbits) AnnotInstr)
        (words : bv xlenbits -> bv word) (tbl : SInstrTableW w)
        (apc : STerm ty_xlenbits w) (v : bv xlenbits) (l : list AST) :
      blk_code_in tbl apc l = true ->
      (itable_relW instrs words tbl ∗
       repₚ (T := fun Σ => Term Σ ty_xlenbits) (ty.SyncVal v) apc ⊢
       ⌜cblk_code_in instrs v l⌝)%I.
    Proof.
      intros Hc.
      constructor.
      intros ι Hpc H.
      cbn in H.
      destruct H as [Hrel Ha].
      cbn. eapply blk_code_in_sound; [exact Hc|exact Hrel|].
      cbn in Ha. now rewrite Ha.
    Qed.

    Lemma rexec_ghosts (gs : list Annot) {w} :
      ⊢ ℛ⟦RHeapSpec RUnit⟧ (cexec_ghosts gs) (sexec_ghosts gs (w := w)).
    Proof.
      iAssert (ℛ⟦□ᵣ (RHeapSpec RUnit)⟧ (cexec_ghosts gs)
                 (fun w' θ => sexec_ghosts gs (w := w'))) as "H".
      { iInduction gs as [| a gs] "IH"; cbn; rsolve.
        2: { iPoseProof (forgetting_unconditionally_drastic with "IH") as "IH2".
             iApply "IH2". }
        (* No `iApply refine_unit` here, and that is not an oversight: it was
           needed ONLY while AnnotLemmaInvocation was an `error` stub, because
           the error case closed trivially and left the debug case's
           `ℛ⟦?RA⟧ () ()` with ?RA still an evar, so the registered
           `ℛ⟦RUnit⟧` hint could not fire.  With a real call_lemma on both
           sides rsolve resolves that evar from the pairing, exactly as
           predicted when the stub went in.  Both cases close here, 915 ms. *)
        destruct a; cbn; rsolve. }
      now iApply (unconditionally_T with "H").
    Qed.

    (* So rsolve dispatches the two ghost binds in sexec_cfg_addr's step the
       way it already dispatches sexec_instruction's, rather than needing them
       spelled out by hand in rexec_cfg_addr below. *)
    #[export] Instance refine_compat_exec_ghosts {gs : list Annot} {w} :
      RefineCompat (RHeapSpec RUnit)
        (cexec_ghosts gs) w (sexec_ghosts gs (w := w)) _ :=
      MkRefineCompat (rexec_ghosts gs).

    (* ---- THE AUTO GHOSTS (PLAN-arrv-auto D6a) ---------------------------
       The concrete side has no opened-cells record (it is symbolic
       bookkeeping, not mirrored), so the relation on it is trivial.  Each
       lemma instantiates cauto_ghosts' angelic `gs` with the list the
       symbolic scan chose, then is rexec_ghosts.  Developed in
       Example/ZZD6aRefineProbe.v. *)
    Definition ROpened : Rel SOpened unit :=
      MkRel (fun _ w _ => True%I).

    Lemma rprop_exists {A} (P : A -> Prop) (x : A) {w : World} (s : 𝕊 w) :
      ℛ⟦LogicalSoundness.RProp⟧ (P x) s -∗
      ℛ⟦LogicalSoundness.RProp⟧ (exists y, P y) s.
    Proof.
      unfold LogicalSoundness.RProp; cbn.
      iIntros "H HS". iDestruct ("H" with "HS") as %Hp.
      iPureIntro. now exists x.
    Qed.

    Lemma rauto_close {w} (os : SOpened w) :
      ⊢ ℛ⟦RHeapSpec RUnit⟧ cauto_ghosts (auto_close os).
    Proof.
      iIntros (cΦ sΦ) "rΦ %ch %sh rh".
      unfold auto_close, cauto_ghosts.
      iApply (rprop_exists _ (auto_close_lems os sh)).
      iApply (rexec_ghosts (auto_close_lems os sh) with "rΦ rh").
    Qed.

    Lemma rauto_open (i : AST) {w} (os : SOpened w) :
      ⊢ ℛ⟦RHeapSpec ROpened⟧ cauto_ghosts (auto_open i os).
    Proof.
      iIntros (cΦ sΦ) "rΦ %ch %sh rh".
      unfold auto_open, cauto_ghosts.
      destruct (auto_open_pick i sh) as [[[[k s] t] p]|].
      - iApply (rprop_exists _ (List.cons (AnnotCLemma (clem_arrv_take_first k s t)) List.nil)).
        iApply (rexec_ghosts with "[rΦ] rh").
        iIntros (w1 θ1) "!> %cu %su _ %ch1 %sh1 rh1".
        (* the _drastic form: the plain one leaves acc_trans θ1 acc_refl *)
        iPoseProof (forgetting_unconditionally_drastic with "rΦ") as "rΦ1".
        iApply ("rΦ1" with "[] rh1"). now cbn.
      - iApply (rprop_exists _ List.nil). cbn [cexec_ghosts]. unfold CHeapSpec.pure.
        iPoseProof (unconditionally_T with "rΦ") as "rΦ0".
        iApply ("rΦ0" with "[] rh"). now cbn.
    Qed.

    Lemma rexec_before (ai : AnnotInstr) {w} (os : SOpened w) :
      ⊢ ℛ⟦RHeapSpec ROpened⟧ (cexec_before ai) (sexec_before ai os).
    Proof.
      unfold cexec_before, sexec_before.
      iApply (HeapSpec.refine_bind (RA := RUnit) with "[] []").
      - iApply rexec_ghosts.
      - iIntros (w1 θ1) "!> %cu %su _". iApply rauto_open.
    Qed.

    (* ---- THE BLOCK STEP'S REFINEMENT -------------------------------------
       `sexec_block` and `cexec_block` are structural mirrors, so rsolve
       dispatches all three binds AND -- now that the concrete exit pc is
       written with `bop.evalRel bop.bvadd` rather than
       `ty.SyncVal (bv.add ..)` -- the exit-pc value goals too, through
       refine_compat_term_binop.

       What is left is the ENTRY pc.  It now flows through the consume's
       ENVIRONMENT rather than only into the final `pure`, so it is needed one
       world hop in: the goal is
       `forgetting ω0 (ℛ⟦RInst⟧ (SyncVal v) (persist ta ω))` while `Ha` sits at
       the composed `acc_trans ω ω0`.  forgetting_trans splits that so
       iModIntro (forgetting is a Modality, UnifLogic.v:1121) strips the outer
       hop off goal and hypothesis together, leaving exactly
       refine_inst_persist's shape.

       TWO DEAD ENDS, both of which look right.  `rewrite <- forgetting_repₚ`
       fires on NOTHING -- `ℛ⟦RInst⟧` is not syntactically `repₚ`, so it
       silently no-ops and the goals come back byte-identical.  And
       refine_inst_persist cannot be applied directly: its conclusion is a bare
       ℛ, not a `forgetting` of one.

       Developed in Example/ZZBlkProbe.v -- pet OOMs at 7.6 GB opening THIS
       file at any position, so the goals are unreadable in place. *)
    Lemma rexec_block_at (b : BlkAnnot) (fx : Valuation (blk_fixed b)) (v : bv xlenbits)
        {w : World} (sevs : SHeapSpec.EvList w) (sfx : Sub (blk_fixed b) w) (ta : STerm ty_xlenbits w) :
      ⊢ (ℛ⟦RNEnv LVar (blk_fixed b)⟧ fx sfx -∗
         ℛ⟦RVal ty_xlenbits⟧ (ty.SyncVal v) ta -∗
         ℛ⟦RHeapSpec (RVal ty_xlenbits)⟧ (cexec_block_at b fx v) (sexec_block_at b sevs sfx ta)).
    Proof.
      iIntros "#Hf #Ha".
      unfold cexec_block_at, sexec_block_at.
      rsolve.
      (* rsolve closes the HEAP goals on its own (the value goals are the ones
         it cannot, since `Hf`/`Ha` are hypotheses rather than instances).
         Developed in Example/ZZBlkExitProbe.v / ZZBlkAtProbe.v. *)
      all: try solve [rsolve].
      (* Four value goals remain, each one or two world hops in: the ENTRY pc;
         the block valuation `fx ►► ent` (twice: once per environment it is
         threaded through); and the EXIT pc, the block contract's cfg_exit
         instantiated at that valuation -- `inst e ι` against `subst e ζ`,
         i.e. refine_inst_subst fed the (persisted) valuation refinement.
         `AT := Sub _` must be given: the valuation refinement is stated at
         `RNEnv`, which only unifies with RInst's `Sub` once the carrier is
         named. *)
      all: rewrite ?forgetting_trans; iModIntro.
      all: try (iApply (refine_inst_persist with "Ha"); fail).
      all: try (iApply (refine_inst_subst (T := fun Σ => Term Σ ty_xlenbits));
                iApply (refine_inst_persist (AT := Sub (blk_ctx b))); iModIntro).
      all: iApply (refine_namedenv_cat with "[] []");
           [iApply (refine_inst_persist with "Hf") | iAssumption].
    Qed.

    (* An ordinary firing: the fixed parameters are angelic too, and rsolve
       pairs that choice, leaving exactly rexec_block_at. *)
    Lemma rexec_block (b : BlkAnnot) (v : bv xlenbits) {w : World} (ta : STerm ty_xlenbits w) :
      ⊢ (ℛ⟦RVal ty_xlenbits⟧ (ty.SyncVal v) ta -∗
         ℛ⟦RHeapSpec (RVal ty_xlenbits)⟧ (cexec_block b v) (sexec_block b ta)).
    Proof.
      iIntros "#Ha".
      unfold cexec_block, sexec_block.
      rsolve.
      iApply (rexec_block_at with "[] []"); [iAssumption | iApply (refine_inst_persist with "Ha")].
    Qed.
  (* CONVOY ELIMINATION, for a match whose motive mentions its own scrutinee
     on the LEFT of an equation (`match S as o return S = o -> T`): a plain
     `destruct … eqn:` abstracts the motive's LHS too, and the branches stop
     typechecking.  Abstracting the scrutinee only, as this lemma does, hands
     both branch obligations their equation intact.  (Its first user, the
     dead-variable drop's refinement, was removed in PLAN-cleanup Phase 3.) *)
  Lemma option_convoy {X : Type} {T : Type} {S : option X} {P : T -> Prop}
      (f : forall v : X, S = Some v -> T) (g : S = None -> T)
      (Hf : forall v (e : S = Some v), P (f v e))
      (Hg : forall e : S = None, P (g e)) :
    P (match S as o return S = o -> T with
       | Some v => f v
       | None   => g
       end eq_refl).
  Proof.
    revert f g Hf Hg. generalize (@eq_refl _ S).
    destruct S as [v|]; intros e f g Hf Hg; [apply Hf | apply Hg].
  Qed.

    (* Since sexec_cfg_addr stopped offering an angelic exit/execute choice
       (Verifier.v, 2026-09-07), the symbolic side of this refinement is a
       SINGLE branch while cexec_cfg_addr still produces a disjunction.  These
       pick the matching disjunct.  Same principle as
       theories/Refinement/Monads.v's refine_purespec_mono -- RProp is
       "symbolic implies concrete", so weakening the concrete side is free --
       specialised to `\/` so it can be iApply'd directly. *)
    Lemma rprop_left {w : World} (c1 c2 : Prop) (s : 𝕊 w) :
      ℛ⟦LogicalSoundness.RProp⟧ c1 s -∗
      ℛ⟦LogicalSoundness.RProp⟧ (c1 \/ c2) s.
    Proof.
      unfold LogicalSoundness.RProp; cbn.
      iIntros "H1 Hs". iDestruct ("H1" with "Hs") as "%Hc". iPureIntro. now left.
    Qed.

    Lemma rprop_right {w : World} (c1 c2 : Prop) (s : 𝕊 w) :
      ℛ⟦LogicalSoundness.RProp⟧ c2 s -∗
      ℛ⟦LogicalSoundness.RProp⟧ (c1 \/ c2) s.
    Proof.
      unfold LogicalSoundness.RProp; cbn.
      iIntros "H2 Hs". iDestruct ("H2" with "Hs") as "%Hc". iPureIntro. now right.
    Qed.

    (* A concrete-only conjunct the caller can supply outright: what a
       concrete assert_formula reduces to when the symbolic side has no
       matching assert (cexec_block_chk against a passed blk_code_in). *)
    Lemma rprop_and {w : World} (c1 c2 : Prop) (s : 𝕊 w) :
      c1 ->
      ℛ⟦LogicalSoundness.RProp⟧ c2 s -∗
      ℛ⟦LogicalSoundness.RProp⟧ (c1 /\ c2) s.
    Proof.
      unfold LogicalSoundness.RProp; cbn.
      iIntros (H1) "H2 Hs". iDestruct ("H2" with "Hs") as "%Hc". iPureIntro. now split.
    Qed.

    (* THE CHECKED BLOCK STEP.  A failed symbolic check is `error`, which
       refines anything; a passed one yields the concrete assert's fact by
       blk_code_in_sound_repₚ, after which the step is rexec_block. *)
    Lemma rexec_block_chk (instrs : gmap (bv xlenbits) AnnotInstr)
        (words : bv xlenbits -> bv word)
        (b : BlkAnnot) (v : bv xlenbits)
        {w : World} (tbl : SInstrTableW w) (ta : STerm ty_xlenbits w) :
      ⊢ (itable_relW instrs words tbl -∗
         ℛ⟦RVal ty_xlenbits⟧ (ty.SyncVal v) ta -∗
         ℛ⟦RHeapSpec (RVal ty_xlenbits)⟧ (cexec_block_chk instrs b v)
                                          (sexec_block_chk tbl b ta)).
    Proof.
      iIntros "#Hi #Ha".
      unfold cexec_block_chk, sexec_block_chk.
      destruct (blk_code_in tbl ta _) eqn:Hc.
      - iPoseProof (blk_code_in_sound_repₚ instrs words tbl ta v _ Hc with "[$Hi $Ha]")
          as "%Hcode".
        iIntros (cΦ sΦ) "rΦ %ch %sh rh".
        (* the concrete assert_formula reduces to `Hcode ∧ cexec_block ..` *)
        unfold CHeapSpec.bind, CHeapSpec.assert_formula, CHeapSpec.lift_purespec,
          CPureSpec.assert_formula, CPureSpec.assert_pathcondition.
        (* `rprop_and c2 s H1`: w and c1 are implicit *)
        iApply (rprop_and _ _ Hcode).
        iApply (rexec_block b v ta with "Ha rΦ rh").
      - iApply HeapSpec.refine_error.
    Qed.

    (* ---- rsolve support for rexF0 / rexFS (PLAN-cleanup Phase 3) ---------
       The executor proof is `rsolve` over these instances plus the induction
       hypothesis, posed as a LOCAL instance (a hypothesis of class type is an
       instance).  `rexec_block_chk` cannot be one: its `words` appears in
       neither executor, so a search could not fix it; the proof poses it
       locally too, from `rexec_block_chk_sep`. *)
    Lemma refine_angelic_binary_right {SA CA} (RA : Rel SA CA) (c1 c2 : CHeapSpec CA)
        {w} (s : SHeapSpec SA w) :
      (ℛ⟦RHeapSpec RA⟧ c2 s ⊢ ℛ⟦RHeapSpec RA⟧ (CHeapSpec.angelic_binary c1 c2) s)%I.
    Proof.
      iIntros "H %cΦ %sΦ rΦ %ch %sh rh".
      unfold CHeapSpec.angelic_binary. iApply rprop_right. iApply ("H" with "rΦ rh").
    Qed.

    Lemma refine_angelic_binary_left {SA CA} (RA : Rel SA CA) (c1 c2 : CHeapSpec CA)
        {w} (s : SHeapSpec SA w) :
      (ℛ⟦RHeapSpec RA⟧ c1 s ⊢ ℛ⟦RHeapSpec RA⟧ (CHeapSpec.angelic_binary c1 c2) s)%I.
    Proof.
      iIntros "H %cΦ %sΦ rΦ %ch %sh rh".
      unfold CHeapSpec.angelic_binary. iApply rprop_left. iApply ("H" with "rΦ rh").
    Qed.

    Lemma rexec_block_chk_sep (instrs : gmap (bv xlenbits) AnnotInstr)
        (words : bv xlenbits -> bv word) (b : BlkAnnot) (v : bv xlenbits)
        {w : World} (tbl : SInstrTableW w) (ta : STerm ty_xlenbits w) :
      (itable_relW instrs words tbl ∗ ℛ⟦RVal ty_xlenbits⟧ (ty.SyncVal v) ta ⊢
       ℛ⟦RHeapSpec (RVal ty_xlenbits)⟧ (cexec_block_chk instrs b v) (sexec_block_chk tbl b ta))%I.
    Proof. iIntros "[#H1 #H2]". iApply (rexec_block_chk with "H1 H2"). Qed.

    Lemma rexec_block_at_sep (b : BlkAnnot) (fx : Valuation (blk_fixed b)) (v : bv xlenbits)
        {w : World} (sevs : SHeapSpec.EvList w) (sfx : Sub (blk_fixed b) w)
        (ta : STerm ty_xlenbits w) :
      (ℛ⟦RNEnv LVar (blk_fixed b)⟧ fx sfx ∗ ℛ⟦RVal ty_xlenbits⟧ (ty.SyncVal v) ta ⊢
       ℛ⟦RHeapSpec (RVal ty_xlenbits)⟧ (cexec_block_at b fx v) (sexec_block_at b sevs sfx ta))%I.
    Proof. iIntros "[#H1 #H2]". iApply (rexec_block_at with "H1 H2"). Qed.

    #[export] Instance refine_compat_exec_before (ai : AnnotInstr) {w} (os : SOpened w) :
      RefineCompat (RHeapSpec ROpened) (cexec_before ai) w (sexec_before ai os) _ :=
      MkRefineCompat (rexec_before ai os).

    #[export] Instance refine_compat_block_at (b : BlkAnnot) (fx : Valuation (blk_fixed b))
        (v : bv xlenbits) {w : World} (sevs : SHeapSpec.EvList w) (sfx : Sub (blk_fixed b) w)
        (ta : STerm ty_xlenbits w) :
      RefineCompat (RHeapSpec (RVal ty_xlenbits)) (cexec_block_at b fx v) w
        (sexec_block_at b sevs sfx ta) _ :=
      MkRefineCompat (rexec_block_at_sep b fx v sevs sfx ta).

    #[export] Instance refine_compat_auto_close {w} (os : SOpened w) :
      RefineCompat (RHeapSpec RUnit) cauto_ghosts w (auto_close os) _ :=
      MkRefineCompat (rauto_close os).

    (* What rsolve leaves in rexF0 / rexFS: the threaded hypotheses (pc, nextpc,
       instruction word, tables, trans) transported along the run's worlds. *)
    Ltac rexF_close :=
      rewrite ?forgetting_trans;
      first
        [ (rewrite ?forgetting_itable_relW; rewrite <- ?persist_itableW_trans; iExact "Hi")
        | (rewrite ?forgetting_etable_rel; rewrite <- ?persist_etable_trans; iExact "He")
        | (iApply (refine_inst_subst (T := Sub _)); iExact "Htr")
        | (repeat iModIntro;
           first [ iExact "Ha" | iExact "Hna" | iExact "Htr" | iExact "Hx"
                 | iApply (refine_inst_persist with "Ha")
                 | iApply (refine_inst_persist with "Hna")
                 | iApply (refine_inst_persist with "Hx")
                 | iApply (refine_inst_persist with "Htr") ]) ].

    Lemma rexF0 (instrs : gmap (bv xlenbits) AnnotInstr)
        (words : bv xlenbits -> bv word) (cexit : RelVal ty_xlenbits)
        {Σ0 : LCtx} :
      forall (self : option (SelfCall Σ0)) (ι0 : Valuation Σ0) (first : bool) (w : World) (trans : Sub Σ0 w)
        (tbl : SInstrTableW w) (exits : SExitTable w) (os : SOpened w),
      (itable_relW instrs words tbl ∗ etable_rel cexit exits ∗
        ℛ⟦RInst (Sub Σ0) (Valuation Σ0)⟧ ι0 trans ⊢
       ℛ⟦RVal ty_xlenbits -> RVal ty_xlenbits -> RHeapSpec (RVal ty_xlenbits)⟧
         (cexec_cfg_addr instrs words cexit 0 (cself_of self ι0) first)
         (sexec_cfg_addr 0 self first trans tbl exits os))%I.
    Proof.
    intros self ι0 first w trans tbl exits os.
    iIntros "_ %a %ta #Ha %na %tna #Hna". cbn. iApply HeapSpec.refine_error.
  Qed.

    Lemma rexFS (instrs : gmap (bv xlenbits) AnnotInstr)
        (words : bv xlenbits -> bv word) (cexit : RelVal ty_xlenbits)
        {Σ0 : LCtx} (n' : nat) (self : option (SelfCall Σ0)) (ι0 : Valuation Σ0)
        (* the IH at every `first`: both branches recurse at `false` *)
        (IH : forall (first : bool) (w : World) (trans : Sub Σ0 w)
                (tbl : SInstrTableW w) (exits : SExitTable w) (os : SOpened w),
      (itable_relW instrs words tbl ∗ etable_rel cexit exits ∗
        ℛ⟦RInst (Sub Σ0) (Valuation Σ0)⟧ ι0 trans ⊢
       ℛ⟦RVal ty_xlenbits -> RVal ty_xlenbits -> RHeapSpec (RVal ty_xlenbits)⟧
         (cexec_cfg_addr instrs words cexit n' (cself_of self ι0) first)
         (sexec_cfg_addr n' self first trans tbl exits os))%I) :
      forall (first : bool) (w : World) (trans : Sub Σ0 w)
        (tbl : SInstrTableW w) (exits : SExitTable w) (os : SOpened w),
      (itable_relW instrs words tbl ∗ etable_rel cexit exits ∗
        ℛ⟦RInst (Sub Σ0) (Valuation Σ0)⟧ ι0 trans ⊢
       ℛ⟦RVal ty_xlenbits -> RVal ty_xlenbits -> RHeapSpec (RVal ty_xlenbits)⟧
         (cexec_cfg_addr instrs words cexit (S n') (cself_of self ι0) first)
         (sexec_cfg_addr (S n') self first trans tbl exits os))%I.
    Proof.
    intros first w trans tbl exits os.
    iIntros "#(Hi & He & Htr)".
    iIntros (a ta) "#Ha". iIntros (na tna) "#Hna".
    cbn [sexec_cfg_addr cexec_cfg_addr].
    destruct (andb (negb first) (is_exit exits ta)) eqn:Hcol.
    2: destruct (if andb (negb first) (is_head tbl ta) then self else None)
         as [sc|] eqn:Hsc.
    3: destruct (lookup_instr tbl ta) as [[wd ai]|] eqn:Hlk.
    3: destruct (ai_block ai) as [blk|] eqn:Hblk.
    4: { iDestruct (lookup_instr_sound_repₚ instrs words _ _ a Hlk with "[$Hi $Ha]")
           as (v) "[%Hfact #Hx]".
         destruct Hfact as (-> & Hm).
         rewrite RVToOption_sync. rewrite Hm. rewrite Hblk.
         iApply refine_angelic_binary_right. iApply refine_angelic_binary_right.
         unfold step_after_drop.
         pose proof (fun first w trans tbl exits os =>
           @MkRefineCompat _ _ (RVal ty_xlenbits -> RVal ty_xlenbits -> RHeapSpec (RVal ty_xlenbits))
             (cexec_cfg_addr instrs words cexit n' (cself_of self ι0) first) w
             (sexec_cfg_addr n' self first trans tbl exits os) _
             (IH first w trans tbl exits os)) as IHc.
         rsolve.
         all: rexF_close. }
    (* 5: lookup miss *)
    4: { iApply HeapSpec.refine_error. }
    (* 3: block *)
    3: { iDestruct (lookup_instr_sound_repₚ instrs words _ _ a Hlk with "[$Hi $Ha]")
           as (v) "[%Hfact #Hx]".
         destruct Hfact as (-> & Hm).
         rewrite RVToOption_sync. rewrite Hm. rewrite Hblk.
         iApply refine_angelic_binary_right. iApply refine_angelic_binary_right.
         pose proof (fun first w trans tbl exits os =>
           @MkRefineCompat _ _ (RVal ty_xlenbits -> RVal ty_xlenbits -> RHeapSpec (RVal ty_xlenbits))
             (cexec_cfg_addr instrs words cexit n' (cself_of self ι0) first) w
             (sexec_cfg_addr n' self first trans tbl exits os) _
             (IH first w trans tbl exits os)) as IHc.
         pose proof (fun b v w tbl ta =>
           @MkRefineCompat _ _ (RHeapSpec (RVal ty_xlenbits))
             (cexec_block_chk instrs b v) w (sexec_block_chk tbl b ta) _
             (rexec_block_chk_sep instrs words b v tbl ta)) as BCc.
         rsolve.
         all: try iSplit.
         all: rexF_close. }
    (* 2: self-call *)
    2: { destruct (andb (negb first) (is_head tbl ta)) eqn:Hhd; [|discriminate].
         subst self.
         apply andb_prop in Hhd as [Hfirst Hhd].
         apply negb_true_iff in Hfirst; subst first.
         destruct (is_head_lookup tbl ta Hhd) as [[x i] Hlk'].
         iDestruct (lookup_instr_sound_repₚ instrs words _ _ a Hlk' with "[$Hi $Ha]")
           as (v) "[%Hfact _]".
         destruct Hfact as [-> _].
         rewrite RVToOption_sync. cbn [cself_of option_map].
         iApply refine_angelic_binary_right. iApply refine_angelic_binary_left.
         cbn beta iota.
         pose proof (fun first w trans tbl exits os =>
           @MkRefineCompat _ _ (RVal ty_xlenbits -> RVal ty_xlenbits -> RHeapSpec (RVal ty_xlenbits))
             (cexec_cfg_addr instrs words cexit n' (cself_of (Some sc) ι0) first) w
             (sexec_cfg_addr n' (Some sc) first trans tbl exits os) _
             (IH first w trans tbl exits os)) as IHc.
         rsolve.
         all: try iSplit.
         all: rexF_close. }
    (* 1: stop *)
    apply andb_prop in Hcol as [Hfirst Hex].
    apply negb_true_iff in Hfirst; subst first.
    iPoseProof (is_exit_sound_repₚ cexit _ _ _ Hex with "[$He $Ha]") as "%Hfact".
    destruct Hfact as (v & -> & Hcond).
    rewrite RVToOption_sync.
    rewrite (proj2 (exit_hit_spec cexit v) Hcond). cbn [negb andb].
    iApply refine_angelic_binary_left.
    destruct self as [sc|]; cbn [cself_of option_map cauto_close].
    - rsolve. all: rexF_close.
    - (* the concrete stop is `cauto_close None ;; pure` = `pure tt ;; pure` *)
      change (CHeapSpec.bind (CHeapSpec.pure tt) (fun _ => CHeapSpec.pure (ty.SyncVal v)))
        with (CHeapSpec.pure (A := RelVal ty_xlenbits) (ty.SyncVal v)).
      rsolve. all: rexF_close.
  Qed.

    (* rexec_cfg_addr: refinement of the gmap concrete executor by the  *)
    (* term-table symbolic executor, under table faithfulness.           *)
    (*                                                                    *)
    (* Proved by `induction fuel` with the flags, the world and the       *)
    (* threaded arguments GENERALISED first -- that is what gives a strong *)
    (* enough IH, so there is no boxed IH / iInduction anywhere here.      *)
    (* rexF0/rexFS carry the actual case analysis; this lemma is three     *)
    (* lines.                                                             *)
    (*                                                                    *)
    (* `trans` (the accumulated translation) is related to the run's own   *)
    (* valuation ι0, and that is what `cself_of self ι0` reads: the loop   *)
    (* self-call pins the block's fixed parameters through it on both      *)
    (* sides. *)
    Lemma rexec_cfg_addr (instrs : gmap (bv xlenbits) AnnotInstr)
        (words : bv xlenbits -> bv word) (cexit : RelVal ty_xlenbits)
        (* `{w : World}` must be ANNOTATED: `trans : Sub Σ0 w` precedes the
           table arguments, and `Sub` takes an LCtx, so leaving `w` to be
           inferred elaborates it as an LCtx and `SInstrTableW w` then fails. *)
        (fuel : nat) {Σ0 : LCtx} (self : option (SelfCall Σ0)) (ι0 : Valuation Σ0)
        (first : bool) {w : World} (trans : Sub Σ0 w)
        (tbl : SInstrTableW w) (exits : SExitTable w) (os : SOpened w) :
      (itable_relW instrs words tbl ∗ etable_rel cexit exits ∗
        ℛ⟦RInst (Sub Σ0) (Valuation Σ0)⟧ ι0 trans ⊢
       ℛ⟦RVal ty_xlenbits -> RVal ty_xlenbits -> RHeapSpec (RVal ty_xlenbits)⟧
         (cexec_cfg_addr instrs words cexit fuel (cself_of self ι0) first)
         (sexec_cfg_addr fuel self first trans tbl exits os))%I.
    Proof.
      (* The flags are REVERTED along with the rest: the goal fixes them, but
         the recursive calls inside sexec_cfg_addr pass other values, so the
         induction hypothesis is needed at every flag pair. *)
      revert first w trans tbl exits os.
      induction fuel as [|n' IH]; intros first w trans tbl exits os.
      - apply rexF0.
      - (* `Set Implicit Arguments` (file top) makes every rexFS argument
           that IH determines IMPLICIT (instrs, words, cexit, self, ι0), so
           positional arguments mis-slot; hence the fully explicit `@`. *)
        apply (@rexFS instrs words cexit Σ0 n' self ι0 IH).
    Qed.

    (* ------------------------------------------------------------------ *)
    (* VC-level refinement for the term-table verifier (guarded form).     *)
    (* The concrete side cexec_triple_addr is the gmap triple with an   *)
    (* extra assumed faithfulness guard tying the Σ-level key terms to the  *)
    (* concrete gmap at the demonically chosen valuation.  At valuations    *)
    (* where the table does not match the gmap (e.g. a placement variable   *)
    (* instantiated to a different base) the triple holds vacuously; the    *)
    (* end-to-end user discharges the guard at the one valuation where the  *)
    (* program actually resides.  Scaffolding for refinement only — the     *)
    (* concrete executor and soundness chain are untouched.                 *)
    (* ------------------------------------------------------------------ *)

    (* cexec_triple_addr: the concrete triple — right after picking the *)
    (* demonic valuation lenv, ASSUME itable_rel/etable_rel at lenv (i.e.,  *)
    (* table faithfulness w.r.t. the gmap, at w := wlctx Σ) before producing *)
    (* req and running the (still gmap-based) cexec_cfg_addr.  This is the  *)
    (* concrete side of the guarded VC refinement from the reading guide    *)
    (* above (step 5): the guard makes the triple hold vacuously at         *)
    (* valuations where the table doesn't match the gmap, and meaningfully  *)
    (* only at the one valuation the end-to-end proof discharges it at. *)
    (* The concrete-side slicing ops for the word variable.  Defined AS
       uop.evalRel of the very same UnOp the symbolic side applies
       (Verifier.v's wterm_take/wterm_drop), so `inst` of a symbolic slice and
       the concrete slice are the same function up to the standard
       inst-of-term_unop clause — which is why words_of_slice_inst below closes
       on `reflexivity` rather than needing a bridging lemma. *)
    Definition rvtake (m k : nat) : RelVal (ty.bvec (m + k)) -> RelVal (ty.bvec m) :=
      uop.evalRel (uop.bvtake m).
    Definition rvdrop (m k : nat) : RelVal (ty.bvec (m + k)) -> RelVal (ty.bvec k) :=
      uop.evalRel (uop.bvdrop m).

    (* The monad notation is imported in this small section only, so it does
       not reach the refinement lemmas below.  It expands to exactly the
       CHeapSpec.bind chain those lemmas unfold. *)
    Section ConcreteTriple.
      Import CHeapSpec.notations.

      Definition cexec_triple_addr {Σ : LCtx} (self : option (SelfCall (Σ ▻ "a"∷ty_xlenbits)))
        (req : Assertion (Σ ▻ "a"∷ty_xlenbits)) (instrs : gmap (bv xlenbits) AnnotInstr)
        (words : bv xlenbits -> bv word)
        (cexit : RelVal ty_xlenbits) (fuel : nat)
        (ens : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits))
        (tbl : SInstrTable (wlctx Σ)) (exits : SExitTable (wlctx Σ)) : CHeapSpec unit :=
        (* Mirrors sexec_triple_addr's demonic_ctx over Σ ▻▻ words_ctx (length tbl):
           the per-address instruction words are demonically chosen here, ONCE,
           and split back out with env.drop / env.take. *)
        lenvw <- CHeapSpec.demonic_ctx (Σ ▻▻ words_ctx (length tbl)) ;;
        let lenv := env.drop (words_ctx (length tbl)) lenvw in
        let cws  := words_of_env rvtake rvdrop (env.take (words_ctx (length tbl)) lenvw) in
        _  <- CHeapSpec.lift_purespec (CPureSpec.assume_formula
                (itable_rel instrs tbl lenv /\ etable_rel cexit exits lenv
                 /\ wtable_rel words tbl cws lenv)) ;;
        a  <- CHeapSpec.demonic _ ;;
        (* Mirrors sexec_triple_addr's single `demonic (Some "np")`: the initial
           nextpc value, quantified ONCE for the whole run rather than once per
           step.  See exec_instruction_prologue (Verifier.v). *)
        np <- CHeapSpec.demonic _ ;;
        _  <- CHeapSpec.produce req lenv.["a"∷ty_xlenbits ↦ a] ;;
        (* The self-call's fixed parameters are pinned through THIS run's
           valuation, as sexec_triple_addr pins them through δ1. *)
        na <- cexec_cfg_addr instrs words cexit fuel
                (cself_of self lenv.["a"∷ty_xlenbits ↦ a]) true a np ;;
        CHeapSpec.consume ens lenv.["a"∷ty_xlenbits ↦ a].["an"∷ty_xlenbits ↦ na].

    End ConcreteTriple.

    (* refine_guard: a concrete-side-only assume step.  Assuming more on   *)
    (* the concrete side weakens the concrete claim, which is the sound    *)
    (* direction for RHeapSpec refinement; the symbolic side is unchanged. *)
    (* Checked Solver.v and Refinement/Monads.v: no existing lemma covers  *)
    (* this one-sided (concrete-only) assume; `refine_assume_formula`      *)
    (* there assumes on BOTH sides.  Generic over RA/SA/CA — a candidate   *)
    (* to promote to Refinement/Monads.v if a second use site appears. *)
    Lemma refine_guard {SA CA} (RA : Rel SA CA) (P : Prop)
        (c : CHeapSpec CA) {w} (s : SHeapSpec SA w) :
      ((⌜P⌝ -∗ ℛ⟦RHeapSpec RA⟧ c s) ⊢
       ℛ⟦RHeapSpec RA⟧
         (CHeapSpec.bind (CHeapSpec.lift_purespec (CPureSpec.assume_formula P)) (fun _ => c))
         s)%I.
    Proof.
      constructor.
      intros ι Hpc H.
      cbn in H |- *.
      cbv [RSat RImpl RHeapSpec LogicalSoundness.RProp CHeapSpec.bind CHeapSpec.lift_purespec CPureSpec.assume_formula CPureSpec.assume_pathcondition] in H |- *.
      cbn in H |- *.
      intros cΦ sΦ HΦ ch sh Hh Hs HP.
      exact (H HP cΦ sΦ HΦ ch sh Hh Hs).
    Qed.

    (* Not a duplicate of forgetting_itable_rel above, despite the similar *)
    (* proof shape: that lemma commutes forgetting with persist_itable     *)
    (* given an EXISTING itable_rel hypothesis at the SAME world (SInstrTable  *)
    (* on both sides); this one instead DERIVES itable_rel at world wb     *)
    (* from an itable_rel fact given at the contract context Σ' (i.e., at  *)
    (* w := wlctx Σ') via a substitution ζ.  Both are needed (used         *)
    (* together at the rexec_triple_addr call site below). *)
    Lemma itable_rel_of_faith_forget {Σ' : LCtx} {wa wb : World} (θ : Acc wa wb) (ζ : Sub Σ' wa)
        (instrs' : gmap (bv xlenbits) AnnotInstr) (tbl' : SInstrTable (wlctx Σ'))
        (ιΣ : NamedEnv RelVal Σ') :
      itable_rel instrs' tbl' ιΣ ->
      (forgetting θ (ℛ⟦RNEnv LVar Σ'⟧ ιΣ ζ) ⊢ itable_rel instrs' (subst_itable (persist ζ θ) tbl'))%I.
    Proof.
      intros Hfaith.
      constructor.
      intros ι Hpc Hrel.
      unfold forgetting, RNEnv, RInst in Hrel.
      cbn in Hrel.
      unfold itable_rel, subst_itable.
      rewrite List.Forall_map.
      eapply List.Forall_impl; [|exact Hfaith].
      intros [t i] (v & Hv & Hm).
      exists v.
      split; [|exact Hm].
      cbn.
      rewrite inst_subst inst_persist Hrel.
      exact Hv.
    Qed.

    Lemma etable_rel_of_faith_forget {Σ' : LCtx} {wa wb : World} (θ : Acc wa wb) (ζ : Sub Σ' wa)
        (cexit' : RelVal ty_xlenbits) (exits' : SExitTable (wlctx Σ'))
        (ιΣ : NamedEnv RelVal Σ') :
      etable_rel cexit' exits' ιΣ ->
      (forgetting θ (ℛ⟦RNEnv LVar Σ'⟧ ιΣ ζ) ⊢ etable_rel cexit' (subst_etable (persist ζ θ) exits'))%I.
    Proof.
      intros Hfaith.
      constructor.
      intros ι Hpc Hrel.
      unfold forgetting, RNEnv, RInst in Hrel.
      cbn in Hrel.
      unfold etable_rel, subst_etable.
      destruct Hfaith as (v & Hv & Hc).
      exists v.
      split; [|exact Hc].
      rewrite inst_subst inst_persist Hrel.
      exact Hv.
    Qed.

    (* ------------------------------------------------------------------ *)
    (* Word-column boundary lemmas.  These are what replace a full parallel *)
    (* wtable_rel family: three lemmas used ONCE each, at the entry point,  *)
    (* rather than a relation threaded through the fuel induction.          *)
    (* ------------------------------------------------------------------ *)

    (* Forall2 transported along a map on the left, weakening the predicate at
       the same time — the shape both _of_faith_forget lemmas below need
       (their tables are literally `List.map … tbl'`). *)
    Lemma forall2_map_impl {A B C : Type} (f : A -> C) (P : A -> B -> Prop)
        (Q : C -> B -> Prop) (l1 : list A) (l2 : list B) :
      (forall a b, P a b -> Q (f a) b) ->
      List.Forall2 P l1 l2 -> List.Forall2 Q (List.map f l1) l2.
    Proof.
      intros Himp H.
      induction H; cbn; constructor; auto.
    Qed.

    (* env.take's counterpart to the existing env.map_drop.  Not in
       theories/Environment.v (which has map_drop but no map_take); kept local
       rather than adding core churn for two uses. *)
    Lemma env_map_take {B : Set} {D1 D2 : B -> Set} (f : forall b, D1 b -> D2 b)
        {Γ Δ : Ctx B} (E : env.Env D1 (Γ ▻▻ Δ)) :
      env.map f (env.take Δ E) = env.take Δ (env.map f E).
    Proof.
      induction Δ; cbn; [reflexivity|].
      destruct (env.view E) as [E' v].
      cbn.
      f_equal.
      apply IHΔ.
    Qed.

    (* inst commutes with both halves of the split.  Needed because the
       demonic_ctx now covers Σ ▻▻ words_ctx n and the two halves are consumed
       by different lemmas. *)
    Lemma inst_env_take {Σ' Δ : LCtx} {w : World} (E : Sub (Σ' ▻▻ Δ) w) (ι : Valuation w) :
      inst (env.take Δ E) ι = env.take Δ (inst E ι).
    Proof. unfold inst, inst_env. apply env_map_take. Qed.

    Lemma inst_env_drop {Σ' Δ : LCtx} {w : World} (E : Sub (Σ' ▻▻ Δ) w) (ι : Valuation w) :
      inst (env.drop Δ E) ι = env.drop Δ (inst E ι).
    Proof. unfold inst, inst_env. apply env.map_drop. Qed.

    (* The Σ half of the extended demonic env, as an ℛ⟦RNEnv⟧ fact, so the
       existing itable_rel_of_faith_forget / etable_rel_of_faith_forget apply
       unchanged. *)
    Lemma refine_env_drop {Σ' Δ : LCtx} {w : World}
        (lenv : NamedEnv RelVal (Σ' ▻▻ Δ)) (δ : Sub (Σ' ▻▻ Δ) w) :
      (ℛ⟦RNEnv LVar (Σ' ▻▻ Δ)⟧ lenv δ ⊢ ℛ⟦RNEnv LVar Σ'⟧ (env.drop Δ lenv) (env.drop Δ δ))%I.
    Proof.
      constructor.
      intros ι Hpc Hrel.
      unfold RNEnv, RInst in Hrel |- *.
      cbn in Hrel |- *.
      rewrite inst_env_drop Hrel.
      reflexivity.
    Qed.

    (* Reading the word column off a symbolic env and off its instantiation
       gives pointwise-related lists.  This is the ONLY place the positional
       (rather than by-name) reading of the word variables has to be justified,
       and it is justified by using the very same words_of_env on both sides. *)
    (* Stated about words_of_slice, not words_of_env: the recursive call is on
       `drop`-of-the-wide-term, so the induction must generalise over the WIDE
       TERM and not merely over n. *)
    Lemma words_of_slice_inst (n : nat) {w : World}
        (W : Term (wctx w) (ty.bvec (words_width n))) (ι : Valuation w) :
      List.Forall2 (fun (x : Term (wctx w) ty_word) (cx : RelVal ty_word) =>
                      inst (T := fun Σ => Term Σ ty_word) x ι = cx)
        (words_of_slice (@wterm_take (wctx w)) (@wterm_drop (wctx w)) n W)
        (words_of_slice rvtake rvdrop n
           (inst (T := fun Σ => Term Σ (ty.bvec (words_width n))) W ι)).
    Proof.
      revert w W ι. induction n; intros w W ι; cbn; [constructor|].
      constructor.
      - reflexivity.
      - apply IHn.
    Qed.

    Lemma words_of_env_inst {n : nat} {w : World}
        (E : Sub (words_ctx n) w) (ι : Valuation w) :
      List.Forall2 (fun (x : Term (wctx w) ty_word) (cx : RelVal ty_word) =>
                      inst (T := fun Σ => Term Σ ty_word) x ι = cx)
        (words_of_env (@wterm_take (wctx w)) (@wterm_drop (wctx w)) E)
        (words_of_env rvtake rvdrop (inst E ι)).
    Proof.
      unfold words_of_env.
      destruct (env.view E) as [E' t].
      cbn.
      apply words_of_slice_inst.
    Qed.

    (* The word half of the extended demonic env: the symbolic word terms and
       the demonically chosen concrete word values are pointwise related. *)
    Lemma words_of_env_take_inst {Σ' : LCtx} {n : nat} {w : World}
        (lenv : NamedEnv RelVal (Σ' ▻▻ words_ctx n)) (δ : Sub (Σ' ▻▻ words_ctx n) w)
        (ι : Valuation w) :
      inst δ ι = lenv ->
      List.Forall2 (fun (x : Term (wctx w) ty_word) (cx : RelVal ty_word) =>
                      inst (T := fun Σ => Term Σ ty_word) x ι = cx)
        (words_of_env (@wterm_take (wctx w)) (@wterm_drop (wctx w))
           (env.take (words_ctx n) δ))
        (words_of_env rvtake rvdrop (env.take (words_ctx n) lenv)).
    Proof.
      intros <-.
      (* `rewrite <- inst_env_take` does NOT fire here even fully instantiated —
         the goal contains `env.take (words_ctx n) (inst δ ι)` textually, but
         inst's resolved instance arguments differ from the lemma's.  `replace`
         matches the terms as written, which sidesteps it. *)
      (* An explicit assert, not `replace ... by ...`: with SSReflect loaded the
         `by` clause does not run `symmetry` before `apply`. *)
      assert (Hcomm : env.take (words_ctx n) (inst δ ι)
                      = inst (env.take (words_ctx n) δ) ι).
      { symmetry. apply inst_env_take. }
      rewrite Hcomm.
      apply words_of_env_inst.
    Qed.

    (* itable_relW_zip: build the loop-carried fused relation out of the two
       assumed guards.  The address column comes from itable_rel, the word
       column from wtable_rel, and they agree because both are indexed by the
       same table entry — the SyncVal address is shared, so the two gmap
       lookups are at the same key by construction. *)
    Lemma itable_relW_zip {w} (instrs : gmap (bv xlenbits) AnnotInstr)
        (words : bv xlenbits -> bv word) (T : SInstrTable w)
        (ws : list (Term (wctx w) ty_word)) (cws : list (RelVal ty_word))
        (ι : Valuation w) :
      itable_rel instrs T ι ->
      List.Forall2 (fun x cx => inst (T := fun Σ => Term Σ ty_word) x ι = cx) ws cws ->
      wtable_rel words T cws ι ->
      itable_relW instrs words (zip_words T ws) ι.
    Proof.
      unfold itable_rel, itable_relW, wtable_rel.
      intros Hi Hw Hg.
      revert ws Hw Hi.
      induction Hg as [|[t i] cx T' cws' Hhd Htl IH]; intros ws Hw Hi.
      - destruct ws; cbn; constructor.
      - destruct ws as [|x ws']; [inversion Hw|].
        inversion Hw as [|x' cx' ws'' cws'' Hx Hws]; subst.
        inversion Hi as [|p T'' Hihd Hitl]; subst.
        cbn.
        constructor.
        + (* NB no `->` intro pattern for the word component: the `subst` above
             already eliminated cx via Hx, so Hhd's third conjunct arrives as
             `inst x ι = SyncVal (words v)` — exactly the goal — and a rewrite
             would find nothing left to act on. *)
          destruct Hhd as (v & Hv & Hcx).
          destruct Hihd as (v' & Hv' & Him).
          cbn in Hv, Hv', Him, Hcx.
          assert (v' = v) as -> by (rewrite Hv in Hv'; now injection Hv').
          exists v.
          split; [exact Hv|split; [exact Him|exact Hcx]].
        + apply IH; assumption.
    Qed.

    (* ---- Supplying the word half of the demonic valuation (used by the
       soundness chain in Adequacy.v, which has to INSTANTIATE the demonic
       choice with the real words rather than merely relate to it). ---- *)

    (* env.take's counterpart to env.drop_cat.  Also absent from
       theories/Environment.v. *)
    Lemma env_take_cat {B : Set} {D : B -> Set} {Γ Δ : Ctx B}
        (EΓ : env.Env D Γ) (EΔ : env.Env D Δ) :
      env.take Δ (env.cat EΓ EΔ) = EΔ.
    Proof.
      induction EΔ; cbn; [reflexivity|].
      f_equal.
      apply IHEΔ.
    Qed.

    (* The inverse of words_of_env.  It used to snoc n bindings; now it has to
       CONCATENATE the n words into the single wide value, so bv.app replaces
       env.snoc and the recursion is right-nested to match words_width's
       `word + rest`.

       Built over PLAIN bv and wrapped in SyncVal exactly once.  That is not a
       restriction: wtable_rel already requires every concrete word to be
       `ty.SyncVal (words v)`, so the per-word RelVal generality was never
       used — instruction words are memory contents at public addresses and are
       always sync.  It also avoids a real trap: a general RelVal concatenation
       (liftBinOp bv.app) does NOT round-trip on a MIXED list, because
       liftBinOp app (SyncVal a) (NonSyncVal b1 b2) sliced back gives
       NonSyncVal a a rather than SyncVal a. *)
    Fixpoint bv_of_words (n : nat) (d : bv word) (l : list (bv word))
      : bv (words_width n) :=
      match n return bv (words_width n) with
      | O    => bv.zero
      | S n' => bv.app (List.hd d l) (bv_of_words n' d (List.tl l))
      end.

    Definition env_of_words (n : nat) (d : bv word) (l : list (bv word))
      : NamedEnv RelVal (words_ctx n) :=
      env.snoc env.nil _ (ty.SyncVal (bv_of_words n d l)).

    Lemma words_of_env_of_words (n : nat) (d : bv word) (l : list (bv word)) :
      length l = n ->
      words_of_env rvtake rvdrop (env_of_words n d l) = List.map ty.SyncVal l.
    Proof.
      unfold env_of_words, words_of_env. cbn.
      revert l. induction n; intros l Hl; cbn.
      - destruct l; [reflexivity|discriminate].
      - destruct l as [|x l']; [discriminate|]. cbn.
        unfold rvtake, rvdrop. cbn.
        (* SSReflect's rewrite is in scope here and takes SPACE-separated
           rules, not comma-separated ones — hence two calls. *)
        rewrite bv.take_app.
        rewrite bv.drop_app.
        f_equal. apply IHn. cbn in Hl. now injection Hl.
    Qed.

    (* The concrete word values at the table's addresses.  Total because `words`
       is a function, so no address needs a fallback justification. *)
    Definition cws_of (words : bv xlenbits -> bv word) {w} (tbl : SInstrTable w)
        (ι : Valuation w) : list (RelVal ty_word) :=
      List.map (fun p =>
         match ty.RVToOption (inst (T := fun Σ => Term Σ ty_xlenbits) (fst p) ι) with
         | Some v => ty.SyncVal (words v)
         | None   => ty.SyncVal bv.zero
         end) tbl.

    (* The same list at the PLAIN bv level.  env_of_words now needs raw words to
       concatenate, while wtable_rel and itable_relW_zip still speak RelVal, so
       both forms exist and cws_of_bv_spec is the one-line bridge.  Keeping
       cws_of's own definition and proofs untouched is deliberate: it is what
       stops this change reaching wtable_rel_cws_of and itable_relW_zip. *)
    Definition cws_of_bv (words : bv xlenbits -> bv word) {w} (tbl : SInstrTable w)
        (ι : Valuation w) : list (bv word) :=
      List.map (fun p =>
         match ty.RVToOption (inst (T := fun Σ => Term Σ ty_xlenbits) (fst p) ι) with
         | Some v => words v
         | None   => bv.zero
         end) tbl.

    Lemma cws_of_bv_length (words : bv xlenbits -> bv word) {w} (tbl : SInstrTable w)
        (ι : Valuation w) :
      length (cws_of_bv words tbl ι) = length tbl.
    Proof. apply List.map_length. Qed.

    Lemma cws_of_bv_spec (words : bv xlenbits -> bv word) {w} (tbl : SInstrTable w)
        (ι : Valuation w) :
      List.map ty.SyncVal (cws_of_bv words tbl ι) = cws_of words tbl ι.
    Proof.
      unfold cws_of, cws_of_bv.
      rewrite List.map_map.
      apply List.map_ext.
      intros [t i].
      now destruct (ty.RVToOption _).
    Qed.

    (* wtable_rel holds for cws_of BY CONSTRUCTION, given only that the table's
       keys instantiate to SyncVal addresses — which itable_rel already says.
       This is what lets Adequacy.v discharge the word guard without any extra
       hypothesis travelling down from the end theorems. *)
    Lemma wtable_rel_cws_of (instrs : gmap (bv xlenbits) AnnotInstr)
        (words : bv xlenbits -> bv word) {w} (tbl : SInstrTable w) (ι : Valuation w) :
      itable_rel instrs tbl ι -> wtable_rel words tbl (cws_of words tbl ι) ι.
    Proof.
      unfold itable_rel, wtable_rel, cws_of.
      intros H.
      induction H as [|p tbl' Hp Htl IH]; cbn; [constructor|].
      destruct Hp as (v & Hv & Hm).
      constructor; [|exact IH].
      exists v.
      rewrite Hv RVToOption_sync.
      split; reflexivity.
    Qed.

    (* Iris-level form of itable_relW_zip, so the call site can `iApply` it with
       a framing pattern naming exactly the three hypotheses it needs.  Going
       through iStopProof instead is fragile: it folds the WHOLE persistent
       context into one conjunction, so the intro pattern has to be adjusted
       every time an unrelated hypothesis appears earlier in the proof. *)
    Lemma itable_relW_zip_pred {w} (instrs : gmap (bv xlenbits) AnnotInstr)
        (words : bv xlenbits -> bv word) (T : SInstrTable w)
        (ws : list (Term (wctx w) ty_word)) (cws : list (RelVal ty_word)) :
      (itable_rel instrs T ∗
       ((fun ι => List.Forall2
           (fun (x : Term (wctx w) ty_word) (cx : RelVal ty_word) =>
              inst (T := fun Σ => Term Σ ty_word) x ι = cx) ws cws) : Pred w) ∗
       wtable_rel words T cws
       ⊢ itable_relW instrs words (zip_words T ws))%I.
    Proof.
      constructor.
      intros ι Hpc (Hi & Hw & Hg).
      (* eapply, not apply: cws does not occur in the conclusion, so it stays an
         evar until the Forall2 premise pins it from Hw. *)
      eapply itable_relW_zip; eassumption.
    Qed.

    (* Transport of wtable_rel from the contract context Σ' to the executor's
       world, exactly mirroring itable_rel_of_faith_forget above. *)
    Lemma wtable_rel_of_faith_forget {Σ' : LCtx} {wa wb : World} (θ : Acc wa wb) (ζ : Sub Σ' wa)
        (words' : bv xlenbits -> bv word) (tbl' : SInstrTable (wlctx Σ'))
        (ιΣ : NamedEnv RelVal Σ') (cws : list (RelVal ty_word)) :
      wtable_rel words' tbl' cws ιΣ ->
      (forgetting θ (ℛ⟦RNEnv LVar Σ'⟧ ιΣ ζ) ⊢
       wtable_rel words' (subst_itable (persist ζ θ) tbl') cws)%I.
    Proof.
      intros Hfaith.
      constructor.
      intros ι Hpc Hrel.
      unfold forgetting, RNEnv, RInst in Hrel.
      cbn in Hrel.
      unfold wtable_rel, subst_itable.
      eapply forall2_map_impl; [|exact Hfaith].
      intros [t i] cx (v & Hv & Hy).
      exists v.
      cbn.
      rewrite inst_subst inst_persist Hrel.
      split; [exact Hv|exact Hy].
    Qed.

    (* The word half at the executor's world: the persisted symbolic word terms
       are pointwise related to the demonically chosen concrete words. *)
    Lemma words_rel_of_faith_forget {Σ' : LCtx} {n : nat} {wa wb : World} (θ : Acc wa wb)
        (δw : Sub (Σ' ▻▻ words_ctx n) wa) (lenvw : NamedEnv RelVal (Σ' ▻▻ words_ctx n)) :
      (forgetting θ (ℛ⟦RNEnv LVar (Σ' ▻▻ words_ctx n)⟧ lenvw δw) ⊢
       (fun ι => List.Forall2
          (fun (x : Term (wctx wb) ty_word) (cx : RelVal ty_word) =>
             inst (T := fun Σ => Term Σ ty_word) x ι = cx)
          (List.map (fun x => persist__term x θ)
             (words_of_env (@wterm_take (wctx wa)) (@wterm_drop (wctx wa))
                (env.take (words_ctx n) δw)))
          (words_of_env rvtake rvdrop (env.take (words_ctx n) lenvw))) : Pred wb)%I.
    Proof.
      constructor.
      intros ι Hpc Hrel.
      unfold forgetting, RNEnv, RInst in Hrel.
      cbn in Hrel.
      eapply forall2_map_impl; [|exact (words_of_env_take_inst _ _ Hrel)].
      intros x cx Hx.
      rewrite inst_persist.
      exact Hx.
    Qed.

    (* rexec_triple_addr: unconditional refinement of the guarded          *)
    (* concrete triple by the table-based symbolic triple.  The guard is   *)
    (* introduced via refine_guard; the executor bind is dispatched by     *)
    (* rexec_cfg_addr with faithfulness transported through the world      *)
    (* morphisms by the _forget lemmas. *)
    Lemma rexec_triple_addr {Σ : LCtx} (self : option (SelfCall (Σ ▻ "a"∷ty_xlenbits)))
      (req : Assertion (Σ ▻ "a"∷ty_xlenbits)) (instrs : gmap (bv xlenbits) AnnotInstr)
      (words : bv xlenbits -> bv word)
      (cexit : RelVal ty_xlenbits) (fuel : nat)
      (ens : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits))
      (tbl : SInstrTable (wlctx Σ)) (exits : SExitTable (wlctx Σ)) {w : World} :
      ⊢ ℛ⟦RHeapSpec RUnit⟧
          (cexec_triple_addr self req instrs words cexit fuel ens tbl exits)
          (sexec_triple_addr self req tbl exits fuel ens (w := w)).
    Proof.
      unfold cexec_triple_addr, sexec_triple_addr.
      iApply (HeapSpec.refine_bind (RA := RNEnv LVar (Σ ▻▻ words_ctx (length tbl)))
                (RB := RUnit)).
      { rsolve. }
      iIntros (w1 θ0). iModIntro. iIntros (lenvw δw) "#Hδw".
      iApply refine_guard. iIntros "%Hfaith".
      destruct Hfaith as [Hif [Hef Hwg]].
      iPoseProof (refine_env_drop with "Hδw") as "#Hδ".
      iApply (HeapSpec.refine_bind (RA := RVal ty_xlenbits) (RB := RUnit)).
      { rsolve. }
      iIntros (w2 θ1). iModIntro. iIntros (a ta) "#Ha".
      iApply (HeapSpec.refine_bind (RA := RVal ty_xlenbits) (RB := RUnit)).
      { rsolve. }
      iIntros (w3 θ1'). iModIntro. iIntros (np tnp) "#Hnp".
      (* Established HERE, where the forgetting nesting is still shallow:
         rexec_cfg_addr's ι0/trans premise is this, carried across θ2. *)
      iAssert (ℛ⟦RInst (fun Sig : LCtx => NamedEnv (Term Sig) (Σ ▻ "a"∷ty_xlenbits))
                   (Valuation (Σ ▻ "a"∷ty_xlenbits))⟧
                 (env.drop (words_ctx (length tbl)) lenvw).["a"∷ty_xlenbits ↦ a]
                 (persist (env.drop (words_ctx (length tbl)) δw)
                    (acc_trans θ1 θ1')).["a"∷ty_xlenbits ↦ persist__term ta θ1'])
        as "#Hd1".
      { rsolve. }
      iApply (HeapSpec.refine_bind (RA := RUnit) (RB := RUnit)).
      { rsolve. }
      iIntros (w4 θ2). iModIntro. iIntros (u tu) "#Hu".
      (* The executor's table premises, transported to the run's world by the
         _forget lemmas; itable_relW is zipped from the address column (Hi0),
         the word guard (Hw0) and the words' refinement (Hws). *)
      iPoseProof (itable_rel_of_faith_forget (acc_trans (acc_trans θ1 θ1') θ2)
                    (env.drop (words_ctx (length tbl)) δw) Hif with "Hδ") as "#Hi0".
      iPoseProof (etable_rel_of_faith_forget (acc_trans (acc_trans θ1 θ1') θ2)
                    (env.drop (words_ctx (length tbl)) δw) Hef with "Hδ") as "#He".
      iPoseProof (wtable_rel_of_faith_forget (acc_trans (acc_trans θ1 θ1') θ2)
                    (env.drop (words_ctx (length tbl)) δw) Hwg with "Hδ") as "#Hw0".
      iPoseProof (words_rel_of_faith_forget (acc_trans (acc_trans θ1 θ1') θ2)
                    δw lenvw with "Hδw") as "#Hws".
      iAssert (itable_relW instrs words
                 (zip_words
                    (subst_itable (persist (env.drop (words_ctx (length tbl)) δw)
                                     (acc_trans (acc_trans θ1 θ1') θ2)) tbl)
                    (List.map (fun x => persist__term x (acc_trans (acc_trans θ1 θ1') θ2))
                       (words_of_env (@wterm_take _) (@wterm_drop _)
                          (env.take (words_ctx (length tbl)) δw))))) as "#Hi".
      { iApply (itable_relW_zip_pred with "[$Hi0 $Hws $Hw0]"). }
      iPoseProof (refine_inst_persist with "Hd1") as "#Htr".
      iApply (HeapSpec.refine_bind (RA := RVal ty_xlenbits) (RB := RUnit)).
      { iApply (rexec_cfg_addr instrs words cexit fuel self _ true _ _ _ _
                  with "[$Hi $He $Htr]").
        - iApply (refine_inst_persist with "Ha").
        - iApply (refine_inst_persist with "Hnp"). }
      iIntros (w5 θ3). iModIntro. iIntros (na tna) "#Hna".
      rsolve.
    Qed.

    #[export] Instance refine_compat_exec_triple_addr {Σ : LCtx}
      (self : option (SelfCall (Σ ▻ "a"∷ty_xlenbits)))
      (req : Assertion (Σ ▻ "a"∷ty_xlenbits)) (instrs : gmap (bv xlenbits) AnnotInstr)
      (words : bv xlenbits -> bv word)
      (cexit : RelVal ty_xlenbits) (fuel : nat)
      (ens : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits))
      (tbl : SInstrTable (wlctx Σ)) (exits : SExitTable (wlctx Σ)) {w} :
      RefineCompat (RHeapSpec RUnit)
        (cexec_triple_addr self req instrs words cexit fuel ens tbl exits) w
        (sexec_triple_addr self req tbl exits fuel ens (w := w)) _ :=
      MkRefineCompat (rexec_triple_addr self req instrs words cexit fuel ens tbl exits).

    Definition ccfg_verification_condition {Σ : LCtx}
      (self : option (SelfCall (Σ ▻ "a"∷ty_xlenbits)))
      (req : Assertion (Σ ▻ "a"∷ty_xlenbits)) (instrs : gmap (bv xlenbits) AnnotInstr)
      (words : bv xlenbits -> bv word)
      (cexit : RelVal ty_xlenbits) (fuel : nat)
      (ens : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits))
      (tbl : SInstrTable (wlctx Σ)) (exits : SExitTable (wlctx Σ)) : Prop :=
      CHeapSpec.run (cexec_triple_addr self req instrs words cexit fuel ens tbl exits).

    Lemma rcfg_verification_condition {Σ : LCtx}
      (req : Assertion (Σ ▻ "a"∷ty_xlenbits)) (instrs : gmap (bv xlenbits) AnnotInstr)
      (words : bv xlenbits -> bv word)
      (cexit : RelVal ty_xlenbits) (fuel : nat)
      (ens : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits))
      (tbl : SInstrTable (wlctx Σ)) (exits : SExitTable (wlctx Σ)) {w} :
      ⊢ RSat LogicalSoundness.RProp (w := w)
          (ccfg_verification_condition None req instrs words cexit fuel ens tbl exits)
          (scfg_verification_condition req tbl exits fuel ens w).
    Proof.
      unfold ccfg_verification_condition, scfg_verification_condition.
      rsolve.
    Qed.

    (* The same for a LOOP VC (PLAN-arrv-auto D5): only `self` differs, the
       loop's own block called back at its head. *)
    Lemma rcfg_loop_verification_condition (b : BlkAnnot)
      (req : Assertion (blk_ctx b ▻ "a"∷ty_xlenbits)) (instrs : gmap (bv xlenbits) AnnotInstr)
      (words : bv xlenbits -> bv word)
      (cexit : RelVal ty_xlenbits) (fuel : nat)
      (ens : Assertion (blk_ctx b ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits))
      (tbl : SInstrTable (wlctx (blk_ctx b))) (exits : SExitTable (wlctx (blk_ctx b))) {w} :
      ⊢ RSat LogicalSoundness.RProp (w := w)
          (ccfg_verification_condition (Some (self_of_blk b)) req instrs words cexit fuel
             ens tbl exits)
          (scfg_loop_verification_condition b req tbl exits fuel ens w).
    Proof.
      unfold ccfg_verification_condition, scfg_loop_verification_condition.
      rsolve.
    Qed.

    #[export] Instance refine_compat_cfg_verification_condition {Σ : LCtx}
      (req : Assertion (Σ ▻ "a"∷ty_xlenbits)) (instrs : gmap (bv xlenbits) AnnotInstr)
      (words : bv xlenbits -> bv word)
      (cexit : RelVal ty_xlenbits) (fuel : nat)
      (ens : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits))
      (tbl : SInstrTable (wlctx Σ)) (exits : SExitTable (wlctx Σ)) {w} :
      RefineCompat (LogicalSoundness.RProp)
        (ccfg_verification_condition None req instrs words cexit fuel ens tbl exits) w
        (scfg_verification_condition req tbl exits fuel ens w) _ :=
      MkRefineCompat (rcfg_verification_condition req instrs words cexit fuel ens tbl exits).

  End Relational.

  (* ====================================================================== *)
  (* Soundness scaffolding shared with the myWP2_loop chain in Adequacy.v.  *)
  (*                                                                         *)
  (* ptsto_instrs instrs: Iris predicate asserting instruction ownership     *)
  (*   for a finite map from absolute address to instruction (SyncVal: the   *)
  (*   same instruction lives at the same address in both worlds).           *)
  (*                                                                         *)
  (* sound_exec_instruction / ptsto_instrs_lookup below are the two pieces   *)
  (* Adequacy.v reuses (qualified) to build sound_exec_cfg_addr_myWP2 and    *)
  (* the rest of the myWP2_loop soundness chain.                            *)
  (* ====================================================================== *)
  Section Soundness.

    Import iris.base_logic.lib.iprop iris.proofmode.tactics.
    Import RiscvPmpIrisInstanceWithContracts.
    Import ProgramLogic.
    Import CHeapSpec.

    Context {Σ} {GS : sailGS2 Σ}.

    (* ptsto_instrs instrs: instruction ownership for a finite map from
       absolute address to instruction.  Each entry a ↦ i asserts ownership
       of instruction i at address a (SyncVal: the same instruction lives at
       the same address in both worlds).  Keying by absolute address makes the
       address arithmetic of the old list-based version unnecessary. *)
    (* ptsto_instrs_w: the WORD-INDEXED form — ownership of a specific raw
       instruction word at each address, as the concrete executor's `words`
       gmap names them.  This is what the soundness chain threads. *)
    Definition ptsto_instrs_w (words : bv xlenbits -> bv word)
        (instrs : gmap (bv xlenbits) AST) : iProp Σ :=
      ([∗ map] a ↦ i ∈ instrs,
         interp_ptsto_instr (SyncVal a) (SyncVal (words a)) (SyncVal i))%I.

    (* ptsto_instrs keeps its old MEANING — "some word that decodes to i lives
       at each address" — and hence its old role in ImplPre / the end theorems,
       which is why the trusted statement surface does not change.  The word is
       merely named: ∃-over-a-gmap-of-words is equivalent to the old
       ∃-inside-each-entry (interp_ptsto_instr used to carry `∃ v` itself), and
       here that equivalence is DEFINITIONAL in one direction and discharged by
       intro_ptsto_instrs in the other — it already receives the word list `ws`.
       PLAN-encoded-instr.md §4-SPIKE. *)
    Definition ptsto_instrs (instrs : gmap (bv xlenbits) AST) : iProp Σ :=
      (∃ words : bv xlenbits -> bv word, ptsto_instrs_w words instrs)%I.

    (* Extending the word map at an address the instruction map does not
       mention leaves ownership unchanged.  Needed by intro_ptsto_instrs, whose
       induction peels one instruction off `instrs` while the word map grows by
       one insert: the tail's entries must be unaffected by the head's key. *)
    (* Two word functions that AGREE on the program's addresses give the same
       ownership.  Needed by intro_ptsto_instrs, whose induction peels one
       instruction off `instrs` while the word function gains one case: the
       tail's addresses must be unaffected by the head's. *)
    (* SPLIT INSTRUCTION OWNERSHIP ALONG A SUBMAP, and rejoin -- it is a
       bi-entailment, so one lemma does both directions.

       This is what lets a BLOCK own only its own span while the enclosing run
       keeps the rest (PLAN-contract-ast §2c): the caller splits, hands the
       span to the block, and rejoins from the block's postcondition.  §2c
       listed this as "expected to be easy but unverified"; it is three
       tactics, verified 2026-09-23. *)
    Lemma ptsto_instrs_w_split (words : bv xlenbits -> bv word)
        (m M : gmap (bv xlenbits) AST) :
      m ⊆ M ->
      ptsto_instrs_w words M ⊣⊢ ptsto_instrs_w words m ∗ ptsto_instrs_w words (M ∖ m).
    Proof.
      intros Hsub. unfold ptsto_instrs_w.
      rewrite <- (map_difference_union m M Hsub) at 1.
      apply big_sepM_union. by apply map_disjoint_difference_r.
    Qed.

    Lemma ptsto_instrs_w_agree (w1 w2 : bv xlenbits -> bv word)
        (instrs : gmap (bv xlenbits) AST) :
      (forall a i, instrs !! a = Some i -> w1 a = w2 a) ->
      ptsto_instrs_w w1 instrs ⊢ ptsto_instrs_w w2 instrs.
    Proof.
      intros Hagree.
      unfold ptsto_instrs_w.
      apply big_sepM_mono.
      intros a i Hlk.
      by rewrite (Hagree a i Hlk).
    Qed.

    (* np: the incoming nextpc value, a PARAMETER here rather than the `∃ v`
       this used to hold, mirroring exec_instruction_prologue (Verifier.v).
       The POSTcondition's `∃ an` stays — that one is real, it is the step's
       output (tick_pc leaves pc = nextpc = an). *)
    (* w: the raw instruction word at address a, a PARAMETER for the same
       reason np is — the prologue owns ptstoinstr a w i, so the word is
       supplied rather than re-quantified per step. *)
    Definition semTripleOneInstrStep (PRE : iProp Σ) (instr : AST) (POST : RelVal ty_word -> iProp Σ) (a np w : RelVal ty_word) : iProp Σ :=
      semTriple [env] (PRE ∗ lptsreg nextpc np ∗ lptsreg pc a ∗ interp_ptsto_instr a w (SyncVal instr) ∗ ⌜ secLeak a ⌝)
        (FunDef RiscvPmpProgram.step)
        (fun ret _ => (∃ an, lptsreg nextpc an ∗ lptsreg pc an ∗ POST an) ∗ interp_ptsto_instr a w (SyncVal instr)  ∗ ⌜ secLeak a ⌝)%I.

    Lemma sound_exec_instruction {instr} a np w Φ (h : SCHeap) :
      cexec_instruction instr a np w Φ h ->
      ⊢ semTripleOneInstrStep (interpret_scheap h) instr
          (fun an => ∃ h' : SCHeap, interpret_scheap h' ∧ ⌜Φ an h'⌝ ∧ ⌜ secLeak an ⌝) a np w.
    Proof.
      cbv [cexec_instruction exec_instruction_prologue bind produce demonic
             produce_chunk lift_purespec CPureSpec.produce_chunk CPureSpec.pure
             CPureSpec.demonic CStoreSpec.evalStoreSpec].
      cbn - [consume].
      (* No `[%npc Hnpc]` destruct and no `specialize (Hverif npc)` any more:
         the prologue no longer produces a demonic variable for nextpc, so the
         value arrives as the parameter np instead of being quantified here. *)
      iIntros (Hverif) "(Hheap & Hnpc & Hpc & Hinstrs & %HsL)".
      apply sound_cexec in Hverif.
      iApply (semWP2_mono with "[-]").
      iApply (sound_stm foreignSemCFGVerif lemSemCFGVerif Hverif with "[] [$]").
      iApply contractsSound.
      iIntros ([v1|m1] δ1 [v2|m2] δ2); last done.
      2-3: iIntros "(%δ' & H & HF)"; auto.
      iIntros "(%δ' & eqδ' & %rv & eqrv & (%h1 & Hh1 & %Htrip))". clear Hverif.
      iFrame "eqδ' eqrv".
      destruct Htrip as [an Htrip].
      iPoseProof (consume_sound _ _ Htrip with "Hh1")
        as "[(Hpc & $ & (Han & (HsLa & _) & (HsLan & _))) (%h2 & Hh2 & %HΦ)]".
      iSplitL. iExists an. cbn. by iFrame.
      auto.
      auto.
    Qed.

    Add Ring BitVectorRing : (bv.ring_theory xlenbits).

    (* ptsto_instrs_lookup: extract the instruction stored at address v from
       ptsto_instrs, with a framing wand to restore it.  Used in
       sound_exec_cfg_addr_myWP2 (Adequacy.v) to split out the instruction at
       the current PC, execute it, then restore the full map.  This is a
       direct big_sepM_lookup_acc — the address arithmetic of the old list
       version (base + k*bytes_per_instr = v) is gone: the map key IS the
       address. *)
    Lemma ptsto_instrs_lookup (words : bv xlenbits -> bv word)
        (instrs : gmap (bv xlenbits) AST) (v : bv xlenbits) (i : AST) :
      instrs !! v = Some i →
      ptsto_instrs_w words instrs ⊢
        interp_ptsto_instr (SyncVal v) (SyncVal (words v)) (SyncVal i) ∗
        (interp_ptsto_instr (SyncVal v) (SyncVal (words v)) (SyncVal i) -∗
           ptsto_instrs_w words instrs).
    Proof.
      intros Hlk. unfold ptsto_instrs_w.
      by apply (big_sepM_lookup_acc
                  (fun a j => interp_ptsto_instr (SyncVal a) (SyncVal (words a)) (SyncVal j))
                  instrs v i).
    Qed.

  End Soundness.

End CFGVerificationDerived.
