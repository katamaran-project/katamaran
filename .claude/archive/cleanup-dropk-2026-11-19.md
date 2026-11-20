# PLAN-cleanup Phase 3: the dead-variable drop removed from the executor

Archived verbatim 2026-11-19. Source: case_study/RiscvPmp/CFGVer/Verifier.v and VerifierRel.v at commit 545a9d47 (line ranges below are of that commit; recover any block with `git show 545a9d47:<file>`). Phase 3 removed the drop (`drop_dead`/`cdrop_dead`, `drop_fuel`, the Factors framework, `rdrop_dead*`, the CEXT section), the applied-level pairing (`rbind_at`, `guard_reduce`, `rprop_guard`, `rconsume_at`, `refine_four5`, `OmegaIndep`/`omega_indep_*`), and reproved `rexF0`/`rexFS`/`rexec_triple_addr` with rsolve; `gc_binds_heap` and `refine_gc_heap` died with the old proofs (tools/reach.py). `option_convoy` (VerifierRel.v 1154-1173) and `refine_guard` (2104-2111) were kept and are not archived.

## case_study/RiscvPmp/CFGVer/Verifier.v

### lines 930-944 (gc_binds_heap)

```coq
    (* Symbolic mirror of VerifierRel.v's cgc_binds_heap: chunk_gc's bind    *)
    (* rewrites the heap and never moves the world (acc_refl), so binding   *)
    (* it just applies the continuation box unconditionally (T) to the      *)
    (* filtered heap.  Reflexivity because chunk_gc's own acc_refl already  *)
    (* makes SHeapSpec.bind's world bookkeeping collapse away definitionally. *)
    (* USE THIS to eliminate chunk_gc's bind BEFORE letting rsolve near the *)
    (* NEXT bind in the sequence — otherwise the generic RefineCompat/      *)
    (* rsolve machinery treats chunk_gc as if it could move to an arbitrary *)
    (* fresh world, and the resulting (spurious) extra world's accessibility *)
    (* doesn't associate with the rest on the nose (Acc composition isn't   *)
    (* definitionally associative), stalling the proof. *)
    Lemma gc_binds_heap {A w} (f : Box (Impl Unit (SHeapSpec A)) w)
        (Φ : Box (Impl A (Impl (fun w' => SHeap w') (fun w' => 𝕊 w'))) w) (h : SHeap w) :
      SHeapSpec.bind chunk_gc f Φ h = T f tt Φ (gc_heap h).
    Proof. reflexivity. Qed.
```

### lines 1463-1709 (all_ins, oc_ok, forallb_sc, forallb_sc_spec, itableW_free, etable_free, opened_free, var_dead, var_dead_andb, drop_candidate, find_dead, drop_dead, drop_fuel)

```coq
    (* ================================================================== *)
    (* PHASE 3 (PLAN-dropk.md §6): the dead-logical-variable liveness       *)
    (* computation and the drop loop.                                      *)
    (*                                                                     *)
    (* NOT YET WIRED INTO sexec_cfg_addr — that is Phase 4, and it changes  *)
    (* the VC, which breaks rexec_cfg_addr until Phase 5 re-pairs it.       *)
    (* Everything here is dead code today and the gate is green with it.    *)
    (*                                                                     *)
    (* The plan warned that this needs a DEPENDENT FOLD (each step's type   *)
    (* mentioning the previous step's smaller context).  It does not, and   *)
    (* avoiding it is the whole shape below: rather than computing a SET of *)
    (* dead variables and removing them together, `drop_dead` finds ONE,    *)
    (* drops it as a single step, and RE-SCANS at the new world.  Recursion *)
    (* is on fuel; nothing is dependently folded.                           *)
    (* ================================================================== *)

    (* Enumerate a context with its In-proofs.  Also not a dependent fold:   *)
    (* every proof in the result lives at the one fixed Γ.                   *)
    Fixpoint all_ins (Γ : LCtx) : list (sigT (fun b => (b ∈ Γ)%katamaran)) :=
      match Γ with
      | ctx.nil       => List.nil
      | ctx.snoc Δ b0 =>
          cons (existT b0 ctx.in_zero)
            (List.map (fun p => existT (projT1 p) (ctx.in_succ (projT2 p))) (all_ins Δ))
      end.

    Definition oc_ok {AT} `{OccursCheck AT} {Σ} {b}
        (bIn : (b ∈ Σ)%katamaran) (a : AT Σ) : bool :=
      match occurs_check bIn a with Some _ => true | None => false end.

    (* SHORT-CIRCUITING forallb, and the reason every `&&` in this block is
       spelled as a nested `if`.  `List.forallb` is `f a && forallb f l'`, and
       `&&` is `andb` -- a FUNCTION -- so under the call-by-value `vm_compute`
       BOTH arguments are evaluated and the walk never stops early.  Writing
       the match by hand makes the VM take exactly one branch.  Measured on a
       closed probe: `andb cheap_false slow` 1.416 s vs
       `if cheap_false then slow else false` 0.000 s.  This matters here and
       almost nowhere else, because `var_dead` runs once per LOGICAL VARIABLE
       per drop attempt per step and its roots include the O(K) instruction
       table -- so a non-short-circuiting conjunction re-walks the whole
       program for every candidate even after the variable has been found. *)
    Fixpoint forallb_sc {A} (f : A -> bool) (l : list A) : bool :=
      match l with
      | List.nil       => true
      | List.cons a l' => if f a then forallb_sc f l' else false
      end.

    Lemma forallb_sc_spec {A} (f : A -> bool) (l : list A) :
      forallb_sc f l = List.forallb f l.
    Proof.
      induction l as [|a l' IH]; cbn; [reflexivity|].
      destruct (f a); cbn; [exact IH|reflexivity].
    Qed.

    (* SInstrTableW / SExitTable are bespoke tuple-lists with no OccursCheck
       instance, so the check is spelled out over their TERM columns rather
       than adding instances to theories/.  The AnnotInstr payload is
       world-independent and cannot mention a logical variable. *)
    Definition itableW_free {w : World} {b} (bIn : (b ∈ w)%katamaran)
        (tbl : SInstrTableW w) : bool :=
      forallb_sc (fun e => match e with (t, x, _) =>
                      oc_ok (AT := STerm ty_xlenbits) bIn t
                      && oc_ok (AT := STerm ty_word) bIn x end) tbl.

    Definition etable_free {w : World} {b} (bIn : (b ∈ w)%katamaran)
        (exits : SExitTable w) : bool :=
      oc_ok (AT := STerm ty_xlenbits) bIn exits.

    (* auto_open's record (D4): only its address column is a term *)
    Definition opened_free {w : World} {b} (bIn : (b ∈ w)%katamaran)
        (os : SOpened w) : bool :=
      forallb_sc (fun e => match e with (_, _, _, p) =>
                      oc_ok (AT := STerm ty_xlenbits) bIn p end) os.

    (* ALL the roots.  `trans` is the one that is easy to forget and the one
       whose omission would be UNSOUND rather than merely incomplete — see
       sexec_cfg_addr's comment below and PLAN-dropk.md §4bis. *)
    Definition var_dead {Σ0 : LCtx} {w : World} {b}
        (bIn : (b ∈ w)%katamaran)
        (trans : Sub Σ0 w) (tbl : SInstrTableW w) (exits : SExitTable w)
        (os : SOpened w) (apc anp : Term (wctx w) ty_xlenbits) (wd : Term (wctx w) ty_word)
        (h : SHeap (wctx w)) : bool :=
      (* ORDER IS DELIBERATE and is half of the fix: cheapest and
         most-likely-to-hit roots first, the O(K) instruction table LAST.  The
         variables this is asked about are havoced registers, whose occurrence
         is in the heap -- so for them the table is now never walked at all.
         `wd` is REDUNDANT-but-true: it is one of the table's word column, so
         itableW_free below already implies it.  It is listed anyway because the
         drop's continuation captures `wd` and so the Factors CARRIER must cover
         it -- and the carrier is read off this conjunction (PLAN-dropk.md §15).
         See forallb_sc above for why these are nested `if`s and not `&&`. *)
      if oc_ok (AT := STerm ty_xlenbits) bIn apc then (
      if oc_ok (AT := STerm ty_xlenbits) bIn anp then (
      if oc_ok (AT := STerm ty_word) bIn wd then (
      if oc_ok (AT := Sub Σ0) bIn trans then (
      if oc_ok (AT := SHeap) bIn h then (
      if oc_ok (AT := PathCondition) bIn (wco w) then (
      if opened_free bIn os then (
      if etable_free bIn exits then
        itableW_free bIn tbl
      else false)
      else false)
      else false)
      else false)
      else false)
      else false)
      else false)
      else false.

    (* Bridge back to the original conjunction, IN THE ORIGINAL ORDER, so that
       VerifierRel.v's wb_bundle can keep peeling it with andb_true_iff. *)
    Lemma var_dead_andb {Σ0 : LCtx} {w : World} {b}
        (bIn : (b ∈ w)%katamaran)
        (trans : Sub Σ0 w) (tbl : SInstrTableW w) (exits : SExitTable w)
        (os : SOpened w)
        (apc anp : Term (wctx w) ty_xlenbits) (wd : Term (wctx w) ty_word)
        (h : SHeap (wctx w)) :
      var_dead bIn trans tbl exits os apc anp wd h =
        (oc_ok (AT := PathCondition) bIn (wco w)
         && oc_ok (AT := SHeap) bIn h
         && oc_ok (AT := Sub Σ0) bIn trans
         && oc_ok (AT := STerm ty_xlenbits) bIn apc
         && oc_ok (AT := STerm ty_xlenbits) bIn anp
         && itableW_free bIn tbl
         && etable_free bIn exits
         && oc_ok (AT := STerm ty_word) bIn wd
         && opened_free bIn os).
    Proof.
      unfold var_dead.
      destruct (oc_ok (AT := STerm ty_xlenbits) bIn apc),
               (oc_ok (AT := STerm ty_xlenbits) bIn anp),
               (oc_ok (AT := STerm ty_word) bIn wd),
               (oc_ok (AT := Sub Σ0) bIn trans),
               (oc_ok (AT := SHeap) bIn h),
               (oc_ok (AT := PathCondition) bIn (wco w)),
               (opened_free bIn os),
               (etable_free bIn exits),
               (itableW_free bIn tbl); reflexivity.
    Qed.

    (* The witness term is needed for the ACCESSIBILITY, not for the tree:
       calling the continuation at the smaller world needs a Sub with an entry
       for every variable, x included.  `ty.inhabit`'s None on
       enum/tuple/union/record therefore still under-approximates — but every
       variable we actually want to drop is a havoced register, i.e. bvec, and
       `inhabit (bvec n) = Some bv.zero`. *)
    Definition drop_candidate (w : World) : Type :=
      sigT (fun b : LVar∷Ty =>
        sigT (fun bIn : (b ∈ w)%katamaran =>
          Term (@ctx.remove _ (wctx w) b bIn) (type b))).

    Definition find_dead {Σ0 : LCtx} {w : World}
        (trans : Sub Σ0 w) (tbl : SInstrTableW w) (exits : SExitTable w)
        (os : SOpened w) (apc anp : Term (wctx w) ty_xlenbits) (wd : Term (wctx w) ty_word)
        (h : SHeap (wctx w))
        : option (drop_candidate w) :=
      List.fold_right
        (fun p acc =>
           match acc with
           | Some _ => acc
           | None =>
               if var_dead (projT2 p) trans tbl exits os apc anp wd h
               then match ty.inhabit (type (projT1 p)) with
                    | Some v => Some (existT (projT1 p)
                                        (existT (projT2 p)
                                           (term_val (type (projT1 p)) v)))
                    | None   => None
                    end
               else None
           end)
        None (all_ins (wctx w)).

    (* One drop per iteration, re-scanning at the new world.  `fuel` bounds the
       number of drops per call; |wctx w| is the natural bound.

       Note `@acc_subst_right` and `@SymProp.dropk` are applied with `@`: both
       have trailing implicits that make their `x` argument maximally inserted,
       so the un-`@`-ed form silently shifts `name b` onto the witness slot. *)
    Fixpoint drop_dead (fuel : nat) {Σ0 : LCtx} {w : World}
        (trans : Sub Σ0 w) (tbl : SInstrTableW w) (exits : SExitTable w)
        (os : SOpened w) (apc anp : Term (wctx w) ty_xlenbits) (wd : Term (wctx w) ty_word)
        {struct fuel} : SHeapSpec Unit w :=
      match fuel with
      | O   => SHeapSpec.pure tt
      | S n =>
          fun POST h =>
            match find_dead trans tbl exits os apc anp wd h with
            | None   => POST w acc_refl tt h
            | Some c =>
                let b   := projT1 c in
                let bIn := projT1 (projT2 c) in
                let t0  := projT2 (projT2 c) in
                match occurs_check bIn h with
                | None    => POST w acc_refl tt h   (* unreachable: find_dead checked it *)
                | Some h' =>
                    (* Convoy match: the drop's forward accessibility needs the
                       occurs-check EQUATION, not just its success, so that it
                       can target `wdrop w x` — the same world `psafe (dropk …)`
                       is defined at.  Using acc_subst_right here would land at
                       `wsubst w x t0`, only propositionally equal, and force a
                       dependent rewrite of a World inside psafe. *)
                    (match occurs_check bIn (wco w) as o
                           return occurs_check bIn (wco w) = o -> 𝕊 (wctx w) with
                     | Some pc' =>
                         fun Hpc =>
                           let om := @acc_drop w (name b) (type b) bIn pc' Hpc t0 in
                           @SymProp.dropk (wctx w) (name b) (type b) bIn
                             (drop_dead n
                                (persist (A := Sub Σ0) trans om)
                                (persist_itableW om tbl) (persist_etable om exits)
                                (persist_opened om os)
                                (persist__term apc om) (persist__term anp om)
                                (persist__term wd om)
                                (four POST om) h')
                     | None => fun _ => POST w acc_refl tt h
                     end) eq_refl
                end
            end
      end.

    (* The A/B knob for the drop, and DELIBERATELY NOT A BOOLEAN FLAG.
       PLAN-chunk-gc.md §2 rejected a flag in this exact code for reasons that
       apply verbatim here — chiefly that flag SKEW is an established failure
       mode (a port left Adequacy.v at `false` while Contracts.v emitted `true`,
       so the fast VC could not reach the adequacy chain at all).

       Fuel is a better knob than a bool on every axis: `drop_dead 0` IS
       `SHeapSpec.pure tt`, which binds at acc_refl and collapses definitionally
       (the ghost_binds_nil precedent), so 0 gives a BYTE-IDENTICAL tree; there
       is ONE code path rather than two, so the refinement is proved once
       instead of per-branch; and being a single Definition with no threading,
       it cannot skew. A/B is two builds, which is what §2 asks for anyway.

       Kept at 0 until the refinement (Phase 5) is re-paired. rexec_cfg_addr
       must handle `drop_dead` for an ARBITRARY fuel, never by reducing this
       constant, or flipping it later would reopen the proof.

       PHASE 7 (2026-08-31): the refinement IS re-paired and the whole chain is
       Qed + gate-green, so the knob is live.  MEASURED at 8 and left at 0:
       the drop FIRES (1/7/4 dropk nodes on Countdown/Cmovznz4/KeyScheduleLoop)
       but peak |Sigma| moves by at most ONE, because the variables it finds
       dead are not on the peak path and no live example calls havoc_regs --
       the +7-dead-lvars-per-trip population it was built for.  Turning it on
       rewrites every VC and needs a full gate run, for one binder on one
       example.  Full write-up, including why SymProp size is the WRONG
       instrument here: diagnostics/dropk-firing-payoff.md. *)
    Definition drop_fuel : nat := 0.
```

### lines 1711-1726 (comment on `trans` (rewritten))

```coq
    (* `trans` is THE ACCUMULATED TRANSLATION: the contract context's variables
       as terms over the CURRENT world, i.e. `persist δ1 …` from
       sexec_triple_addr below.  It is threaded and persisted exactly like
       tbl/exits and is otherwise UNUSED — it exists so that the dead-variable
       drop (PLAN-dropk.md) can occurs-check it.

       Why it has to be here rather than inferred later: the outer continuation
       of the executor is `consume ens δ3` with `δ3 = persist δ1 (θ2 ∘ θ3)`, so
       δ1 is the ONLY thing that continuation's ω-dependence factors through
       (PLAN-dropk.md §4bis).  The executor cannot see that continuation, so a
       variable live only in δ1 would look dead against heap/pc/tbl/exits and be
       dropped unsoundly.  Occurs-checking `tbl` is NOT a substitute: a component
       of the translation unused by the table is invisible in
       `subst_itable ζ tbl` yet still present in δ3.  And it must be δ1, not ζ
       alone — δ1 = snoc ζ a2 with a2 the INITIAL pc, which the live `apc` no
       longer covers once the loop advances. *)
```

### lines 1852-1867 (step_after_drop comment (rewritten))

```coq
    (* THE POST-DROP STEP BODY, HOISTED OUT OF sexec_cfg_addr.
       It is a plain let-hoist — the same chain, in the same order, with the
       persist layers split at the drop instead of accumulated across it — and it
       exists for ONE reason, in the refinement proof rather than the executor:

       `rdrop_dead` needs `Factors (dbundle …) sΦ`, i.e. that drop_dead's
       continuation depends on the drop's accessibility ONLY through the persisted
       bundle.  Written inline, that continuation is `fun w1 θd _ => ⟨the chain⟩`
       and the witness `g` demanded by Factors would have to be a hand-copy of the
       chain living in VerifierRel.v, kept in sync by hand forever.  Hoisted, the
       continuation IS `step_after_drop rec ai (persist tr0 θd) … (four Φ' θd)`,
       so `g` is this very definition and there is nothing to keep in sync.

       Every argument at the call site below is literally `persist <the same thing
       drop_dead was given> θd`.  That is not stylistic: it is what makes Factors'
       witness definitional rather than a proof obligation. *)
```

### lines 2048-2073 (old core arm of sexec_cfg_addr (replaced))

```coq
                   ⟨ θ0 ⟩ _    <- chunk_gc ;;
                   (* Drop dead logical variables AFTER chunk_gc, so the check
                      sees the post-GC heap — the leaked encodes_instr chunks
                      the GC removes are exactly what used to keep per-trip
                      variables alive in the heap root.  Placed inside this
                      branch rather than before the `match fuel`, so `emsg`
                      stays at world w and only the persist chains lengthen. *)
                   (* The bundle is named ONCE so that drop_dead's arguments and
                      step_after_drop's are visibly the same objects, the latter
                      persisted by θd.  Factors' witness reads straight off that. *)
                   let tr0 := persist (A := Sub Σ0) trans θ0 in
                   let tb0 := persist_itableW θ0 tbl in
                   let ex0 := persist_etable  θ0 exits in
                   let os0 := persist_opened  θ0 os in
                   let pc0 := persist__term apc θ0 in
                   let np0 := persist__term anp θ0 in
                   let wd0 := persist__term wd  θ0 in
                   ⟨ θd ⟩ _    <- drop_dead drop_fuel tr0 tb0 ex0 os0 pc0 np0 wd0 ;;
                   step_after_drop (@sexec_cfg_addr Σ0 n' self false) ai
                     (persist (A := Sub Σ0) tr0 θd)
                     (persist_itableW θd tb0)
                     (persist_etable  θd ex0)
                     (persist_opened  θd os0)
                     (persist__term pc0 θd)
                     (persist__term np0 θd)
                     (persist__term wd0 θd)
```

### lines 2080-2261 (cext_chunk_gc, cext_sexec_ghost, cext_sexec_ghosts, cext_auto_open, cext_sexec_before, cext_auto_close, cext_sexec_instruction, option_convoy_eq, cext_drop_dead, cext_step_after_drop, cext_sexec_block_at, cext_sexec_block, cext_sexec_block_chk, cext_sexec_cfg_addr)

```coq
    (* ================================================================== *)
    (* CONTINUATION EXTENSIONALITY for the CFGVer executor.                *)
    (*                                                                    *)
    (* This closes the chain that PLAN-dropk.md §16 opened:  PExt/CExt in   *)
    (* theories/Symbolic/Monads.v, SExt + exec_aux + sexec in               *)
    (* theories/MicroSail/SymbolicExecutor.v, and these.  Together they say  *)
    (* the symbolic executor produces the SAME TREE from pointwise-equal     *)
    (* continuations -- which is what lets the drop's premise propagate      *)
    (* through a step WITHOUT functional extensionality.                     *)
    (* ================================================================== *)
    Lemma cext_chunk_gc {w : World} : CExt (chunk_gc (w := w)).
    Proof. intros P1 P2 HP h. unfold chunk_gc. apply HP. Qed.

    Lemma cext_sexec_ghost (a : Annot) {w : World} : CExt (sexec_ghost a (w := w)).
    Proof.
      destruct a.
      - cbn. apply cext_debug, cext_pure.
      - cbn. apply cext_call_lemma.
      - (* AnnotCLemma: a call_lemma.  NO cbn: it would unfold call_lemma at
           the concrete clem_lemma and defeat the apply. *)
        apply cext_call_lemma.
    Qed.

    Lemma cext_sexec_ghosts (gs : list Annot) {w : World} :
      CExt (sexec_ghosts gs (w := w)).
    Proof.
      revert w. induction gs as [|a gs IH]; intros w; cbn.
      - apply cext_pure.
      - apply cext_bind; [apply cext_sexec_ghost|]. intros w1 th1 _. apply IH.
    Qed.

    Lemma cext_auto_open (i : AST) {w : World} (os : SOpened w) :
      CExt (auto_open i os).
    Proof.
      intros P1 P2 HP h. unfold auto_open.
      destruct (auto_open_pick i h) as [[[[k s] t] p]|]; [|apply HP].
      apply cext_sexec_ghosts. intros w1 th1 a1 h1. apply HP.
    Qed.

    Lemma cext_sexec_before (ai : AnnotInstr) {w : World} (os : SOpened w) :
      CExt (sexec_before ai os).
    Proof.
      unfold sexec_before.
      apply cext_bind; [apply cext_sexec_ghosts|]. intros w1 th1 _.
      apply cext_auto_open.
    Qed.

    Lemma cext_auto_close {w : World} (os : SOpened w) : CExt (auto_close os).
    Proof. intros P1 P2 HP h. unfold auto_close. apply cext_sexec_ghosts, HP. Qed.

    (* cext_evalStoreSpec + sext_sexec is the bridge down into the CORE
       executor; without those two this lemma has no way through `sexec`. *)
    Lemma cext_sexec_instruction (i : AST) {w : World}
        (a np : Term (wctx w) ty_xlenbits) (wd : Term (wctx w) ty_word) :
      CExt (sexec_instruction i a np wd).
    Proof.
      unfold sexec_instruction.
      apply cext_bind; [apply cext_produce|]. intros w1 th1 _.
      apply cext_bind; [apply SStoreSpec.cext_evalStoreSpec, sext_sexec|].
      intros w2 th2 _.
      apply cext_bind; [apply cext_angelic|]. intros w3 th3 na.
      apply cext_bind; [apply cext_consume|]. intros w4 th4 _.
      apply cext_pure.
    Qed.

    (* TWO-SIDED convoy elimination: drop_dead's inner match appears on BOTH
       sides of the equation, so the one-sided form cannot be used.  As there,
       `S` being a variable is what makes `destruct S` legal. *)
    Lemma option_convoy_eq {X T : Type} {S : option X}
        (f1 f2 : forall v : X, S = Some v -> T) (g1 g2 : S = None -> T)
        (Hf : forall v (e : S = Some v), f1 v e = f2 v e)
        (Hg : forall e : S = None, g1 e = g2 e) :
      (match S as o return S = o -> T with Some v => f1 v | None => g1 end) eq_refl
      = (match S as o return S = o -> T with Some v => f2 v | None => g2 end) eq_refl.
    Proof.
      revert f1 f2 g1 g2 Hf Hg. generalize (@eq_refl _ S).
      destruct S as [v|]; intros e f1 f2 g1 g2 Hf Hg; [apply Hf | apply Hg].
    Qed.

    (* Two traps in this one, both about the drop's world index:
       - `destruct c as [b [bIn t0]]` FIRST.  Left as `projT1 c`, the goal's
         world index is `ctx.remove … {| name := name (projT1 c); … |}` -- an
         ETA-EXPANDED record -- and the IH's `wctx ?w` cannot be inverted
         against it.
       - even then, `apply IH` cannot infer `?w` from a type index, so the
         target world must be supplied: `refine (IH (@wdrop w (name b) (type b)
         bIn) …)`, with `@` per the standing maximally-inserted-x trap. *)
    Lemma cext_drop_dead {Sg0 : LCtx} (fuel : nat) :
      forall {w : World} (trans : Sub Sg0 w) (tbl : SInstrTableW w)
        (exits : SExitTable w) (os : SOpened w) (apc anp : Term (wctx w) ty_xlenbits)
        (wd : Term (wctx w) ty_word),
        CExt (drop_dead fuel trans tbl exits os apc anp wd).
    Proof.
      induction fuel as [|n IH];
        intros w trans tbl exits os apc anp wd P1 P2 HP h.
      - apply HP.
      - cbn [drop_dead].
        destruct (find_dead trans tbl exits os apc anp wd h) as [c|]; [|apply HP].
        destruct c as [b [bIn t0]]. cbn [projT1 projT2].
        destruct (occurs_check bIn h) as [h'|]; [|apply HP].
        apply option_convoy_eq.
        + intros v e. f_equal.
          refine (IH (@wdrop w (name b) (type b) bIn) _ _ _ _ _ _ _ _ _ _ h').
          intros w' th' a' h''. unfold four. apply HP.
        + intros e. apply HP.
    Qed.

    Lemma cext_step_after_drop {Sg0 : LCtx}
        (rec : forall w : World, Sub Sg0 w -> SInstrTableW w -> SExitTable w ->
                 SOpened w -> Term (wctx w) ty_xlenbits -> Term (wctx w) ty_xlenbits ->
                 SHeapSpec (STerm ty_xlenbits) w)
        (Hrec : forall w trans tbl exits os apc anp,
                  CExt (rec w trans tbl exits os apc anp))
        (ai : AnnotInstr) {w : World}
        (trans : Sub Sg0 w) (tbl : SInstrTableW w) (exits : SExitTable w)
        (os : SOpened w)
        (apc anp : Term (wctx w) ty_xlenbits) (wd : Term (wctx w) ty_word) :
      CExt (step_after_drop rec ai trans tbl exits os apc anp wd).
    Proof.
      unfold step_after_drop.
      apply cext_bind; [apply cext_sexec_before|]. intros w1 th1 os1.
      apply cext_bind; [apply cext_sexec_instruction|]. intros w2 th2 apc'.
      apply cext_bind; [apply cext_sexec_ghosts|]. intros w3 th3 _.
      apply Hrec.
    Qed.

    Lemma cext_sexec_block_at (b : BlkAnnot) {w : World} (evs : SHeapSpec.EvList w)
        (fx : Sub (blk_fixed b) w) (apc : Term (wctx w) ty_xlenbits) :
      CExt (sexec_block_at b evs fx apc).
    Proof.
      unfold sexec_block_at.
      apply cext_bind; [apply cext_lift_purespec, SPureSpec.pext_angelic_ctx|].
      intros w1 th1 ent.
      apply cext_bind; [apply cext_consume_ev|]. intros w2 th2 _.
      apply cext_bind; [apply cext_produce|]. intros w3 th3 _.
      apply cext_pure.
    Qed.

    Lemma cext_sexec_block (b : BlkAnnot) {w : World} (apc : Term (wctx w) ty_xlenbits) :
      CExt (sexec_block b apc).
    Proof.
      unfold sexec_block.
      apply cext_bind; [apply cext_lift_purespec, SPureSpec.pext_angelic_ctx|].
      intros w1 th1 fx. apply cext_sexec_block_at.
    Qed.

    Lemma cext_sexec_block_chk {w : World} (tbl : SInstrTableW w) (b : BlkAnnot)
        (apc : Term (wctx w) ty_xlenbits) :
      CExt (sexec_block_chk tbl b apc).
    Proof.
      unfold sexec_block_chk.
      destruct (blk_code_in tbl apc _); [apply cext_sexec_block|apply cext_error].
    Qed.

    Lemma cext_sexec_cfg_addr {Sg0 : LCtx} (fuel : nat) :
      forall (self : option (SelfCall Sg0)) (first : bool)
        {w : World} (trans : Sub Sg0 w) (tbl : SInstrTableW w)
        (exits : SExitTable w) (os : SOpened w) (apc anp : Term (wctx w) ty_xlenbits),
        CExt (sexec_cfg_addr fuel self first trans tbl exits os apc anp).
    Proof.
      induction fuel as [|n IH]; intros self first w trans tbl exits os apc anp;
        cbn [sexec_cfg_addr].
      - apply cext_error.
      - destruct (andb (negb first) (is_exit exits apc)).
        { destruct self as [sc|]; [|apply cext_pure].
          apply cext_bind; [apply cext_auto_close|]. intros w1 th1 _.
          apply cext_pure. }
        destruct (if andb (negb first) (is_head tbl apc) then self else None)
          as [sc|].
        { apply cext_bind; [apply cext_sexec_block_at|]. intros w1 th1 apc'.
          apply cext_bind; [apply cext_demonic|]. intros w2 th2 np'.
          apply IH. }
        destruct (lookup_instr tbl apc) as [[wd ai]|]; [|apply cext_error].
        destruct (ai_block ai) as [b|].
        { apply cext_bind; [apply cext_sexec_block_chk|]. intros w1 th1 apc'.
          apply cext_bind; [apply cext_demonic|]. intros w2 th2 np'.
          apply IH. }
        apply cext_bind; [apply cext_chunk_gc|]. intros w0 th0 _.
        apply cext_bind; [apply cext_drop_dead|]. intros w1 th1 _.
        apply cext_step_after_drop. intros w' trans' tbl' exits' os' apc' anp'.
        apply IH.
    Qed.
```

## case_study/RiscvPmp/CFGVer/VerifierRel.v

### lines 163-178 (cdrop_dead, mono_cdrop_dead, cdrop_binds)

```coq
    (* Concrete mirror of the dead-logical-variable drop.  There are no logical
       variables concretely, so it is the IDENTITY — but it must exist as a
       BIND, because refine_bind pairs a symbolic bind with a concrete one and
       drop_dead is bound on the symbolic side.  Costs nothing in the term:
       `bind (pure tt) k` is `k tt` definitionally (cdrop_binds below). *)
    Definition cdrop_dead : CHeapSpec unit :=
      fun POST h => POST tt h.

    #[export] Instance mono_cdrop_dead :
      Monotonic (MHeapSpec eq) cdrop_dead.
    Proof. firstorder. Qed.

    Lemma cdrop_binds {A} (k : CHeapSpec A) (Φ : A -> SCHeap -> Prop) (h : SCHeap) :
      (_ <- cdrop_dead ;; k) Φ h = k Φ h.
    Proof. reflexivity. Qed.

```

### lines 450-450 (the `cdrop_dead` bind in cexec_cfg_addr)

```coq
                         _ <- cdrop_dead ;;
```

### lines 589-604 (refine_gc_heap)

```coq
    (* Heap-only companion to refine_chunk_gc, for bullets that need to
       transport an ALREADY-INTRODUCED heap fact (rh : ℛ⟦RHeap⟧ ch sh) across
       the GC filter directly — i.e. after iIntros'ing ch/sh but BEFORE
       calling rsolve on the next bind in the sequence.  Going through
       refine_chunk_gc's generic RefineCompat/rsolve pairing instead would
       introduce a spurious extra world for chunk_gc's step (rsolve cannot
       see that chunk_gc's own acc_refl makes that step's world motion
       trivial), and Acc composition doesn't associate definitionally, so
       that extra world's accessibility gets stuck later in the proof. *)
    Lemma refine_gc_heap {w : World} (ch : SCHeap) (sh : SHeap w) :
      (ℛ⟦RHeap⟧ ch sh ⊢ ℛ⟦RHeap⟧ (cgc_heap ch) (gc_heap sh))%I.
    Proof.
      constructor. intros ι Hpc Hrel.
      unfold RHeap, RInst, repₚ in *. cbn in *.
      now rewrite inst_gc_heap Hrel.
    Qed.
```

### lines 814-1153 (Factors, factors_four, WitnessBlind, witness_blind_of_oc, factors_witness_indep', wb_of_ocok, wb_etable, wb_itableW, OpenedC, wb_opened, dcarrier, dbundle, wb_bundle, zz_persist_itableW_subst, zz_persist_etable_subst, zz_persist_opened_subst, dbundle_persist, find_dead_sound, rel_pointwise, factors_box_drop)

```coq


    (* ================================================================== *)
    (* THE DROPK REFINEMENT FRAMEWORK.                                     *)
    (*                                                                    *)
    (* Ported verbatim from Example/ZZDropRefineProbe.v and                *)
    (* Example/ZZRexecDropProbe.v (2026-08-31), where it was built and       *)
    (* checked interactively -- pet cannot open THIS file, so everything     *)
    (* below was developed against those two probes.  cdrop_dead is NOT      *)
    (* re-declared here: it already exists above (the concrete mirror of the *)
    (* drop, an identity CHeapSpec action).                                  *)
    (* ================================================================== *)
  Section Fac.
    Context {A : LCtx -> Type} {SubstA : Subst A} {SubstLawsA : SubstLaws A}
            {OccA : OccursCheck A} {OccLawsA : OccursCheckLaws A}.

    (* Generic in the VALUE type V: rdrop_dead uses it at Unit (drop_dead returns
       nothing), but sexec_cfg_addr's own ambient continuation carries an
       STerm ty_xlenbits, and that is the Factors the drop's premise is derived
       from.  Nothing in the three lemmas below inspects V. *)
    Definition Factors {V : TYPE} {w : World} (a : A (wctx w))
        (sPhi : forall w2 : World, Acc w w2 -> V w2 -> SHeap w2 -> 𝕊 w2) : Prop :=
      exists g : forall w2 : World, A (wctx w2) -> V w2 -> SHeap w2 -> 𝕊 w2,
        forall (w2 : World) (om : Acc w w2) (v : V w2) (h : SHeap w2),
          sPhi w2 om v h = g w2 (persist (A := A) a om) v h.

    (* CLOSED: and note the new carrier is `persist a om`, which is EXACTLY
       what drop_dead already passes to its recursive call.  That is why the
       executor threads the carrier at all. *)
    Lemma factors_four {V : TYPE} {w : World} (a : A (wctx w))
        (sPhi : forall w2 : World, Acc w w2 -> V w2 -> SHeap w2 -> 𝕊 w2)
        {w1 : World} (om : Acc w w1) :
      Factors a sPhi -> Factors (persist (A := A) a om) (four sPhi om).
    Proof.
      intros [g Hg]. exists g. intros w2 om2 v h.
      unfold four. rewrite Hg. now rewrite persist_trans.
    Qed.

    (* factors_witness_indep needs only substitution-invariance of the carrier,
       not an occurs-check on it.  Saying so directly DECOUPLES the carrier from
       OccursCheck instances -- which matters, because the real carrier bundles
       tbl/exits and those deliberately have none (Verifier.v spells their check
       out over the term columns instead). *)
    Definition WitnessBlind {w : World} {x : LVar} {σ : Ty}
        (xIn : (x∷σ ∈ w)%katamaran) (a : A (wctx w)) : Prop :=
      forall t1 t2 : Term (wctx w - x∷σ) σ,
        subst a (sub_single xIn t1) = subst a (sub_single xIn t2).

    (* ...and it follows from the occurs-check for any component that has one,
       so componentwise checks feed a bundled carrier. *)
    Lemma witness_blind_of_oc {w : World} {x : LVar} {σ : Ty}
        {xIn : (x∷σ ∈ w)%katamaran} (a : A (wctx w)) (a' : A (wctx w - x∷σ))
        (Ha : occurs_check xIn a = Some a') : WitnessBlind xIn a.
    Proof.
      intros t1 t2.
      pose proof (occurs_check_sound xIn a) as HH.
      unfold OccursCheckSoundPoint in HH. rewrite Ha in HH.
      inversion HH as [? Heq|]. rewrite Heq.
      now rewrite !subst_shift_single.
    Qed.

    Lemma factors_witness_indep' {V : TYPE} {w : World} {x : LVar} {σ : Ty}
        {xIn : (x∷σ ∈ w)%katamaran} {pc' : PathCondition (wctx w - x∷σ)}
        (Hpc : occurs_check xIn (wco w) = Some pc')
        (a : A (wctx w)) (Hbl : WitnessBlind xIn a)
        (sPhi : forall w2 : World, Acc w w2 -> V w2 -> SHeap w2 -> 𝕊 w2)
        (Hfac : Factors a sPhi)
        (t1 t2 : Term (wctx w - x∷σ) σ) (w2 : World)
        (om2 : Acc (@wdrop w x σ xIn) w2) (v : V w2) (h : SHeap w2) :
      sPhi w2 (acc_trans (@acc_drop w x σ xIn pc' Hpc t1) om2) v h
      = sPhi w2 (acc_trans (@acc_drop w x σ xIn pc' Hpc t2) om2) v h.
    Proof.
      destruct Hfac as [g Hg]. rewrite !Hg. f_equal.
      rewrite !persist_trans. f_equal.
      rewrite !persist_subst. cbn. apply Hbl.
    Qed.
  End Fac.

  (* ================================================================== *)
  (* The premise machinery, complete.  Together these give rdrop_dead's  *)
  (* induction exactly what it needs, with `Factors (dbundle ...) sPhi`  *)
  (* as the ONLY premise:                                                *)
  (*   - at the recursive call, factors_four + dbundle_persist           *)
  (*     re-establish it;                                                *)
  (*   - at the drop, wb_bundle + factors_witness_indep' kill the        *)
  (*     witness dependence.                                             *)
  (* WitnessBlind is therefore a LEMMA from var_dead, not a premise --   *)
  (* which is what makes the induction close at all.                     *)
  (* ================================================================== *)

  Lemma wb_of_ocok {A : LCtx -> Type} {SubstA : Subst A} {SubstLawsA : SubstLaws A}
      {OccA : OccursCheck A} {OccLawsA : OccursCheckLaws A}
      {w : World} {x σ} (xIn : (x∷σ ∈ w)%katamaran) (a : A (wctx w)) :
    oc_ok xIn a = true -> WitnessBlind xIn a.
  Proof.
    unfold oc_ok. destruct (occurs_check xIn a) eqn:E; [|discriminate].
    intros _. exact (witness_blind_of_oc E).
  Qed.

  Lemma wb_etable {w : World} {x σ} (xIn : (x∷σ ∈ w)%katamaran) (l : SExitTable w) :
    etable_free xIn l = true ->
    @WitnessBlind (fun Sg => Term Sg ty_xlenbits) _ w x σ xIn l.
  Proof.
    unfold etable_free. intros H. exact (wb_of_ocok xIn l H).
  Qed.

  Lemma wb_itableW {w : World} {x σ} (xIn : (x∷σ ∈ w)%katamaran) (l : SInstrTableW w) :
    itableW_free xIn l = true ->
    @WitnessBlind (fun Sg => list (Term Sg ty_xlenbits * Term Sg ty_word * AnnotInstr)) _ w x σ xIn l.
  Proof.
    unfold itableW_free. intros H t1 t2.
    induction l as [|[[t v] i] l' IH]; cbn in *; [reflexivity|].
    apply Bool.andb_true_iff in H as [H1 H2].
    apply Bool.andb_true_iff in H1 as [Ha Hb].
    rewrite (IH H2). f_equal. f_equal. f_equal.
    exact (wb_of_ocok xIn t Ha t1 t2).
    exact (wb_of_ocok xIn v Hb t1 t2).
  Qed.

  (* D6a: the opened-cells list (Verifier.SOpened) as a carrier column. *)
  Definition OpenedC : LCtx -> Type :=
    fun Sg => list (nat * Z * string * Term Sg ty_xlenbits).

  Lemma wb_opened {w : World} {x σ} (xIn : (x∷σ ∈ w)%katamaran) (os : SOpened w) :
    opened_free xIn os = true ->
    @WitnessBlind OpenedC _ w x σ xIn os.
  Proof.
    unfold opened_free. rewrite forallb_sc_spec. intros H t1 t2.
    induction os as [|[[[k s] t] p] os' IH]; cbn in *; [reflexivity|].
    apply Bool.andb_true_iff in H as [Hp H2].
    rewrite (IH H2). f_equal. f_equal.
    exact (wb_of_ocok xIn p Hp t1 t2).
  Qed.

  (* SEVEN components since D6a (os, the opened-cells list, after exits).
     SIX components, not five.  `wd` (the instruction word out of lookup_instr)
     is captured by the drop's continuation -- step_after_drop persists it by
     theta_d like everything else -- so the Factors carrier must cover it or the
     witness does not exist.  It costs nothing operationally: var_dead's new
     conjunct is implied by itableW_free, since wd IS one of the table's words. *)
  Definition dcarrier (Sg0 : LCtx) : LCtx -> Type :=
    fun Sg => (Sub Sg0 Sg *
               list (Term Sg ty_xlenbits * Term Sg ty_word * AnnotInstr) *
               Term Sg ty_xlenbits *
               OpenedC Sg *
               Term Sg ty_xlenbits *
               Term Sg ty_xlenbits *
               Term Sg ty_word)%type.

  Definition dbundle {Sg0 : LCtx} {w : World}
      (trans : Sub Sg0 w) (tbl : SInstrTableW w) (exits : SExitTable w)
      (os : SOpened w)
      (apc anp : Term (wctx w) ty_xlenbits) (wd : Term (wctx w) ty_word)
      : dcarrier Sg0 (wctx w) :=
    (trans, tbl, exits, os, apc, anp, wd).

  Lemma wb_bundle {Sg0 : LCtx} {w : World} {x σ} (xIn : (x∷σ ∈ w)%katamaran)
      (trans : Sub Sg0 w) (tbl : SInstrTableW w) (exits : SExitTable w)
      (os : SOpened w)
      (apc anp : Term (wctx w) ty_xlenbits) (wd : Term (wctx w) ty_word)
      (h : SHeap (wctx w)) :
    var_dead xIn trans tbl exits os apc anp wd h = true ->
    @WitnessBlind (dcarrier Sg0) _ w x σ xIn (dbundle trans tbl exits os apc anp wd).
  Proof.
    intros H t1 t2. rewrite var_dead_andb in H.
    apply Bool.andb_true_iff in H as [H Hos].
    apply Bool.andb_true_iff in H as [H Hwd].
    apply Bool.andb_true_iff in H as [H Hex].
    apply Bool.andb_true_iff in H as [H Htbl].
    apply Bool.andb_true_iff in H as [H Hanp].
    apply Bool.andb_true_iff in H as [H Hapc].
    apply Bool.andb_true_iff in H as [H Htr].
    apply Bool.andb_true_iff in H as [Hpc Hh].
    unfold dbundle. cbn.
    f_equal. f_equal. f_equal. f_equal. f_equal. f_equal.
    - exact (wb_of_ocok xIn trans Htr t1 t2).
    - exact (wb_itableW xIn tbl Htbl t1 t2).
    - exact (wb_etable xIn exits Hex t1 t2).
    - exact (wb_opened xIn os Hos t1 t2).
    - exact (wb_of_ocok xIn apc Hapc t1 t2).
    - exact (wb_of_ocok xIn anp Hanp t1 t2).
    - exact (wb_of_ocok xIn wd Hwd t1 t2).
  Qed.

  (* §4bis's flagged bridges.  destruct the ACCESSIBILITY first: SubstList is a
     Fixpoint not a List.map (so List.map_ext does not apply), and cbn unfolds
     persist__term to persistent_subst (after which persist_subst no longer
     matches syntactically).  Case-splitting the Acc sidesteps both. *)
  Lemma zz_persist_itableW_subst {w1 w2 : World} (th : Acc w1 w2) (tbl : SInstrTableW w1) :
    persist_itableW th tbl
    = subst (T := fun Sg : LCtx => list (Term Sg ty_xlenbits * Term Sg ty_word * AnnotInstr))
        tbl (sub_acc th).
  Proof.
    unfold persist_itableW. cbn. destruct th; cbn.
    - induction tbl as [|[[t v] i] tbl' IH]; cbn; [reflexivity|].
      rewrite IH. now rewrite !subst_sub_id.
    - induction tbl as [|[[t v] i] tbl' IH]; cbn; [reflexivity|].
      now rewrite IH.
  Qed.

  Lemma zz_persist_etable_subst {w1 w2 : World} (th : Acc w1 w2) (exits : SExitTable w1) :
    persist_etable th exits
    = subst (T := fun Sg : LCtx => Term Sg ty_xlenbits) exits (sub_acc th).
  Proof.
    unfold persist_etable, persist__term. destruct th; cbn; now rewrite ?subst_sub_id.
  Qed.

  Lemma zz_persist_opened_subst {w1 w2 : World} (th : Acc w1 w2) (os : SOpened w1) :
    persist_opened th os = subst (T := OpenedC) os (sub_acc th).
  Proof.
    unfold persist_opened. cbn. destruct th; cbn.
    - induction os as [|[[[k s] t] p] os' IH]; cbn; [reflexivity|].
      rewrite IH. now rewrite !subst_sub_id.
    - induction os as [|[[[k s] t] p] os' IH]; cbn; [reflexivity|].
      now rewrite IH.
  Qed.

  (* CLOSURE at the value level: the bundle commutes with persisting, and the
     right-hand side is literally what drop_dead passes to its recursive call. *)
  Lemma dbundle_persist {Sg0 : LCtx} {w1 w2 : World} (om : Acc w1 w2)
      (trans : Sub Sg0 w1) (tbl : SInstrTableW w1) (exits : SExitTable w1)
      (os : SOpened w1)
      (apc anp : Term (wctx w1) ty_xlenbits) (wd : Term (wctx w1) ty_word) :
    persist (A := dcarrier Sg0) (dbundle trans tbl exits os apc anp wd) om
    = dbundle (persist (A := Sub Sg0) trans om) (persist_itableW om tbl)
        (persist_etable om exits) (persist_opened om os)
        (persist__term apc om) (persist__term anp om)
        (persist__term wd om).
  Proof.
    unfold dbundle, dcarrier.
    rewrite zz_persist_itableW_subst. rewrite zz_persist_etable_subst.
    rewrite zz_persist_opened_subst.
    unfold persist__term. destruct om; cbn; now rewrite ?subst_sub_id.
  Qed.

  (* ================================================================== *)
  (* rdrop_dead: the refinement of the drop chain.                       *)
  (*                                                                    *)
  (* Stated POINTWISE (`... iota -> ... iota`) per PLAN-dropk §10 -- the *)
  (* unary `⊢` will not parse after a binder here, and the probe has no  *)
  (* ModalNotations.  RProp/psafe need the LogicalSoundness. prefix.     *)
  (*                                                                    *)
  (* This is Phase 0's zz_dropk_step, generalised to the fuel-indexed    *)
  (* chain, with `Factors` as the SINGLE premise.                        *)
  (* ================================================================== *)
  Import logicalrelation logicalrelation.notations.

  (* find_dead hands back a bare sigT with no proof attached, so var_dead's
     verdict has to be recovered by an induction over the fold.  cbn [List.fold_right]
     and NOT plain cbn: plain cbn normalises the LVar alias to string, after which
     the destruct's equation no longer matches syntactically. *)
  Lemma find_dead_sound {Sg0 : LCtx} {w : World}
      (trans : Sub Sg0 w) (tbl : SInstrTableW w) (exits : SExitTable w)
      (os : SOpened w) (apc anp : Term (wctx w) ty_xlenbits) (wd : Term (wctx w) ty_word)
      (h : SHeap (wctx w)) (c : drop_candidate w) :
    find_dead trans tbl exits os apc anp wd h = Some c ->
    var_dead (projT1 (projT2 c)) trans tbl exits os apc anp wd h = true.
  Proof.
    unfold find_dead.
    generalize (all_ins (wctx w)) as l. intros l.
    revert c. induction l as [|p l' IH]; intros c; cbn [List.fold_right]; [discriminate|].
    destruct (List.fold_right _ None l') as [c'|] eqn:E.
    - exact (IH c).
    - destruct (var_dead (projT2 p) trans tbl exits os apc anp wd h) eqn:Ev; [|discriminate].
      destruct (ty.inhabit (type (projT1 p))) as [v|]; [|discriminate].
      intros Hc. inversion Hc. cbn. exact Ev.
  Qed.

  (* BOX TRANSPORT ACROSS THE DROP -- the real content of rdrop_dead's step case.
     Phase 0 CONSUMED the box at the drop; the fuel-indexed chain must instead
     HAND ONE DOWN, so the box has to survive the world hop.

     The move is Phase 0's zz_box_at_chosen composed with factors_witness_indep':
     instantiate the box at `acc_trans (acc_drop t_iota) om2` with the witness READ
     OFF iota (which makes the fibre inhabited by construction, so `assuming` does
     not go vacuous), then slide from that witness to the tree's fixed t0.  The
     slide is exactly what Factors + WitnessBlind buy. *)
  (* Factors' equation is POINTWISE (fully applied) rather than an equality of
     functions.  That is load-bearing, not stylistic: the composite obligation in
     factors_drop_cont compares the executor applied to two POINTWISE-equal
     continuations, and turning that into an equality of the continuations
     themselves is exactly funext.  Pointwise, CExt closes it instead.

     The cost is that factors_witness_indep' can no longer be used as a `rewrite`
     at a function position inside the relation.  This lemma pays it: the relation
     only ever uses its continuation APPLIED, so a pointwise equality suffices. *)
  Lemma rel_pointwise {w2 : World} (cPhi : unit -> SCHeap -> Prop)
      (f1 f2 : Unit w2 -> SHeap w2 -> 𝕊 w2) (iota2 : Valuation w2) :
    (forall v h, f1 v h = f2 v h) ->
    ℛ⟦RImpl RUnit (RImpl RHeap LogicalSoundness.RProp)⟧ cPhi f1 iota2 ->
    ℛ⟦RImpl RUnit (RImpl RHeap LogicalSoundness.RProp)⟧ cPhi f2 iota2.
  Proof.
    intros Hpt H. unfold RSat, RImpl in *. cbn in *.
    intros a v. specialize (H a v).
    rewrite wand_unfold in H |- *. intros Hav ch sh.
    specialize (H Hav ch sh).
    rewrite wand_unfold in H |- *. intros Hheap.
    specialize (H Hheap).
    unfold LogicalSoundness.RProp in *. cbn in *.
    rewrite wand_unfold in H |- *. intros Hsafe.
    apply H. now rewrite Hpt.
  Qed.

  Section BoxDrop.
    Context {A : LCtx -> Type} {SubstA : Subst A} {SubstLawsA : SubstLaws A}.

    Lemma factors_box_drop {w : World} {x : LVar} {σ : Ty}
        {xIn : (x∷σ ∈ w)%katamaran} {pc' : PathCondition (wctx w - x∷σ)}
        (Hpc : occurs_check xIn (wco w) = Some pc')
        (a : A (wctx w)) (Hbl : WitnessBlind xIn a)
        (cPhi : unit -> SCHeap -> Prop)
        (sPhi : forall w2 : World, Acc w w2 -> Unit w2 -> SHeap w2 -> 𝕊 w2)
        (Hfac : Factors a sPhi)
        (t0 : Term (wctx w - x∷σ) σ)
        (iota : Valuation w) (Hpci : instprop (wco w) iota) :
      ℛ⟦RBox (RImpl RUnit (RImpl RHeap LogicalSoundness.RProp))⟧ cPhi sPhi iota ->
      ℛ⟦RBox (RImpl RUnit (RImpl RHeap LogicalSoundness.RProp))⟧ cPhi
        (four sPhi (@acc_drop w x σ xIn pc' Hpc t0)) (inst (sub_shift xIn) iota).
    Proof.
      intros HB. unfold RSat, RBox in *. cbn in *.
      unfold unconditionally, assuming in *.
      intros w2 om2 iota2 Hfib Hpc2.
      specialize (HB w2 (acc_trans (@acc_drop w x σ xIn pc' Hpc
                                      (term_relval σ (env.lookup iota xIn))) om2) iota2).
      assert (HB' : ℛ⟦RImpl RUnit (RImpl RHeap LogicalSoundness.RProp)⟧ cPhi
                      (sPhi w2 (acc_trans (@acc_drop w x σ xIn pc' Hpc
                         (term_relval σ (env.lookup iota xIn))) om2)) iota2).
      { apply HB; [|exact Hpc2].
        (* the fibre over iota is inhabited BY CONSTRUCTION: the witness was read
           off iota, so sub_single puts back exactly what sub_shift removed. *)
        cbn. rewrite sub_acc_trans. rewrite inst_subst. rewrite Hfib.
        cbn [sub_acc]. apply inst_sub_single_shift. reflexivity. }
      unfold four.
      eapply rel_pointwise; [|exact HB'].
      intros v h.
      apply (factors_witness_indep' Hpc Hbl Hfac
               (term_relval σ (env.lookup iota xIn)) t0 om2).
    Qed.
  End BoxDrop.

```

### lines 1174-1520 (zz_wco_eq, wco_wdrop, zz_heap_transport, rdrop_leaf, rdrop_dead, factors_drop_cont, dcarrier5, dbundle5, dbundle6_eq, factors_pair_l, factors_drop_at_step, dcarrier3, dbundle3, dbundle5_eq, dbundle3_persist, factors_widen5, OmegaIndep, omega_indep_four, omega_indep_block, factors_consume_tail)

```coq

  (* Transport across the projection: path condition, dropped world's pc, heap. *)
  Lemma zz_wco_eq {w : World} {x σ} {xIn : (x∷σ ∈ w)%katamaran}
      {pc' : PathCondition (wctx w - x∷σ)}
      (Hoc : occurs_check xIn (wco w) = Some pc') :
    wco w = subst pc' (sub_shift xIn).
  Proof.
    pose proof (occurs_check_sound xIn (wco w)) as HH.
    unfold OccursCheckSoundPoint in HH. rewrite Hoc in HH. now inversion HH.
  Qed.

  (* `cbn [wco]`, NOT `cbn`: plain cbn normalises the LVar alias to string and
     then `rewrite Hoc` finds no subterm -- the same trap as find_dead_sound. *)
  Lemma wco_wdrop {w : World} {x σ} {xIn : (x∷σ ∈ w)%katamaran}
      {pc' : PathCondition (wctx w - x∷σ)}
      (Hoc : occurs_check xIn (wco w) = Some pc') :
    wco (@wdrop w x σ xIn) = pc'.
  Proof. unfold wdrop. cbn [wco]. now rewrite Hoc. Qed.

  Lemma zz_heap_transport {w : World} {x σ} {xIn : (x∷σ ∈ w)%katamaran}
      (sh : SHeap (wctx w)) (h' : SHeap (wctx w - x∷σ))
      (Hh : occurs_check xIn sh = Some h') (iota : Valuation w) :
    inst h' (inst (sub_shift xIn) iota) = inst sh iota.
  Proof.
    pose proof (occurs_check_sound (T := SHeap) xIn sh) as HH.
    unfold OccursCheckSoundPoint in HH. rewrite Hh in HH. inversion HH; subst.
    now rewrite inst_subst.
  Qed.

  (* THE LEAF.  Same content as rdrop_dead_base but stated at `sPhi w acc_refl tt sh`
     instead of `drop_dead 0 ...`, which matters: rdrop_dead reaches this leaf at
     FOUR places (fuel = 0, and the three degenerate branches of a step), and at
     three of them `trans`/`tbl`/`exits`/`apc`/`anp` are NOT determined by anything
     in the conclusion.  Going through rdrop_dead_base there leaves them as SHELVED
     evars and `Qed` fails with "the proof term is not complete" -- with no open goal
     shown.  Dropping the executor arguments from the leaf's statement removes the
     underdetermination at the source. *)
  Lemma rdrop_leaf {w : World}
      (cPhi : unit -> SCHeap -> Prop)
      (sPhi : forall w2 : World, Acc w w2 -> Unit w2 -> SHeap w2 -> 𝕊 w2)
      (ch : SCHeap) (sh : SHeap (wctx w))
      (iota : Valuation w) (Hpc : instprop (wco w) iota) :
    ℛ⟦RBox (RImpl RUnit (RImpl RHeap LogicalSoundness.RProp))⟧ cPhi sPhi iota ->
    ℛ⟦RHeap⟧ ch sh iota ->
    LogicalSoundness.psafe (sPhi w acc_refl tt sh) iota ->
    cPhi tt ch.
  Proof.
    intros H H0 H1. cbn in *.
    unfold RBox, RImpl in H. cbn in H.
    unfold unconditionally, assuming in H.
    specialize (H w acc_refl iota (inst_sub_id iota) Hpc).
    cbn in H, H1.
    specialize (H tt tt).
    rewrite wand_unfold in H.
    specialize (H eq_refl ch sh).
    rewrite wand_unfold in H.
    specialize (H H0).
    unfold LogicalSoundness.RProp in H. cbn in H.
    rewrite wand_unfold in H. apply H. exact H1.
  Qed.

  (* rdrop_dead: the same statement at arbitrary `fuel`, by induction, with
     `Factors` as the SINGLE premise.  This is Phase 0's zz_dropk_step generalised
     to the fuel-indexed chain.

     Four branches.  Three are leaves (fuel = 0; no dead variable found; the heap's
     own occurs-check fails) and go straight to rdrop_leaf.  The fourth is the drop:

       - option_convoy splits the convoy and hands back `e : occurs_check bIn (wco w)
         = Some v`, the equation acc_drop needs;
       - psafe of a dropk node IS `forgetting acc_forget`, so Hsafe arrives at the
         valuation `inst (sub_shift bIn) iota` -- exactly the IH's;
       - find_dead_sound + wb_bundle turn find_dead's verdict into WitnessBlind,
         which is what makes the box survive the hop (factors_box_drop);
       - factors_four + dbundle_persist re-establish Factors at the smaller world,
         and the carrier they produce is literally the tuple drop_dead already
         passes to its recursive call.  That is why drop_dead threads one. *)
  Lemma rdrop_dead {Sg0 : LCtx} (fuel : nat) : forall (w : World)
      (trans : Sub Sg0 w) (tbl : SInstrTableW w) (exits : SExitTable w)
      (os : SOpened w) (apc anp : Term (wctx w) ty_xlenbits) (wd : Term (wctx w) ty_word)
      (cPhi : unit -> SCHeap -> Prop)
      (sPhi : forall w2 : World, Acc w w2 -> Unit w2 -> SHeap w2 -> 𝕊 w2)
      (ch : SCHeap) (sh : SHeap (wctx w))
      (Hfac : Factors (dbundle trans tbl exits os apc anp wd) sPhi)
      (iota : Valuation w) (Hpc : instprop (wco w) iota),
      ℛ⟦RBox (RImpl RUnit (RImpl RHeap LogicalSoundness.RProp))⟧ cPhi sPhi iota ->
      ℛ⟦RHeap⟧ ch sh iota ->
      LogicalSoundness.psafe (drop_dead fuel trans tbl exits os apc anp wd sPhi sh) iota ->
      cPhi tt ch.
  Proof.
    induction fuel as [|n IH];
      intros w trans tbl exits os apc anp wd cPhi sPhi ch sh Hfac iota Hpc HB Hheap Hsafe.
    - exact (rdrop_leaf Hpc HB Hheap Hsafe).
    - cbn [drop_dead] in Hsafe.
      destruct (find_dead trans tbl exits os apc anp wd sh) as [c|] eqn:Ec;
        [|exact (rdrop_leaf Hpc HB Hheap Hsafe)].
      pose proof (find_dead_sound trans tbl exits os apc anp wd sh Ec) as Hdead.
      destruct c as [b [bIn t0]]. cbn [projT1 projT2] in Hsafe, Ec, Hdead.
      destruct (occurs_check bIn sh) as [h'|] eqn:Eh;
        [|exact (rdrop_leaf Hpc HB Hheap Hsafe)].
      revert Hsafe.
      (* %type: logicalrelation.notations overloads `->` as RImpl, so an unannotated
         motive is parsed in Rel scope and fails with "expected type Rel ?AT ?A". *)
      apply (option_convoy (P := fun s => (LogicalSoundness.psafe s iota -> cPhi tt ch)%type)).
      2: { intros _ Hsafe. exact (rdrop_leaf Hpc HB Hheap Hsafe). }
      intros v e Hsafe.
      cbn [LogicalSoundness.psafe] in Hsafe.
      unfold forgetting, acc_forget in Hsafe. cbn [sub_acc] in Hsafe.
      pose proof (wb_bundle bIn trans tbl exits os apc anp wd sh Hdead) as Hbl.
      refine (IH (@wdrop w (name b) (type b) bIn) _ _ _ _ _ _ _ cPhi
                (four sPhi (acc_drop e t0)) ch h' _ (inst (sub_shift bIn) iota) _ _ _ Hsafe).
      + rewrite <- dbundle_persist. exact (factors_four _ Hfac).
      + rewrite (wco_wdrop e).
        apply (instprop_subst (sub_shift bIn) iota v).
        (* NOT `rewrite <- (zz_wco_eq e)`: the goal's `sub_shift bIn` is indexed by
           `b`, the lemma's by `MkB (name b) (type b)` -- convertible, not syntactically
           equal.  Rewriting in a COPY of Hpc, where `wco w` matches on the nose, and
           closing by conversion sidesteps it. *)
        pose proof Hpc as Hp. rewrite (zz_wco_eq e) in Hp. exact Hp.
      + exact (factors_box_drop e Hbl Hfac t0 Hpc HB).
      + exact (eq_trans (zz_heap_transport sh Eh iota) Hheap).
  Qed.


  (* ================================================================== *)
  (* THE PROPAGATION -- what the whole PExt/CExt framework was built for. *)
  (*                                                                    *)
  (* From Factors for sexec_cfg_addr's AMBIENT continuation, derive Factors *)
  (* for the continuation drop_dead actually receives.  This is the step    *)
  (* that needed funext before the framework existed:                       *)
  (*                                                                        *)
  (*   SHeapSpec.bind m f Phi = m (fun w1 th1 a1 => f w1 th1 a1 (four Phi th1)) *)
  (*                                                                        *)
  (* so drop_dead's continuation is `step_after_drop ... (four Phi thd)`, and  *)
  (* the witness g must reproduce it from the persisted bundle alone.  The     *)
  (* persisted arguments match on the nose (dbundle_persist); the two          *)
  (* CONTINUATIONS are only POINTWISE equal, and cext_step_after_drop is what   *)
  (* turns that into the tree equality Factors asks for. *)
  (* ================================================================== *)
  Lemma factors_drop_cont {Sg0 : LCtx} {w : World} (n' : nat) (self : option (SelfCall Sg0)) (ai : AnnotInstr)
      (trans : Sub Sg0 w) (tbl : SInstrTableW w) (exits : SExitTable w)
      (os : SOpened w)
      (apc anp : Term (wctx w) ty_xlenbits) (wd : Term (wctx w) ty_word)
      (Phi : forall w2 : World, Acc w w2 -> STerm ty_xlenbits w2 -> SHeap w2 -> 𝕊 w2)
      (HPhi : Factors (dbundle trans tbl exits os apc anp wd) Phi) :
    Factors (dbundle trans tbl exits os apc anp wd)
      (fun w1 (om : Acc w w1) (_ : Unit w1) =>
         step_after_drop (@sexec_cfg_addr Sg0 n' self false) ai
           (persist (A := Sub Sg0) trans om) (persist_itableW om tbl)
           (persist_etable om exits) (persist_opened om os)
           (persist__term apc om) (persist__term anp om)
           (persist__term wd om) (four Phi om)).
  Proof.
    destruct HPhi as [g Hg].
    (* q1..q6 and NOT tr/tb/ex/pc/np/wd: `pc` is a RISC-V REGISTER constructor,
       so that pattern name is read as a Reg and the `exists` fails with
       "Found a constructor of inductive type Reg while a constructor of Term
       is expected". *)
    exists (fun w1 (bnd : dcarrier Sg0 (wctx w1)) (_ : Unit w1) =>
              let '(q1, q2, q3, q4, q5, q6, q7) := bnd in
              step_after_drop (@sexec_cfg_addr Sg0 n' self false) ai q1 q2 q3 q4 q5 q6 q7
                (fun w' om' => g w' (persist (A := dcarrier Sg0) bnd om'))).
    intros w2 om v h.
    rewrite dbundle_persist. cbn [dbundle].
    apply cext_step_after_drop.
    - intros. apply cext_sexec_cfg_addr.
    - intros w' th' a' h'. unfold four. rewrite Hg.
      f_equal. rewrite persist_trans. now rewrite dbundle_persist.
  Qed.


  (* ================================================================== *)
  (* CARRIER WEAKENING -- what lets rexec_cfg_addr carry a FIVE-component  *)
  (* premise while the drop needs six.                                     *)
  (*                                                                       *)
  (* At the top of sexec_cfg_addr there is no `wd` yet: it comes out of      *)
  (* lookup_instr, INSIDE the step.  So the premise threaded through the     *)
  (* fuel induction is over (trans, tbl, exits, apc, anp) and the sixth       *)
  (* column is added at the drop site.  That is sound because Factors is      *)
  (* MONOTONE in the carrier -- a bigger carrier gives g more to work with,   *)
  (* so it is the WEAKER condition. *)
  (* ================================================================== *)
  Definition dcarrier5 (Sg0 : LCtx) : LCtx -> Type :=
    fun Sg => (Sub Sg0 Sg *
               list (Term Sg ty_xlenbits * Term Sg ty_word * AnnotInstr) *
               Term Sg ty_xlenbits *
               OpenedC Sg *
               Term Sg ty_xlenbits *
               Term Sg ty_xlenbits)%type.

  Definition dbundle5 {Sg0 : LCtx} {w : World}
      (trans : Sub Sg0 w) (tbl : SInstrTableW w) (exits : SExitTable w)
      (os : SOpened w)
      (apc anp : Term (wctx w) ty_xlenbits) : dcarrier5 Sg0 (wctx w) :=
    (trans, tbl, exits, os, apc, anp).

  (* The six-tuple IS the five-tuple paired with wd, definitionally -- which is
     what makes factors_pair_l applicable without any repackaging. *)
  Lemma dbundle6_eq {Sg0 : LCtx} {w : World}
      (trans : Sub Sg0 w) (tbl : SInstrTableW w) (exits : SExitTable w)
      (os : SOpened w)
      (apc anp : Term (wctx w) ty_xlenbits) (wd : Term (wctx w) ty_word) :
    dbundle trans tbl exits os apc anp wd = (dbundle5 trans tbl exits os apc anp, wd).
  Proof. reflexivity. Qed.

  Lemma factors_pair_l {A B : LCtx -> Type}
      {SubstA : Subst A} {SubstLawsA : SubstLaws A}
      {SubstB : Subst B} {SubstLawsB : SubstLaws B}
      {V : TYPE} {w : World} (a : A (wctx w)) (b : B (wctx w))
      (sPhi : forall w2 : World, Acc w w2 -> V w2 -> SHeap w2 -> 𝕊 w2) :
    Factors a sPhi -> Factors (A := fun Sg => (A Sg * B Sg)%type) (a, b) sPhi.
  Proof.
    intros [g Hg]. exists (fun w2 p => g w2 (fst p)).
    intros w2 om v h. rewrite Hg. cbn. f_equal.
    (* `cbn` alone will NOT reduce (persist (a,b) om).1 -- persistent_subst
       matches on the accessibility, so it has to be destructed. *)
    destruct om; cbn; reflexivity.
  Qed.

  (* THE FORM rexec_cfg_addr WILL ACTUALLY USE at the drop's bind: from the
     five-component premise threaded through the fuel induction, produce exactly
     the six-component Factors that rdrop_dead consumes.

     factors_pair_l's A and B must be given EXPLICITLY -- the goal's carrier is
     `dcarrier Sg0`, not syntactically `fun Sg => (?A Sg * ?B Sg)`, so
     unification cannot invert it. *)
  Lemma factors_drop_at_step {Sg0 : LCtx} {w : World} (n' : nat) (self : option (SelfCall Sg0)) (ai : AnnotInstr)
      (trans : Sub Sg0 w) (tbl : SInstrTableW w) (exits : SExitTable w)
      (os : SOpened w)
      (apc anp : Term (wctx w) ty_xlenbits) (wd : Term (wctx w) ty_word)
      (Phi : forall w2 : World, Acc w w2 -> STerm ty_xlenbits w2 -> SHeap w2 -> 𝕊 w2)
      (HPhi : Factors (dbundle5 trans tbl exits os apc anp) Phi) :
    Factors (dbundle trans tbl exits os apc anp wd)
      (fun w1 (om : Acc w w1) (_ : Unit w1) =>
         step_after_drop (@sexec_cfg_addr Sg0 n' self false) ai
           (persist (A := Sub Sg0) trans om) (persist_itableW om tbl)
           (persist_etable om exits) (persist_opened om os)
           (persist__term apc om) (persist__term anp om)
           (persist__term wd om) (four Phi om)).
  Proof.
    apply factors_drop_cont.
    rewrite dbundle6_eq.
    apply (factors_pair_l (A := dcarrier5 Sg0) (B := fun Sg => Term Sg ty_word)).
    exact HPhi.
  Qed.

    Definition dcarrier3 (Sg0 : LCtx) : LCtx -> Type :=
      fun Sg => (Sub Sg0 Sg *
                 list (Term Sg ty_xlenbits * Term Sg ty_word * AnnotInstr) *
                 Term Sg ty_xlenbits)%type.

    Definition dbundle3 {Sg0 : LCtx} {w : World}
        (trans : Sub Sg0 w) (tbl : SInstrTableW w) (exits : SExitTable w)
        : dcarrier3 Sg0 (wctx w) := (trans, tbl, exits).

    Lemma dbundle5_eq {Sg0 : LCtx} {w : World}
        (trans : Sub Sg0 w) (tbl : SInstrTableW w) (exits : SExitTable w)
        (os : SOpened w)
        (apc anp : Term (wctx w) ty_xlenbits) :
      dbundle5 trans tbl exits os apc anp = (((dbundle3 trans tbl exits, os), apc), anp).
    Proof. reflexivity. Qed.

    Lemma dbundle3_persist {Sg0 : LCtx} {w1 w2 : World} (om : Acc w1 w2)
        (trans : Sub Sg0 w1) (tbl : SInstrTableW w1) (exits : SExitTable w1) :
      persist (A := dcarrier3 Sg0) (dbundle3 trans tbl exits) om
      = dbundle3 (persist (A := Sub Sg0) trans om) (persist_itableW om tbl)
          (persist_etable om exits).
    Proof.
      unfold dbundle3, dcarrier3.
      rewrite zz_persist_itableW_subst. rewrite zz_persist_etable_subst.
      destruct om; cbn; now rewrite ?subst_sub_id.
    Qed.

    Lemma factors_widen5 {Sg0 : LCtx} {w : World} {V : TYPE}
        (trans : Sub Sg0 w) (tbl : SInstrTableW w) (exits : SExitTable w)
        (os : SOpened w)
        (apc anp : Term (wctx w) ty_xlenbits)
        (Phi : forall w2 : World, Acc w w2 -> V w2 -> SHeap w2 -> 𝕊 w2) :
      Factors (dbundle3 trans tbl exits) Phi ->
      Factors (dbundle5 trans tbl exits os apc anp) Phi.
    Proof.
      (* os is NOT in the loop-carried premise (D6a): it enters only here. *)
      intros H. rewrite dbundle5_eq.
      apply (factors_pair_l
               (A := fun Sg => (dcarrier3 Sg0 Sg * OpenedC Sg * Term Sg ty_xlenbits)%type)
               (B := fun Sg => Term Sg ty_xlenbits)).
      apply (factors_pair_l (A := fun Sg => (dcarrier3 Sg0 Sg * OpenedC Sg)%type)
                            (B := fun Sg => Term Sg ty_xlenbits)).
      apply (factors_pair_l (A := dcarrier3 Sg0) (B := OpenedC)).
      exact H.
    Qed.

    (* ================================================================== *)
    (* OMEGA-INDEPENDENCE -- the premise the OUTER triple needs.           *)
    (*                                                                    *)
    (* PLAN-dropk.md §20 predicted four carriers threaded through five     *)
    (* binds.  It is less than that: the outer continuations only ever     *)
    (* need to be omega-INDEPENDENT, a property `four` preserves for free, *)
    (* and a carrier is needed at exactly ONE bind -- the executor's,      *)
    (* whose tail is `consume ens (persist delta1 (theta2 o theta3)).[..]`.*)
    (* ================================================================== *)
    Definition OmegaIndep {V : TYPE} {w : World}
        (sPhi : forall w2 : World, Acc w w2 -> V w2 -> SHeap w2 -> 𝕊 w2) : Prop :=
      exists g : forall w2 : World, V w2 -> SHeap w2 -> 𝕊 w2,
        forall (w2 : World) (om : Acc w w2) (v : V w2) (h : SHeap w2),
          sPhi w2 om v h = g w2 v h.

    Lemma omega_indep_four {V : TYPE} {w w1 : World} (om : Acc w w1)
        (sPhi : forall w2 : World, Acc w w2 -> V w2 -> SHeap w2 -> 𝕊 w2) :
      OmegaIndep sPhi -> OmegaIndep (four sPhi om).
    Proof. intros [g Hg]. exists g. intros w2 om2 v h. unfold four. apply Hg. Qed.

    (* SHeapSpec.run's constant continuation: what discharges the premise
       at the top of the chain, in rcfg_verification_condition. *)
    Lemma omega_indep_block {V : TYPE} {w : World} :
      OmegaIndep (fun (w1 : World) (_ : Acc w w1) (_ : V w1) (_ : SHeap w1) => SymProp.block).
    Proof. exists (fun w1 _ _ => SymProp.block). reflexivity. Qed.

    (* THE LINCHPIN.  The executor call site's own continuation Factors,
       given only omega-independence of the triple's ambient one.
       `consume` is applied to `four sPhi om`, which MENTIONS om, so no
       carrier can see it syntactically -- that is §16's funext wall in
       miniature.  CExt closes it pointwise: consume respects
       pointwise-equal continuations. *)
    Lemma factors_consume_tail {Sg0 : LCtx} {w1 w : World}
        (ens : Assertion (Sg0 ▻ "an"∷ty_xlenbits))
        (th : Acc w1 w) (d1 : Sub Sg0 w1)
        (tbl : SInstrTableW w) (exits : SExitTable w)
        (sPhi : forall w2 : World, Acc w w2 -> Unit w2 -> SHeap w2 -> 𝕊 w2)
        (Hoi : OmegaIndep sPhi) :
      Factors (dbundle3 (persist d1 th) tbl exits)
        (fun (w3 : World) (om : Acc w w3) (na : Term w3 ty_xlenbits) (h3 : SHeap w3) =>
           SHeapSpec.consume ens (persist d1 (acc_trans th om)).["an"∷ty_xlenbits ↦ na]
             (four sPhi om) h3).
    Proof.
      destruct Hoi as [g2 Hg2].
      exists (fun (w3 : World) (bnd : dcarrier3 Sg0 w3) (na : Term w3 ty_xlenbits) (h3 : SHeap w3) =>
                SHeapSpec.consume ens (fst (fst bnd)).["an"∷ty_xlenbits ↦ na]
                  (fun (w4 : World) (_ : Acc w3 w4) (v : Unit w4) (h : SHeap w4) => g2 w4 v h) h3).
      intros w3 om na h3.
      rewrite persist_trans.
      rewrite dbundle3_persist.
      cbn [dbundle3 fst].
      apply SHeapSpec.cext_consume.
      intros w4 th4 v h. unfold four. apply Hg2.
    Qed.

```

### lines 1584-1602 (rdrop_dead_iris)

```coq
    (* rdrop_dead is stated POINTWISE at a valuation; this lifts it to an Iris
       entailment so it can be iApply'd.  Phase 0's idiom (zz_dropk_step):
       `constructor. intros iota Hpc _. rewrite !wand_unfold.` *)
    Lemma rdrop_dead_iris {Sg0 : LCtx} (fuel : nat) {w : World}
        (trans : Sub Sg0 w) (tbl : SInstrTableW w) (exits : SExitTable w)
        (os : SOpened w) (apc anp : Term w ty_xlenbits) (wd : Term w ty_word)
        (cPhi : unit -> SCHeap -> Prop)
        (sPhi : forall w2 : World, Acc w w2 -> Unit w2 -> SHeap w2 -> 𝕊 w2)
        (ch : SCHeap) (sh : SHeap w)
        (Hfac : Factors (dbundle trans tbl exits os apc anp wd) sPhi) :
      ℛ⟦□ᵣ (RUnit -> RHeap -> LogicalSoundness.RProp)⟧ cPhi sPhi -∗
      ℛ⟦RHeap⟧ ch sh -∗
      ℛ⟦LogicalSoundness.RProp⟧ (cPhi tt ch)
         (drop_dead fuel trans tbl exits os apc anp wd sPhi sh).
    Proof.
      constructor. intros iota Hpc _.
      rewrite !wand_unfold. intros HB Hheap Hsafe.
      exact (rdrop_dead fuel Hfac Hpc HB Hheap Hsafe).
    Qed.
```

### lines 1604-2036 (old versions, reproved with rsolve: rexF0, rexFS, rexec_cfg_addr)

```coq
    Lemma rexF0 (instrs : gmap (bv xlenbits) AnnotInstr)
        (words : bv xlenbits -> bv word) (cexit : RelVal ty_xlenbits)
        {Σ0 : LCtx} :
      forall (self : option (SelfCall Σ0)) (ι0 : Valuation Σ0) (first : bool) (w : World) (trans : Sub Σ0 w)
        (tbl : SInstrTableW w) (exits : SExitTable w) (os : SOpened w),
      (itable_relW instrs words tbl ∗ etable_rel cexit exits ∗
        ℛ⟦RInst (Sub Σ0) (Valuation Σ0)⟧ ι0 trans ⊢
       ∀ a ta, ℛ⟦RVal ty_xlenbits⟧ a ta -∗
       ∀ na tna, ℛ⟦RVal ty_xlenbits⟧ na tna -∗
       ∀ cΦ sΦ, ⌜Factors (dbundle3 trans tbl exits) sΦ⌝ -∗
         ℛ⟦□ᵣ (RVal ty_xlenbits -> RHeap -> LogicalSoundness.RProp)⟧ cΦ sΦ -∗
       ∀ ch sh, ℛ⟦RHeap⟧ ch sh -∗
         ℛ⟦LogicalSoundness.RProp⟧
            (cexec_cfg_addr instrs words cexit 0 (cself_of self ι0) first a na cΦ ch)
            (sexec_cfg_addr 0 self first trans tbl exits os ta tna sΦ sh))%I.
    Proof.
      intros self ι0 first w trans tbl exits os.
      iIntros "#(Hi & He & Htr)".
      iIntros (a ta) "#Ha". iIntros (na tna) "#Hna".
      iIntros (cΦ sΦ) "%Hfac". iIntros "#rΦ". iIntros (ch sh) "#rh".
      cbn [sexec_cfg_addr cexec_cfg_addr].
      unfold LogicalSoundness.RProp; cbn.
      iIntros "%HF". destruct HF.
    Qed.

    Lemma rexFS (instrs : gmap (bv xlenbits) AnnotInstr)
        (words : bv xlenbits -> bv word) (cexit : RelVal ty_xlenbits)
        {Σ0 : LCtx} (n' : nat) (self : option (SelfCall Σ0)) (ι0 : Valuation Σ0) (first : bool)
        (* the IH at every `first`: both branches recurse at `false` *)
        (IH : forall (first' : bool) (w : World) (trans : Sub Σ0 w)
                (tbl : SInstrTableW w) (exits : SExitTable w) (os : SOpened w),
           (itable_relW instrs words tbl ∗ etable_rel cexit exits ∗
        ℛ⟦RInst (Sub Σ0) (Valuation Σ0)⟧ ι0 trans ⊢
            ∀ a ta, ℛ⟦RVal ty_xlenbits⟧ a ta -∗
            ∀ na tna, ℛ⟦RVal ty_xlenbits⟧ na tna -∗
            ∀ cΦ sΦ, ⌜Factors (dbundle3 trans tbl exits) sΦ⌝ -∗
              ℛ⟦□ᵣ (RVal ty_xlenbits -> RHeap -> LogicalSoundness.RProp)⟧ cΦ sΦ -∗
            ∀ ch sh, ℛ⟦RHeap⟧ ch sh -∗
              ℛ⟦LogicalSoundness.RProp⟧
                 (cexec_cfg_addr instrs words cexit n' (cself_of self ι0) first' a na cΦ ch)
                 (sexec_cfg_addr n' self first' trans tbl exits os ta tna sΦ sh))%I) :
      forall (w : World) (trans : Sub Σ0 w)
        (tbl : SInstrTableW w) (exits : SExitTable w) (os : SOpened w),
      (itable_relW instrs words tbl ∗ etable_rel cexit exits ∗
        ℛ⟦RInst (Sub Σ0) (Valuation Σ0)⟧ ι0 trans ⊢
       ∀ a ta, ℛ⟦RVal ty_xlenbits⟧ a ta -∗
       ∀ na tna, ℛ⟦RVal ty_xlenbits⟧ na tna -∗
       ∀ cΦ sΦ, ⌜Factors (dbundle3 trans tbl exits) sΦ⌝ -∗
         ℛ⟦□ᵣ (RVal ty_xlenbits -> RHeap -> LogicalSoundness.RProp)⟧ cΦ sΦ -∗
       ∀ ch sh, ℛ⟦RHeap⟧ ch sh -∗
         ℛ⟦LogicalSoundness.RProp⟧
            (cexec_cfg_addr instrs words cexit (S n') (cself_of self ι0) first a na cΦ ch)
            (sexec_cfg_addr (S n') self first trans tbl exits os ta tna sΦ sh))%I.
    Proof.
      intros w trans tbl exits os.
      iIntros "#(Hi & He & Htr)".
      iIntros (a ta) "#Ha". iIntros (na tna) "#Hna".
      iIntros (cΦ sΦ) "%Hfac". iIntros "#rΦ". iIntros (ch sh) "#rh".
      cbn [sexec_cfg_addr cexec_cfg_addr].
      (* sexec_cfg_addr has NO angelic_binary any more
         (Verifier.v, 2026-09-07): it stops iff `negb first && is_exit`, so the
         symbolic side is always a SINGLE branch while cexec_cfg_addr still
         produces a disjunction -- hence rprop_left / rprop_right below instead
         of rprop_or.  When the guard holds the lookup result is irrelevant, so
         the old exit-hit/exit-miss pair MERGES, and that deletes the old case 1,
         which was a verbatim 58-line copy of the core case glued on by
         rprop_or.  Since PLAN-arrv-auto D5 a self-call case sits between:
         1 = stop, 2 = self-call, 3 = block, 4 = core instruction,
         5 = lookup-miss. *)
      destruct (andb (negb first) (is_exit exits ta)) eqn:Hcol.
      2: destruct (if andb (negb first) (is_head tbl ta) then self else None)
           as [sc|] eqn:Hsc.
      3: destruct (lookup_instr tbl ta) as [[wd ai]|] eqn:Hlk.
      3: destruct (ai_block ai) as [blk|] eqn:Hblk.

      (* ---- 5: no-exit / no-self / lookup-miss.  The symbolic side is a
         bare error now (no angelic wrapper), so psafe is outright False. *)
      5: { unfold LogicalSoundness.RProp; cbn;
           iIntros "%HF"; destruct HF. }

      (* ---- 3: no-exit / lookup-hit / NO block.  THE CORE -- this is the   *)
      (* branch that actually contains the drop.  Driven to the frontier below.*)
      4: { iDestruct (lookup_instr_sound_repₚ instrs words _ _ a Hlk with "[$Hi $Ha]")
             as (v) "[%Hfact #Hx]".
           destruct Hfact as (-> & Hm).
           (* `rewrite Hblk` is REQUIRED and is new with the payload hook: the
              symbolic side was already reduced by the destruct, but `rewrite
              Hm` re-introduces `ai` on the CONCRETE side, so its
              `match ai_block ai` is still blocked.  Without it the very next
              rewrite fails with "LHS of cgc_binds_heap does not match". *)
           rewrite RVToOption_sync. rewrite Hm. rewrite Hblk.
           (* Only the CONCRETE angelic_binary is left to unfold -- the
              symbolic side no longer has one -- and we take its RIGHT disjunct.
              Note this needs NOTHING about `cexit v`: `is_exit = false` does
              not imply `cexit v = false` (is_exit_sound runs the other way),
              so the concrete exit branch may well be `pure`; rprop_right
              ignores it. *)
           unfold CHeapSpec.angelic_binary.
           iApply rprop_right. iApply rprop_right.
           (* Eliminate both chunk_gc binds and the concrete drop bind.  After
              this the goal is EXACTLY rdrop_dead_iris's shape. *)
           rewrite cgc_binds_heap cdrop_binds gc_binds_heap.
           unfold T; cbv beta.
           unfold SHeapSpec.bind at 1.
           rewrite (persist_itableW_refl tbl) (persist_etable_refl exits).
           (* `persist x acc_refl` needs NO rewrite -- persistent_subst matches on
              the accessibility, so acc_refl reduces definitionally.  Only the
              bespoke table persists need their _refl lemmas. *)
           match goal with |- context [ ?C cΦ (cgc_heap ch) ] => set (crest := C) end.
           unshelve iApply (rdrop_dead_iris drop_fuel (fun _ ch' => crest cΦ ch')
                              (cgc_heap ch) (gc_heap sh) _).
           - (* Factors for the drop's own continuation: widen the loop-carried
                3-carrier to the 5-carrier the drop wants, then hand it over. *)
             apply factors_drop_at_step. apply factors_widen5. exact Hfac.
           - (* THE CONTINUATION BOX -- the frontier.  `iModIntro` introduces
                `assuming`, so the box opens cleanly and everything in context
                lands under `forgetting θ1`. *)
             iIntros (w1 θ1). iModIntro. iIntros (u tu) "_".
             iIntros (ch' sh') "#rh'".
             unfold step_after_drop.
             iClear "rh".
             (* ---- THE BOX-LOCKSTEP RULE, and it is the whole trick here. ----
                The goal's continuation grows a `four` tower, one layer per bind:
                  four (four (four (four sΦ θ1) θ0) θ2) θ3
                while the IPM context ACCUMULATES the accessibility the other
                way -- `into_assuming_forgetting` merges each intro into a single
                left-nested forgetting (((θ1∘θ0)∘θ2)∘θ3).  Those two are equal
                only up to associativity of acc_trans, which is NOT definitional
                and has no lemma (Acc carries an entailment PROOF, so proving it
                would need proof irrelevance).
                Fix: convert the box with `forgetting_unconditionally` AFTER EVERY
                intro, so it grows its own `four` layer in step with the goal and
                the two never have to be reconciled.  Do NOT batch the intros and
                convert once at the end -- that is exactly the shape that cannot
                be closed.  (forgetting_unconditionally_drastic, which the old
                rexec_cfg_addr used, is the WRONG tool here: it lands the relation
                at ONE world instead of rebuilding the box.) *)
             iPoseProof (forgetting_unconditionally with "rΦ") as "rQ1".
             iClear "rΦ".
             (* `unfold crest` is REQUIRED before any of this: rsolve and the
                pointwise binds both need to SEE the concrete side's bind chain,
                and `set` had hidden it behind a local definition. *)
             unfold crest.
             (* ---- ghosts-before.  Note this is NOT rsolve.  rsolve dispatches
                a bind through the generic refine_bind, whose box obligation
                UNIVERSALLY QUANTIFIES the symbolic continuation -- and with the
                drop inside sexec_cfg_addr that goal is FALSE.  Unfolding the two
                binds by hand and applying the component's own RHeapSpec
                refinement keeps sΦ concrete, which is what lets factors_four
                re-establish Factors at the recursive call. *)
             unfold CHeapSpec.bind at 1, SHeapSpec.bind at 1.
             (* D6a: the before-step is ghosts THEN auto-open, one bind on
                each side (cexec_before / sexec_before), so the box lockstep
                is unchanged; its result is the opened-cells list os1. *)
             iApply (rexec_before ai _).
             2: iApply "rh'".
             iIntros (w0 θ0). iModIntro. iIntros (u0 os1) "_".
             iIntros (ch0 sh0) "#rh0".
             iPoseProof (forgetting_unconditionally with "rQ1") as "rQ2".
             iClear "rQ1".
             (* ---- the instruction.  Its three RVal arguments come out as
                persist towers; refine_inst_persist needs them collapsed to a
                SINGLE persist first, hence the `<- persist_trans`.  The innermost
                `persist _ acc_refl` needs no lemma -- persistent_subst matches on
                the accessibility, so it reduces definitionally (checked). *)
             unfold CHeapSpec.bind at 1, SHeapSpec.bind at 1.
             iApply (rexec_instruction (ai_instr ai)).
             1: (rewrite <- (persist_trans (A := STerm ty_xlenbits));
                 iApply (refine_inst_persist with "Ha")).
             1: (rewrite <- (persist_trans (A := STerm ty_xlenbits));
                 iApply (refine_inst_persist with "Hna")).
             1: (rewrite <- (persist_trans (A := STerm ty_word));
                 iApply (refine_inst_persist with "Hx")).
             2: iApply "rh0".
             iIntros (w2 θ2). iModIntro. iIntros (apc' tapc') "#Hapc".
             iIntros (ch2 sh2) "#rh2".
             iPoseProof (forgetting_unconditionally with "rQ2") as "rQ3".
             iClear "rQ2".
             (* ---- ghosts-after *)
             unfold CHeapSpec.bind at 1, SHeapSpec.bind at 1.
             iApply (rexec_ghosts (ai_ghost_after ai)).
             2: iApply "rh2".
             iIntros (w3 θ3). iModIntro. iIntros (u3 tu3) "_".
             iIntros (ch3 sh3) "#rh3".
             iPoseProof (forgetting_unconditionally with "rQ3") as "rQ4".
             iClear "rQ3".
             (* ---- THE RECURSIVE CALL.  Re-establish Factors by walking the
                SAME four layers the goal walked -- one factors_four per bind, in
                the same order -- so F4's continuation is syntactically the goal's
                tower.  Applying factors_four once at the composed accessibility
                would give `four sΦ Θ` instead, and hit the same associativity
                wall as the box. *)
             pose proof (factors_four θ1 Hfac) as F1.
             pose proof (factors_four θ0 F1) as F2.
             pose proof (factors_four θ2 F2) as F3.
             pose proof (factors_four θ3 F3) as F4.
             rewrite !dbundle3_persist in F4.
             clear F1 F2 F3.
             (* Normalise the three loop-carried arguments to F4's FULLY-EXPANDED
                persist form (one layer per hop).  Mind the two orientations:
                persist_itableW_trans/persist_etable_trans are stated
                nested = collapsed, so `<-` expands; persist_trans is stated
                collapsed = nested, so it expands FORWARDS.  Getting persist_trans
                backwards collapses `trans` to an acc_trans chain that then cannot
                match F4. *)
             rewrite forgetting_itable_relW. rewrite forgetting_etable_rel.
             iPoseProof (refine_inst_persist (AT := Sub Σ0) with "Htr") as "Htr1".
             rewrite <- !persist_itableW_trans. rewrite <- !persist_etable_trans.
             rewrite !(persist_trans (A := Sub Σ0)).
             (* The IH is a PLAIN COQ hypothesis applied directly -- `w` is
                generalised in the statement and this is a plain `induction fuel`,
                so there is no boxed IH and no forgetting_unconditionally_drastic. *)
             iApply (IH false _ _ _ _ _ with "[$Hi $He $Htr1]").
             1: iApply (refine_inst_persist with "Hapc").
             1: iApply (refine_inst_persist with "Hapc").
             1: (iPureIntro; exact F4).
             1: iApply "rQ4".
             1: iApply "rh3".
           - (* the heap argument of rdrop_dead_iris: the drop runs on the
                POST-GC heap on both sides, which is exactly refine_gc_heap. *)
             iApply (refine_gc_heap with "rh"). }

      (* ---- 2: no-exit / BLOCK-HIT.  The block replaces whatever
         instructions live at this address by its contract: consume the
         precondition, produce the postcondition, resume at entry + off.

         Structurally this is the instruction case with everything hard
         removed -- ONE executor-level bind instead of four, and no drop, so
         no rdrop_dead_iris, no Factors widening, and a single factors_four.
         The whole step is rexec_block.

         Note the concrete side needs BOTH `rprop_right` (past the exit
         disjunct) and `rprop_left` (into the block disjunct of the inner
         angelic_binary), and that `is_exit = false` tells us nothing about
         `cexit v` -- is_exit_sound runs the other way -- so the exit
         disjunct may well be `pure`; rprop_right ignores it either way. *)
      3: { (* v and `instrs !! v = Some ai` come from the SAME lookup the
              instruction case uses -- the block rides in `ai`, so no second
              faithfulness lemma is needed.  `rewrite Hblk` then fixes the
              concrete side's payload match; it is RIGID on both sides, so
              only ONE rprop_right (past the exit disjunct) is needed and no
              rprop_left. *)
           iDestruct (lookup_instr_sound_repₚ instrs words _ _ a Hlk with "[$Hi $Ha]")
             as (v) "[%Hfact #Hx]".
           destruct Hfact as (-> & Hm).
           rewrite RVToOption_sync. rewrite Hm. rewrite Hblk.
           unfold CHeapSpec.angelic_binary.
           iApply rprop_right. iApply rprop_right.
           unfold CHeapSpec.bind at 1, SHeapSpec.bind at 1.
           iApply (rexec_block_chk instrs words blk v tbl ta with "Hi Ha").
           2: iApply "rh".
           iIntros (w1 θ1). iModIntro. iIntros (apc' tapc') "#Hapc".
           iIntros (ch1 sh1) "#rh1".
           iPoseProof (forgetting_unconditionally with "rΦ") as "rQ1".
           iClear "rΦ".
           (* ---- the demonic nextpc.  A block consumes no epilogue, so the
              resumed nextpc is quantified rather than read off the heap
              (Verifier.v); that is one more bind to pair here, and it is what
              keeps blocksSound at `∃ x, nextpc ↦ x` rather than demanding
              nextpc = pc.  QUALIFIED: a bare `refine_demonic` resolves to
              PureSpec's and fails with an RPureSpec goal. *)
           unfold CHeapSpec.bind at 1, SHeapSpec.bind at 1.
           iApply HeapSpec.refine_demonic.
           2: iApply "rh1".
           iIntros (w2 θ2). iModIntro. iIntros (np' tnp') "#Hnp".
           iIntros (ch2 sh2) "#rh2".
           iPoseProof (forgetting_unconditionally with "rQ1") as "rQ2".
           iClear "rQ1".
           (* TWO hops, so the same expand-then-match dance as the instruction
              case, just shorter.  Mind the orientations: persist_*_trans are
              stated nested = collapsed so `<-` EXPANDS, while persist_trans is
              stated collapsed = nested and expands FORWARDS. *)
           pose proof (factors_four θ1 Hfac) as F1.
           pose proof (factors_four θ2 F1) as F2.
           rewrite !dbundle3_persist in F2.
           clear F1.
           rewrite forgetting_itable_relW. rewrite forgetting_etable_rel.
           iPoseProof (refine_inst_persist (AT := Sub Σ0) with "Htr") as "Htr1".
           rewrite <- !persist_itableW_trans. rewrite <- !persist_etable_trans.
           rewrite !(persist_trans (A := Sub Σ0)).
           iApply (IH false _ _ _ _ _ with "[$Hi $He $Htr1]").
           1: iApply (refine_inst_persist with "Hapc").
           1: iApply "Hnp".
           1: (iPureIntro; exact F2).
           1: iApply "rQ2".
           1: iApply "rh2". }

      (* ---- 2: THE SELF-CALL (PLAN-arrv-auto D5).  A non-entry arrival at
         the loop head with `self` set: the symbolic side fires the loop's own
         block at the PINNED fixed parameters `subst (sc_fix sc) trans`, the
         concrete side (cself_of) at `inst (sc_fix sc) ι0` -- related by
         refine_inst_subst from "Htr", which is what the ι0/trans premise is
         for.  That the pc is a SyncVal comes from the head being the table's
         first key, i.e. a lookup hit.  Concretely this is the MIDDLE
         disjunct: rprop_right past the exit, rprop_left into the self arm.
         After the block it is the block case verbatim (demonic nextpc, two
         hops, IH). *)
      2: { destruct (andb (negb first) (is_head tbl ta)) eqn:Hhd; [|discriminate].
           subst self.
           apply andb_prop in Hhd as [Hfirst Hhd].
           apply negb_true_iff in Hfirst; subst first.
           destruct (is_head_lookup tbl ta Hhd) as [[x i] Hlk'].
           iDestruct (lookup_instr_sound_repₚ instrs words _ _ a Hlk' with "[$Hi $Ha]")
             as (v) "[%Hfact _]".
           destruct Hfact as [-> _].
           rewrite RVToOption_sync. cbn [cself_of option_map].
           unfold CHeapSpec.angelic_binary.
           iApply rprop_right. iApply rprop_left.
           cbn beta iota.
           unfold CHeapSpec.bind at 1, SHeapSpec.bind at 1.
           iApply (rexec_block_at (sc_blk sc) (inst (sc_fix sc) ι0) v
                     nil (subst (sc_fix sc) trans) ta with "[] Ha").
           { iApply (refine_inst_subst (T := Sub (blk_fixed (sc_blk sc))) (sc_fix sc)).
             iApply "Htr". }
           2: iApply "rh".
           iIntros (w1 θ1). iModIntro. iIntros (apc' tapc') "#Hapc".
           iIntros (ch1 sh1) "#rh1".
           iPoseProof (forgetting_unconditionally with "rΦ") as "rQ1".
           iClear "rΦ".
           unfold CHeapSpec.bind at 1, SHeapSpec.bind at 1.
           iApply HeapSpec.refine_demonic.
           2: iApply "rh1".
           iIntros (w2 θ2). iModIntro. iIntros (np' tnp') "#Hnp".
           iIntros (ch2 sh2) "#rh2".
           iPoseProof (forgetting_unconditionally with "rQ1") as "rQ2".
           iClear "rQ1".
           pose proof (factors_four θ1 Hfac) as F1.
           pose proof (factors_four θ2 F1) as F2.
           rewrite !dbundle3_persist in F2.
           clear F1.
           rewrite forgetting_itable_relW. rewrite forgetting_etable_rel.
           iPoseProof (refine_inst_persist (AT := Sub Σ0) with "Htr") as "Htr1".
           rewrite <- !persist_itableW_trans. rewrite <- !persist_etable_trans.
           rewrite !(persist_trans (A := Sub Σ0)).
           iApply (IH false _ _ _ _ _ with "[$Hi $He $Htr1]").
           1: iApply (refine_inst_persist with "Hapc").
           1: iApply "Hnp".
           1: (iPureIntro; exact F2).
           1: iApply "rQ2".
           1: iApply "rh2". }

      (* ---- 1: STOP (non-entry arrival at a declared exit).  The symbolic side
         is `pure ta` outright, so this single case replaces the old exit-hit and
         exit-miss pair -- `lookup_instr` is never consulted.  is_exit_sound_repₚ supplies `a = cexit = SyncVal v`,
         which is exactly what makes the CONCRETE exit disjunct `pure` rather
         than `error`, so rprop_left applies.  The tail is the old case 1's
         first bullet verbatim: both `pure`s bind at acc_refl, so unfolding T
         collapses the world bookkeeping and what is left is the continuation
         applied at acc_refl -- i.e. unconditionally_T. *)
      apply andb_prop in Hcol as [Hfirst Hex].
      apply negb_true_iff in Hfirst; subst first.
      iPoseProof (is_exit_sound_repₚ cexit _ _ _ Hex with "[$He $Ha]")
        as "%Hfact".
      destruct Hfact as (v & -> & Hcond).
      rewrite RVToOption_sync.
      rewrite (proj2 (exit_hit_spec cexit v) Hcond). cbn [negb andb].
      unfold CHeapSpec.angelic_binary.
      iApply rprop_left.
      (* D6a: a LOOP VC (self = Some) folds its opened cells back first
         (auto_close / cauto_close); an ordinary VC stops outright. *)
      destruct self as [sc|]; cbn [cself_of option_map cauto_close].
      - unfold CHeapSpec.bind at 1, SHeapSpec.bind at 1.
        iApply (rauto_close os).
        2: iApply "rh".
        iIntros (w1 θ1). iModIntro. iIntros (u tu) "_".
        iIntros (ch1 sh1) "#rh1".
        iPoseProof (forgetting_unconditionally with "rΦ") as "rQ1".
        iClear "rΦ".
        unfold CHeapSpec.pure, SHeapSpec.pure, T; cbv beta.
        iPoseProof (unconditionally_T with "rQ1") as "rQ0".
        iApply ("rQ0" with "[] rh1").
        iApply (refine_inst_persist with "Ha").
      - unfold CHeapSpec.bind, CHeapSpec.pure, SHeapSpec.pure, T; cbv beta.
        iPoseProof (unconditionally_T with "rΦ") as "rΦ0".
        iDestruct ("rΦ0" $! (SyncVal v) ta with "Ha") as "rΦ1".
        iApply ("rΦ1" $! ch sh with "rh").
    Qed.

    (* rexec_cfg_addr: refinement of the gmap concrete executor by the  *)
    (* term-table symbolic executor, under table faithfulness.           *)
    (*                                                                    *)
    (* STATEMENT CHANGED 2026-08-31 (the dropk integration): the folded     *)
    (* `ℛ⟦RVal -> RVal -> RHeapSpec (RVal ty_xlenbits)⟧` form is GONE.       *)
    (* `RHeapSpec RA = □ᵣ(RA -> RHeap -> ℙ) -> RHeap -> ℙ` quantifies its     *)
    (* continuation UNIVERSALLY, and the drop inside sexec_cfg_addr's own    *)
    (* recursion is only sound for a continuation that FACTORS through        *)
    (* persisting trans/tbl/exits (see the Factors framework above) -- an      *)
    (* arbitrary continuation genuinely can violate this, so the premise has   *)
    (* to be an explicit hypothesis, inserted before the box.  Unfolding        *)
    (* RHeapSpec here is otherwise purely mechanical.                           *)
    (*                                                                    *)
    (* Proved by `induction fuel` with `w`/`trans`/`tbl`/`exits` GENERALISED  *)
    (* first -- that is what gives a strong enough IH, so unlike the OLD       *)
    (* proof there is no boxed IH / iInduction / forgetting_unconditionally_  *)
    (* drastic anywhere here.  rexF0/rexFS carry the actual case analysis;     *)
    (* this lemma is three lines.                                             *)
    (*                                                                    *)
    (* `trans` (the accumulated translation) is threaded on the SYMBOLIC side
       only and carries NO relational premise: the concrete executor has no
       logical variables, so there is nothing for it to be related to.  It is a
       fixed argument like tbl/exits, present so the dead-variable drop can
       occurs-check it (PLAN-dropk.md §4bis / Verifier.v's comment on
       sexec_cfg_addr).  cexec_cfg_addr is therefore UNCHANGED. *)
    Lemma rexec_cfg_addr (instrs : gmap (bv xlenbits) AnnotInstr)
        (words : bv xlenbits -> bv word) (cexit : RelVal ty_xlenbits)
        (* `{w : World}` must be ANNOTATED: `trans : Sub Σ0 w` now precedes the
           table arguments, and `Sub` takes an LCtx, so leaving `w` to be
           inferred elaborates it as an LCtx and `SInstrTableW w` then fails. *)
        (fuel : nat) {Σ0 : LCtx} (self : option (SelfCall Σ0)) (ι0 : Valuation Σ0)
        (first : bool) {w : World} (trans : Sub Σ0 w)
        (tbl : SInstrTableW w) (exits : SExitTable w) (os : SOpened w) :
      (itable_relW instrs words tbl ∗ etable_rel cexit exits ∗
        ℛ⟦RInst (Sub Σ0) (Valuation Σ0)⟧ ι0 trans ⊢
       ∀ a ta, ℛ⟦RVal ty_xlenbits⟧ a ta -∗
       ∀ na tna, ℛ⟦RVal ty_xlenbits⟧ na tna -∗
       ∀ cΦ sΦ, ⌜Factors (dbundle3 trans tbl exits) sΦ⌝ -∗
         ℛ⟦□ᵣ (RVal ty_xlenbits -> RHeap -> LogicalSoundness.RProp)⟧ cΦ sΦ -∗
       ∀ ch sh, ℛ⟦RHeap⟧ ch sh -∗
         ℛ⟦LogicalSoundness.RProp⟧
            (cexec_cfg_addr instrs words cexit fuel (cself_of self ι0) first a na cΦ ch)
            (sexec_cfg_addr fuel self first trans tbl exits os ta tna sΦ sh))%I.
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
        apply (@rexFS instrs words cexit Σ0 n' self ι0 first IH).
    Qed.
```

### lines 2112-2197 (rbind_at, guard_reduce, rprop_guard, rconsume_at, refine_four5)

```coq
    (* ================================================================== *)
    (* APPLIED-LEVEL PAIRING.  rexec_triple_addr below carries a premise   *)
    (* about its OWN continuation (OmegaIndep), and HeapSpec.refine_bind   *)
    (* destroys that link -- it states its m-premise for ALL continuations *)
    (* while SHeapSpec.bind only ever USES one.  So the five binds are     *)
    (* paired one level down, at RProp, where the continuation stays       *)
    (* concrete.  This is the `cfgver-rsolve` skill's documented remedy    *)
    (* ("pair the binds manually, run rsolve only on the aligned atomic    *)
    (* subgoals"), applied at RProp instead of RHeapSpec; each lemma below *)
    (* is the applied counterpart of one the old proof already used by     *)
    (* hand (refine_bind, refine_guard, and rsolve-on-consume).            *)
    (*                                                                    *)
    (* Do NOT replace these by a bare rsolve on the applied goal: there is *)
    (* no RefineCompat instance at that pairing, so the search DIVERGES    *)
    (* rather than failing -- measured twice at >7.6 GB.                   *)
    (* ================================================================== *)

    Lemma rbind_at `{RA : Rel SA CA, RB : Rel SB CB} {w}
        (cm : CHeapSpec CA) (sm : SHeapSpec SA w)
        (cf : CA -> CHeapSpec CB)
        (sf : forall w1 : World, Acc w w1 -> SA w1 -> SHeapSpec SB w1)
        (cPhi : CB -> SCHeap -> Prop)
        (sPhi : forall w1 : World, Acc w w1 -> SB w1 -> SHeap w1 -> 𝕊 w1)
        (ch : SCHeap) (sh : SHeap w) :
      ℛ⟦RHeapSpec RA⟧ cm sm -∗
      ℛ⟦□ᵣ (RA -> RHeap -> LogicalSoundness.RProp)⟧
         (fun a => cf a cPhi) (fun w1 om a1 h1 => sf w1 om a1 (four sPhi om) h1) -∗
      ℛ⟦RHeap⟧ ch sh -∗
      ℛ⟦LogicalSoundness.RProp⟧
         (CHeapSpec.bind cm cf cPhi ch) (SHeapSpec.bind sm sf sPhi sh).
    Proof.
      iIntros "Hm Hk Hh".
      unfold CHeapSpec.bind. unfold SHeapSpec.bind.
      iApply ("Hm" with "Hk Hh").
    Qed.

    (* The concrete-only guard is DEFINITIONALLY an implication once
       applied to a continuation and a heap, so refine_guard's
       RHeapSpec-level statement is not needed down here. *)
    Lemma guard_reduce {CA} (P : Prop) (c : CHeapSpec CA)
        (cPhi : CA -> SCHeap -> Prop) (ch : SCHeap) :
      CHeapSpec.bind (CHeapSpec.lift_purespec (CPureSpec.assume_formula P)) (fun _ => c) cPhi ch
      = (P -> c cPhi ch)%type.
    Proof. reflexivity. Qed.

    Lemma rprop_guard {P : Prop} {c : Prop} {w : World} {s : 𝕊 w} :
      (⌜P⌝ -∗ ℛ⟦LogicalSoundness.RProp⟧ c s) ⊢ ℛ⟦LogicalSoundness.RProp⟧ (P -> c)%type s.
    Proof.
      constructor. intros ι Hpc H.
      cbn in H |- *.
      cbv [RSat LogicalSoundness.RProp] in H |- *.
      cbn in H |- *.
      intros Hs HP.
      exact (H HP Hs).
    Qed.

    Lemma rconsume_at {Sg0 : LCtx} (asn : Assertion Sg0) {w : World}
        (cs : Valuation Sg0) (ss : Sub Sg0 w)
        (cPhi : unit -> SCHeap -> Prop)
        (sPhi : forall w1 : World, Acc w w1 -> Unit w1 -> SHeap w1 -> 𝕊 w1)
        (ch : SCHeap) (sh : SHeap w) :
      ℛ⟦RInst (Sub Sg0) (Valuation Sg0)⟧ cs ss -∗
      ℛ⟦□ᵣ (RUnit -> RHeap -> LogicalSoundness.RProp)⟧ cPhi sPhi -∗
      ℛ⟦RHeap⟧ ch sh -∗
      ℛ⟦LogicalSoundness.RProp⟧
        (CHeapSpec.consume asn cs cPhi ch) (SHeapSpec.consume asn ss sPhi sh).
    Proof.
      iIntros "Hs Hk Hh". iApply (refine_consume with "Hs Hk Hh").
    Qed.

    (* Five nested `four`s, ISOLATED ON PURPOSE.  The same script inline
       inside rexec_triple_addr makes iModIntro act on a twenty-hypothesis
       context and rsolve diverge; here the context is one hypothesis. *)
    Lemma refine_four5 {AT A} (RA : Rel AT A)
        {w0 w1 w2 w3 w4 w5 : World}
        (o0 : Acc w0 w1) (o1 : Acc w1 w2) (o2 : Acc w2 w3) (o3 : Acc w3 w4) (o4 : Acc w4 w5)
        (v : A) (vs : Box AT w0) :
      forgetting (acc_trans (acc_trans (acc_trans (acc_trans o0 o1) o2) o3) o4)
        (ℛ⟦□ᵣ RA⟧ v vs)
      ⊢ ℛ⟦□ᵣ RA⟧ v (four (four (four (four (four vs o0) o1) o2) o3) o4).
    Proof.
      iIntros "H".
      rewrite !forgetting_trans.
      do 5 (iApply refine_four; iModIntro).
      iApply "H".
    Qed.
```

### lines 2582-2761 (old versions, replaced: rexec_triple_addr reproved with rsolve, rcfg_* back to `unfold; rsolve`: rexec_triple_addr, ccfg_verification_condition, rcfg_verification_condition, rcfg_loop_verification_condition)

```coq
    (* rexec_triple_addr: unconditional refinement of the guarded      *)
    (* concrete triple by the table-based symbolic triple.  The guard is   *)
    (* introduced via refine_guard; the executor bind is dispatched by     *)
    (* rexec_cfg_addr with faithfulness transported through the world  *)
    (* morphisms by the _forget lemmas.  rsolve must NOT be let loose on   *)
    (* the executor bind (no RefineCompat instance matches the table       *)
    (* executor's premise-free form; typeclass search diverges).           *)
    (* rexec_triple_addr: unconditional refinement of the guarded          *)
    (* concrete triple by the table-based symbolic triple.                  *)
    (*                                                                      *)
    (* STATED IN PEELED FORM, and carrying a premise on its own ambient     *)
    (* continuation, for the reason PLAN-dropk.md §19/§20 records: the      *)
    (* executor now demands `Factors (dbundle3 trans tbl exits) sPhi`, and  *)
    (* for a truly unconstrained sPhi that is FALSE (an adversarial sPhi    *)
    (* can distinguish two accessibilities that agree on their persisted    *)
    (* substitution -- Acc's constructors are genuinely different terms).   *)
    (* OmegaIndep is the weakest thing that suffices, and SHeapSpec.run     *)
    (* supplies it (omega_indep_block).                                     *)
    (*                                                                      *)
    (* The five binds are paired with rbind_at rather than                  *)
    (* HeapSpec.refine_bind -- see the comment on rbind_at above for why    *)
    (* the latter cannot work here.  Otherwise this is the old proof:       *)
    (* the guard, the four _forget transports, itable_relW_zip_pred, and    *)
    (* the executor dispatched by rexec_cfg_addr are all unchanged.         *)
    Lemma rexec_triple_addr {Σ : LCtx} (self : option (SelfCall (Σ ▻ "a"∷ty_xlenbits)))
      (req : Assertion (Σ ▻ "a"∷ty_xlenbits)) (instrs : gmap (bv xlenbits) AnnotInstr)
      (words : bv xlenbits -> bv word)
      (cexit : RelVal ty_xlenbits) (fuel : nat)
      (ens : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits))
      (tbl : SInstrTable (wlctx Σ)) (exits : SExitTable (wlctx Σ)) {w : World} :
      ⊢ ∀ (cPhi : unit -> SCHeap -> Prop)
          (sPhi : forall w1 : World, Acc w w1 -> Unit w1 -> SHeap w1 -> 𝕊 w1),
        ⌜OmegaIndep sPhi⌝ -∗
        ℛ⟦□ᵣ (RUnit -> RHeap -> LogicalSoundness.RProp)⟧ cPhi sPhi -∗
        ∀ (ch : SCHeap) (sh : SHeap w), ℛ⟦RHeap⟧ ch sh -∗
          ℛ⟦LogicalSoundness.RProp⟧
            (cexec_triple_addr self req instrs words cexit fuel ens tbl exits cPhi ch)
            (sexec_triple_addr self req tbl exits fuel ens (w := w) sPhi sh).
    Proof.
      iIntros (cPhi sPhi) "%Hoi #rPhi". iIntros (ch sh) "#rh".
      unfold cexec_triple_addr, sexec_triple_addr.
      iApply (rbind_at (RA := RNEnv LVar (Σ ▻▻ words_ctx (length tbl))) (RB := RUnit) with "[] [] rh").
      - rsolve.
      - iIntros (w1 om0) "!>". iIntros (lenvw δw) "#Hδw". iIntros (ch1 sh1) "#rh1".
        rewrite guard_reduce.
        iApply rprop_guard. iIntros "%Hfaith".
        destruct Hfaith as [Hif [Hef Hwg]].
        (* Split the extended demonic env: the Σ half feeds the existing
           itable_rel/etable_rel transport, the word half feeds
           words_of_env_take_inst. *)
        iPoseProof (refine_env_drop with "Hδw") as "#Hδ".
        iApply (rbind_at (RA := RVal ty_xlenbits) (RB := RUnit) with "[] [] rh1").
        + rsolve.
        + iIntros (w2 th1) "!>". iIntros (a ta) "#Ha". iIntros (ch2 sh2) "#rh2".
          (* The initial-nextpc demonic, paired here.  Both executors introduce
             it ONCE, right after `a` and before `produce req` -- see
             exec_instruction_prologue (Verifier.v) for why it is a parameter
             threaded inward rather than an existential minted per step. *)
          iApply (rbind_at (RA := RVal ty_xlenbits) (RB := RUnit) with "[] [] rh2").
          * rsolve.
          * iIntros (w3 th1') "!>". iIntros (np tnp) "#Hnp". iIntros (ch3 sh3) "#rh3".
            (* Established HERE, where the forgetting nesting is still
               shallow.  Left to the consume at the leaf it becomes a
               residual under forgetting (θ2 ∘ θ3) that rsolve diverges on. *)
            iAssert (ℛ⟦RInst (fun Sig : LCtx => NamedEnv (Term Sig) (Σ ▻ "a"∷ty_xlenbits))
                         (Valuation (Σ ▻ "a"∷ty_xlenbits))⟧
                       (env.drop (words_ctx (length tbl)) lenvw).["a"∷ty_xlenbits ↦ a]
                       (persist (env.drop (words_ctx (length tbl)) δw)
                          (acc_trans th1 th1')).["a"∷ty_xlenbits ↦ persist__term ta th1'])
              as "#Hd1".
            { rsolve. }
            iApply (rbind_at (RA := RUnit) (RB := RUnit) with "[] [] rh3").
            -- rsolve.
            -- iIntros (w4 th2) "!>". iIntros (u tu) "#Hu". iIntros (ch4 sh4) "#rh4".
               (* TODO: It feels like rsolve should be able to handle the
                  executor bind, if you have the right RefineCompat
                  instances -- it cannot today, and diverges rather than
                  failing (cfgver-rsolve). *)
               iPoseProof (itable_rel_of_faith_forget (acc_trans (acc_trans th1 th1') th2)
                             (env.drop (words_ctx (length tbl)) δw) Hif with "Hδ") as "#Hi0".
               iPoseProof (etable_rel_of_faith_forget (acc_trans (acc_trans th1 th1') th2)
                             (env.drop (words_ctx (length tbl)) δw) Hef with "Hδ") as "#He".
               (* Build the loop-carried itable_relW out of the two guards:
                  address column from Hi0, word column from Hwg + the demonic
                  refinement. *)
               iPoseProof (wtable_rel_of_faith_forget (acc_trans (acc_trans th1 th1') th2)
                             (env.drop (words_ctx (length tbl)) δw) Hwg with "Hδ") as "#Hw0".
               iPoseProof (words_rel_of_faith_forget (acc_trans (acc_trans th1 th1') th2)
                             δw lenvw with "Hδw") as "#Hws".
               iAssert (itable_relW instrs words
                          (zip_words
                             (subst_itable (persist (env.drop (words_ctx (length tbl)) δw)
                                              (acc_trans (acc_trans th1 th1') th2)) tbl)
                             (List.map (fun x => persist__term x (acc_trans (acc_trans th1 th1') th2))
                                (words_of_env (@wterm_take _) (@wterm_drop _)
                                   (env.take (words_ctx (length tbl)) δw))))) as "#Hi".
               { iApply (itable_relW_zip_pred with "[$Hi0 $Hws $Hw0]"). }
               (* rexec_cfg_addr's ι0/trans premise: the run's own valuation
                  against δ1, i.e. "Hd1" carried across th2. *)
               iPoseProof (refine_inst_persist with "Hd1") as "#Htr".
               unfold CHeapSpec.bind. unfold SHeapSpec.bind.
               iApply (rexec_cfg_addr instrs words cexit fuel self _ true _ _ _ _
                         with "[$Hi $He $Htr]").
               (* FIVE premises: two RVal, the Factors one, then the □ᵣ/RHeap
                  pair, which the RHeapSpec-folded statement used to supply
                  automatically. *)
               ++ iApply (refine_inst_persist with "Ha").
               ++ iApply (refine_inst_persist with "Hnp").
               ++ (* PLAN-dropk.md §19's `admit.`, closed 2026-08-31.  The
                     carrier is dbundle3's FIRST component and nothing else --
                     which is exactly what Verifier.v's comment on `trans`
                     says the outer continuation's ω-dependence factors
                     through, so this is the last mile of that design. *)
                  iPureIntro. apply factors_consume_tail.
                  apply omega_indep_four. apply omega_indep_four.
                  apply omega_indep_four. apply omega_indep_four. exact Hoi.
               ++ iIntros (w5 th3) "!>". iIntros (na tna) "#Hna". iIntros (ch5 sh5) "#rh5".
                  iApply (rconsume_at with "[] [] rh5").
                  ** rsolve.
                  ** iApply (refine_four5 with "rPhi").
               ++ iApply "rh4".
    Qed.

    (* NO RefineCompat instance for rexec_triple_addr any more: an instance
       cannot carry the OmegaIndep premise.  Its sole consumer was
       rcfg_verification_condition's bare `rsolve`, which now applies the
       lemma by hand (three goals, two of them still rsolve). *)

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
      (* Was a bare `rsolve`, which went through refine_compat_exec_triple_addr.
         That instance is gone (it cannot carry rexec_triple_addr's OmegaIndep
         premise), so the run is unfolded and the lemma applied by hand.  The
         constant continuation `fun w1 θ1 _ h1 => block` is what makes the
         premise true, by omega_indep_block. *)
      unfold CHeapSpec.run. unfold SHeapSpec.run.
      iApply (rexec_triple_addr None req instrs words cexit fuel ens tbl exits).
      - iPureIntro. apply omega_indep_block.
      - rsolve.
      - rsolve.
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
      unfold CHeapSpec.run. unfold SHeapSpec.run.
      iApply (rexec_triple_addr (Some (self_of_blk b)) req instrs words cexit fuel ens tbl exits).
      - iPureIntro. apply omega_indep_block.
      - rsolve.
      - rsolve.
    Qed.
```
