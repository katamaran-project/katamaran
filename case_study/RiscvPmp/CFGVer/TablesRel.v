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
(* CFGVer/TablesRel.v — table-faithfulness lemmas (itable_rel/etable_rel).  *)
(*                                                                          *)
(* Split out of Tables.v (2026-07-27). These five lemmas are the only part  *)
(* of the table layer whose STATEMENTS mention itable_rel/etable_rel, which *)
(* are `Pred w` — i.e. Iris — and so live in VerifierRel.v. Keeping them    *)
(* here lets Tables.v itself stay Iris-free, which matters because          *)
(* Contracts.v requires Tables.v and every Example/*.v requires Contracts.v *)
(* transitively; otherwise the whole example chain would pull in Iris.      *)
(*                                                                          *)
(* Sole consumer: EndToEnd.v.                                               *)
(* ======================================================================== *)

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
     RiscvPmp.CFGVer.Verifier
     RiscvPmp.CFGVer.Tables
     RiscvPmp.Machine
     RiscvPmp.Sig.
From stdpp Require Import gmap.
From iris.proofmode Require Import string_ident tactics.

Import RiscvPmpProgram.

Set Implicit Arguments.
Import ctx.resolution.
Import ctx.notations.
Import bv.notations.
Import env.notations.
Import ListNotations.

Import RiscvPmpCFGVerifExecutor.
Import Assembly.
Import RiscvPmp.Sig.

  (* ======================================================================== *)
  (* Table relations: faithfulness between term tables and concrete gmaps.    *)
  (* Extracted from VerifierRel.v (2026-11-12) to consolidate table layer.    *)
  (* ======================================================================== *)

  (* ------------------------------------------------------------------ *)
  (* Table faithfulness: bridge between the term-table symbolic executor *)
  (* (sexec_cfg_addr) and the gmap-based concrete executor            *)
  (* (cexec_cfg_addr).  itable_rel/etable_rel are Pred-level premises:    *)
  (* every key term must instantiate to a SyncVal address that the gmap   *)
  (* maps to the paired instruction (resp. that IS the exit, cexit).      *)
  (* The ∃-SyncVal form is essential: with an implication form the        *)
  (* concrete executor errors at RVToOption on NonSyncVal keys while the  *)
  (* symbolic one proceeds, breaking refinement.                          *)
  (* ------------------------------------------------------------------ *)

  Definition itable_rel {w} (instrs : gmap (bv xlenbits) AnnotInstr) (tbl : SInstrTable w) : Pred w :=
    fun ι => List.Forall
      (fun p => exists v, inst (fst p) ι = ty.SyncVal v /\ instrs !! v = Some (snd p)) tbl.

  (* itable_relW: the same faithfulness statement for the EXECUTOR's table
     (SInstrTableW), i.e. with the word column.  Because one table entry
     carries both, the two gmap lookups the concrete executor performs are
     tied together here — which is what makes cexec_cfg_addr's
     `words !! v = None` branch unreachable under this relation.

     This is DERIVED, not assumed: the assumed guard stays the word-free
     itable_rel at the contract context Σ (so TablesRel.v's faith lemmas and
     EndToEnd.v are untouched), and itable_relW_zip below builds this from it
     plus the refinement of the per-address word variables. *)
  Definition itable_relW {w} (instrs : gmap (bv xlenbits) AnnotInstr)
      (words : bv xlenbits -> bv word) (tbl : SInstrTableW w) : Pred w :=
    fun ι => List.Forall
      (fun '(t,x,i) => exists v,
         inst (T := fun Σ => Term Σ ty_xlenbits) t ι = ty.SyncVal v
         /\ instrs !! v = Some i
         /\ inst (T := fun Σ => Term Σ ty_word) x ι = ty.SyncVal (words v)) tbl.

  (* wtable_rel: the boundary bookkeeping for the per-address words.  The n
     demonically chosen word values must be exactly the ones `words` holds at
     the table's addresses.  Used at TWO worlds: as the concrete-side assumed
     guard at the contract context Σ (cexec_triple_addr, alongside
     itable_rel), and as the transported fact at the executor's world
     (wtable_rel_of_faith_forget) that itable_relW_zip then consumes.

     Note what this is NOT: loop-carried.  It is consumed once, at the entry
     point, to build itable_relW — which is the payoff of fusing the word
     into the table instead of keeping a parallel word table.  Only ONE
     relation has to survive the induction on fuel, and it needs no
     persist/forgetting/lookup family of its own. *)
  Definition wtable_rel {w} (words : bv xlenbits -> bv word)
      (tbl : SInstrTable w) (cws : list (RelVal ty_word)) : Pred w :=
    fun ι => List.Forall2
      (fun p cx => exists v,
         inst (T := fun Σ => Term Σ ty_xlenbits) (fst p) ι = ty.SyncVal v
         /\ cx = ty.SyncVal (words v)) tbl cws.

  (* ONE exit term, instantiating to the concrete exit (PLAN-exit-targets.md).
     The ∃-SyncVal form is essential for the same reason as itable_rel's: at
     a stop the symbolic side is `pure`, so the concrete pc must pass its
     RVToOption probe, and only a SyncVal exit guarantees that.  A block
     discharges it from its precondition (blockFaithful's exit half). *)
  Definition etable_rel {w} (cexit : RelVal ty_xlenbits) (exits : SExitTable w) : Pred w :=
    fun ι => exists v,
      inst (T := fun Σ => Term Σ ty_xlenbits) exits ι = ty.SyncVal v /\ cexit = ty.SyncVal v.

  Lemma peval_eqb_inst {Σ : LCtx} {σ} (t1 t2 : Term Σ σ) (ι : Valuation Σ) :
    Term_eqb (peval t1) (peval t2) = true -> inst t1 ι = inst t2 ι.
  Proof.
    intros H.
    destruct (Term_eqb_spec (peval t1) (peval t2)) as [e|]; [|discriminate].
    rewrite <- (peval_sound t1 ι), <- (peval_sound t2 ι).
    now rewrite e.
  Qed.

  (* One lookup yields BOTH the word term and the instruction, so this
     returns the gmap facts for both columns at once. *)
  (* The loop head is the table's first key, so a head hit IS a lookup hit:
     List.find stops at the first entry.  This is how rexFS's self-call
     case learns that the pc is a SyncVal at the loop head. *)
  Lemma is_head_lookup {w} (tbl : SInstrTableW w) (apc : STerm ty_xlenbits w) :
    is_head tbl apc = true -> exists e, lookup_instr tbl apc = Some e.
  Proof.
    unfold is_head, lookup_instr.
    destruct tbl as [|[[t x] i] tbl]; [discriminate|].
    cbn. intros ->. eexists; reflexivity.
  Qed.

  Lemma lookup_instr_sound {w} (instrs : gmap (bv xlenbits) AnnotInstr)
      (words : bv xlenbits -> bv word) (tbl : SInstrTableW w)
      (apc : STerm ty_xlenbits w) (x : Term (wctx w) ty_word) (i : AnnotInstr)
      (ι : Valuation w) :
    lookup_instr tbl apc = Some (x, i) ->
    itable_relW instrs words tbl ι ->
    exists v, inst apc ι = ty.SyncVal v /\ instrs !! v = Some i
              /\ inst (T := fun Σ => Term Σ ty_word) x ι = ty.SyncVal (words v).
  Proof.
    unfold lookup_instr, itable_relW.
    intros Hlk Hrel.
    destruct (List.find _ tbl) as [[[t x'] i']|] eqn:Hfind; cbn in Hlk; [|discriminate].
    injection Hlk as -> ->.
    apply find_some in Hfind as [Hin Heqb].
    rewrite List.Forall_forall in Hrel.
    specialize (Hrel _ Hin) as (v & Hv & Hmap & Hx).
    exists v.
    split; [|split; [exact Hmap|exact Hx]].
    rewrite (peval_eqb_inst apc t ι Heqb).
    exact Hv.
  Qed.

  Lemma is_exit_sound {w} (cexit : RelVal ty_xlenbits) (exits : SExitTable w)
      (apc : STerm ty_xlenbits w) (ι : Valuation w) :
    is_exit exits apc = true ->
    etable_rel cexit exits ι ->
    exists v, inst apc ι = ty.SyncVal v /\ cexit = ty.SyncVal v.
  Proof.
    unfold is_exit, etable_rel.
    intros Hex (v & Hv & Hc).
    exists v. split; [|exact Hc].
    rewrite (peval_eqb_inst apc exits ι Hex). exact Hv.
  Qed.

  Lemma forgetting_itable_rel {w1 w2} (θ : Acc w1 w2)
      (instrs : gmap (bv xlenbits) AnnotInstr) (tbl : SInstrTable w1) :
    (forgetting θ (itable_rel instrs tbl) ⊣⊢ itable_rel instrs (persist_itable θ tbl))%I.
  Proof.
    constructor.
    intros ι.
    unfold forgetting, itable_rel, persist_itable.
    rewrite List.Forall_map.
    cbn.
    split; apply List.Forall_impl; intros [t i] (v & Hv & Hm);
      exists v; (split; [|exact Hm]); cbn in *;
      rewrite inst_persist in Hv + rewrite inst_persist; exact Hv.
  Qed.

  Lemma forgetting_itable_relW {w1 w2} (θ : Acc w1 w2)
      (instrs : gmap (bv xlenbits) AnnotInstr) (words : bv xlenbits -> bv word)
      (tbl : SInstrTableW w1) :
    (forgetting θ (itable_relW instrs words tbl)
     ⊣⊢ itable_relW instrs words (persist_itableW θ tbl))%I.
  Proof.
    constructor.
    intros ι.
    unfold forgetting, itable_relW, persist_itableW.
    rewrite List.Forall_map.
    cbn.
    split; apply List.Forall_impl; intros [[t x] i] (v & Hv & Hm & Hx);
      exists v; cbn in *;
      rewrite ?inst_persist in Hv, Hx |- *;
      (split; [exact Hv|split; [exact Hm|exact Hx]]).
  Qed.

  Lemma persist_itableW_refl {w} (tbl : SInstrTableW w) :
    persist_itableW acc_refl tbl = tbl.
  Proof.
    unfold persist_itableW.
    induction tbl as [|[[t x] i] tbl' IH]; cbn; [reflexivity|].
    cbn in IH.
    f_equal.
    exact IH.
  Qed.

  Lemma persist_itableW_trans {w1 w2 w3} (θ12 : Acc w1 w2) (θ23 : Acc w2 w3)
      (tbl : SInstrTableW w1) :
    persist_itableW θ23 (persist_itableW θ12 tbl) = persist_itableW (acc_trans θ12 θ23) tbl.
  Proof.
    unfold persist_itableW.
    rewrite List.map_map.
    apply List.map_ext.
    intros [[t x] i].
    now rewrite !persist_trans.
  Qed.

  Lemma forgetting_etable_rel {w1 w2} (θ : Acc w1 w2)
      (cexit : RelVal ty_xlenbits) (exits : SExitTable w1) :
    (forgetting θ (etable_rel cexit exits) ⊣⊢ etable_rel cexit (persist_etable θ exits))%I.
  Proof.
    constructor.
    intros ι.
    unfold forgetting, etable_rel, persist_etable.
    cbn. now rewrite inst_persist.
  Qed.

  Lemma persist_itable_refl {w} (tbl : SInstrTable w) :
    persist_itable acc_refl tbl = tbl.
  Proof.
    unfold persist_itable.
    induction tbl as [|[t i] tbl' IH]; cbn; [reflexivity|].
    cbn in IH.
    f_equal.
    exact IH.
  Qed.

  Lemma persist_etable_refl {w} (exits : SExitTable w) :
    persist_etable acc_refl exits = exits.
  Proof.
    unfold persist_etable. reflexivity.
  Qed.

  Lemma persist_itable_trans {w1 w2 w3} (θ12 : Acc w1 w2) (θ23 : Acc w2 w3) (tbl : SInstrTable w1) :
    persist_itable θ23 (persist_itable θ12 tbl) = persist_itable (acc_trans θ12 θ23) tbl.
  Proof.
    unfold persist_itable.
    rewrite List.map_map.
    apply List.map_ext.
    intros [t i].
    now rewrite persist_trans.
  Qed.

  Lemma persist_etable_trans {w1 w2 w3} (θ12 : Acc w1 w2) (θ23 : Acc w2 w3) (exits : SExitTable w1) :
    persist_etable θ23 (persist_etable θ12 exits) = persist_etable (acc_trans θ12 θ23) exits.
  Proof.
    unfold persist_etable. now rewrite persist_trans.
  Qed.

  (* The word column comes out as a repₚ rather than a pure fact: the
     refinement of the recursive call needs ℛ⟦RVal ty_word⟧ (SyncVal y) x,
     which is exactly repₚ (SyncVal y) x. *)
  Lemma lookup_instr_sound_repₚ {w} (instrs : gmap (bv xlenbits) AnnotInstr)
      (words : bv xlenbits -> bv word) (tbl : SInstrTableW w)
      (apc : STerm ty_xlenbits w) (x : Term (wctx w) ty_word) (i : AnnotInstr)
      (a : RelVal ty_xlenbits) :
    lookup_instr tbl apc = Some (x, i) ->
    (itable_relW instrs words tbl ∗ repₚ (T := fun Σ => Term Σ ty_xlenbits) a apc ⊢
     ∃ v, ⌜a = ty.SyncVal v /\ instrs !! v = Some i⌝ ∗
          repₚ (T := fun Σ => Term Σ ty_word) (ty.SyncVal (words v)) x)%I.
  Proof.
    intros Hlk.
    constructor.
    intros ι Hpc H.
    cbn in H.
    destruct H as [Hrel Ha].
    destruct (lookup_instr_sound apc Hlk Hrel) as (v & Hv & Hm & Hx).
    exists v.
    split; [split; [|exact Hm]|exact Hx].
    now rewrite <- Ha.
  Qed.

  Lemma is_exit_sound_repₚ {w} (cexit : RelVal ty_xlenbits) (exits : SExitTable w)
      (apc : STerm ty_xlenbits w) (a : RelVal ty_xlenbits) :
    is_exit exits apc = true ->
    (etable_rel cexit exits ∗ repₚ (T := fun Σ => Term Σ ty_xlenbits) a apc ⊢
     ⌜exists v, a = ty.SyncVal v /\ cexit = ty.SyncVal v⌝)%I.
  Proof.
    intros Hex.
    constructor.
    intros ι Hpc H.
    cbn in H.
    destruct H as [Hrel Ha].
    destruct (is_exit_sound apc Hex Hrel) as (v & Hv & Hc).
    exists v. split; [|exact Hc].
    now rewrite <- Ha.
  Qed.

  (* itable_rel is monotone in the instruction map: enlarging the map
     preserves faithfulness of every table entry. *)
  Lemma itable_faith_weaken {Σ : LCtx} (m m' : gmap (bv xlenbits) AnnotInstr)
      (* the ALIAS, never a spelled-out tuple — five signatures in VerifierRel.v
         silently missed both new table columns that way *)
      (tbl : SInstrTable (wlctx Σ))
      (ι : Valuation Σ) :
    m ⊆ m' ->
    itable_rel (w := wlctx Σ) m tbl ι ->
    itable_rel (w := wlctx Σ) m' tbl ι.
  Proof.
    intros Hsub. apply List.Forall_impl. intros [t i] (v & Hv & Hm).
    exists v. split; [exact Hv|]. eapply lookup_weaken; eauto.
  Qed.

  (* Once-and-for-all faithfulness of the constructed table w.r.t. the
     gmap store, at any valuation where the placement term resolves to a
     concrete base (generalized over the running offset). *)
  Lemma itable_faith_of_list_aux {Σ : LCtx} (p : Term Σ ty_xlenbits) (ι : Valuation Σ)
      (cbase : bv xlenbits) (instrs : list AnnotInstr) :
    inst (T := fun Σ => Term Σ ty_xlenbits) p ι = ty.SyncVal cbase ->
    forall off : N,
    (bv.bin cbase + off + 4 * N.of_nat (length instrs) < bv.exp2 xlenbits)%N ->
    itable_rel (w := wlctx Σ)
      (instrs_of_list (bv.add cbase (bv.of_N off)) instrs)
      (table_of_list p off instrs) ι.
  Proof.
    intros Hp.
    induction instrs as [|i rest IH]; intros off Hbound.
    - constructor.
    - cbn [table_of_list instrs_of_list length] in *.
      constructor.
      + exists (bv.add cbase (bv.of_N off)). split.
        * cbn [fst].
          rewrite (peval_bvadd_sound (term_val ty_xlenbits (bv.of_N off)) p ι).
          cbn. rewrite Hp. cbn. f_equal; apply bv.add_comm.
        * cbn [snd]. apply lookup_insert.
      + rewrite Nat2N.inj_succ in Hbound.
        assert (Hb1 : (bv.bin (cbase + bv.of_N off)%bv <= bv.bin cbase + off)%N).
        { rewrite bv.bin_add.
          etransitivity.
          { apply N.Div0.mod_le. }
          apply N.add_le_mono_l. apply bv.bin_of_N_decr. }
        apply (itable_faith_weaken
                 (m := instrs_of_list (bv.add (bv.add cbase (bv.of_N off)) (bv.of_N 4)) rest)).
        { apply insert_subseteq.
          apply (instrs_of_list_fresh rest (bv.add cbase (bv.of_N off)) (d := 4)); [lia|].
          set (E := bv.exp2 xlenbits) in *; clearbody E. lia. }
        rewrite <- bv.add_assoc, bv.of_N_add.
        apply IH.
        set (E := bv.exp2 xlenbits) in *; clearbody E. lia.
  Qed.

  Lemma itable_faith_of_list {Σ : LCtx} (p : Term Σ ty_xlenbits) (ι : Valuation Σ)
      (cbase : bv xlenbits) (instrs : list AnnotInstr) :
    inst (T := fun Σ => Term Σ ty_xlenbits) p ι = ty.SyncVal cbase ->
    (bv.bin cbase + 4 * N.of_nat (length instrs) < bv.exp2 xlenbits)%N ->
    itable_rel (w := wlctx Σ)
      (instrs_of_list cbase instrs) (table_of_list p 0 instrs) ι.
  Proof.
    intros Hp Hbound.
    replace cbase with (bv.add cbase (bv.of_N 0)) at 1
      by apply bv.add_zero_r.
    apply itable_faith_of_list_aux; [exact Hp|lia].
  Qed.


  (* THE EXIT's faithfulness (PLAN-exit-targets.md): at any valuation
     resolving the placement to `cbase`, the exit term `exit_of_off p off`
     IS the concrete address `cbase + off`.  It replaced two list lemmas
     (etable_faith_exits_of_list / _of_offs), which additionally had to show
     that a separate exit CONDITION accepted each address -- there is no such
     condition any more, the concrete exit is just this address. *)
  Lemma etable_faith_exit_of_off {Σ : LCtx} (p : Term Σ ty_xlenbits) (ι : Valuation Σ)
      (cbase : bv xlenbits) (off : N) :
    inst (T := fun Σ => Term Σ ty_xlenbits) p ι = ty.SyncVal cbase ->
    etable_rel (w := wlctx Σ)
      (ty.SyncVal (bv.add cbase (bv.of_N off))) (exit_of_off p off) ι.
  Proof.
    intros Hp.
    exists (bv.add cbase (bv.of_N off)). split; [|reflexivity].
    unfold exit_of_off.
    rewrite (peval_bvadd_sound (term_val ty_xlenbits (bv.of_N off)) p ι).
    cbn. rewrite Hp. cbn. f_equal; apply bv.add_comm.
  Qed.
