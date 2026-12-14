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

From Katamaran Require Import
     Base
     Hoare
     Bitvector
     Iris.Instance
     Iris.Base
     Syntax.Predicates
     RiscvPmp.GVT.Base
     RiscvPmp.GVT.PmpCheck
     RiscvPmp.GVT.Machine
     RiscvPmp.GVT.Logic
     RiscvPmp.GVT.IrisModel
     RiscvPmp.GVT.trace
     RiscvPmp.iostate
     RiscvPmp.GVT.Sig.

From iris.base_logic Require Import invariants lib.iprop lib.gen_heap.
From iris.proofmode Require Import proofmode.
From stdpp Require namespaces.
Module ns := stdpp.namespaces.

Set Implicit Arguments.
Import bv.notations.

Module RiscvPmpIrisAdeqParameters <: IrisAdeqParameters RiscvPmpBase RiscvPmpIrisBase.
  (* Pull in the definition of the LanguageMixin and register ghost state. *)
  Import RiscvPmpIrisPrelims RiscvPmpIrisBase.

  Class mcMemPreGS Σ := {
      mc_ghPreGS :: gen_heapGpreS Addr MemVal Σ;
      mc_gtPreGS :: trace_preG Trace Σ;
      mc_gsPreGS :: iostate_preG IOState Σ;
    }.
  #[export] Existing Instance mc_ghPreGS.
  #[export] Existing Instance mc_gtPreGS.
  #[export] Existing Instance mc_gsPreGS.

  Definition memGpreS : gFunctors -> Set := mcMemPreGS.
  Definition memΣ : gFunctors := #[gen_heapΣ Addr MemVal ; tracePreΣ Trace ; iostatePreΣ IOState].

  Lemma NoDup_liveAddrs : NoDup liveAddrs.
  Proof. exact Base.NoDup_liveAddrs. Qed.

  #[global] Arguments liveAddrs : simpl never.

  (* The heap holds live RAM and the IO register (Base.memAddrs). *)
  Definition initMemMap μ := (list_to_map (map (fun a => (a , memory_ram μ a)) memAddrs) : gmap Addr MemVal).

  Definition memΣ_GpreS : forall {Σ}, subG memΣ Σ -> memGpreS Σ.
  Proof. intros. solve_inG. Defined.

  (* mem_res is the predicate representing full ownership of the entire memory
   * which is given to the verifier in the adequacy lemma: live RAM and the IO
   * register, whose bytes go into the IO invariant.
   *)
  Definition mem_res `{hG : mcMemGS Σ} : Memory -> iProp Σ :=
    fun μ => (([∗ list] a' ∈ memAddrs, pointsto a' (DfracOwn 1) (memory_ram μ a')) ∗ tr_frag1 (memory_trace μ))%I.

  Definition iost_res `{hG : mcMemGS Σ} {rG : iostateG IOState Σ} : IOState -> iProp Σ :=
    fun σ => (st_auth1 σ )%I.

  Lemma initMemMap_works μ : map_Forall (λ (a : Addr) (v : MemVal), memory_ram μ a = v) (initMemMap μ).
  Proof.
    unfold initMemMap.
    rewrite map_Forall_to_list.
    rewrite Forall_forall.
    intros (a , v).
    rewrite elem_of_map_to_list.
    intros el.
    apply elem_of_list_to_map_2 in el.
    apply list_elem_of_In in el.
    apply in_map_iff in el.
    by destruct el as (a' & <- & _).
  Qed.

  Lemma big_sepM_list_to_map {Σ} {A B : Type} `{Countable A} {l : list A} {f : A -> B} (F : A -> B -> iProp Σ) :
    NoDup l ->
    ([∗ map] l↦v ∈ (list_to_map (map (λ a : A, (a, f a)) l)), F l v)
      ⊢
      [∗ list] v ∈ l, F v (f v).
  Proof.
    intros ndl.
    induction ndl.
    - now iIntros "_".
    - cbn.
      rewrite big_sepM_insert.
      + iIntros "[$ Hrest]".
        now iApply IHndl.
      + apply not_elem_of_list_to_map_1.
        change (fmap fst ?l) with (map fst l).
        now rewrite map_map map_id.
  Qed.

  Lemma mem_init `{gHP : !mcMemPreGS Σ} (μ : Memory) :
    ⊢ |==> ∃ mG : mcMemGS Σ, (mem_state_interp mG μ ∗ mem_res μ)%I.
  Proof.
    pose (memmap := initMemMap μ).
    iMod (gen_heap_init (L := Addr) (V := MemVal) memmap) as (gH) "[Hinv [Hmapsto _]]".
    iMod (trace_alloc (memory_trace μ)) as (gT) "[Htrauth Htrfrag]".
    iModIntro.
    iExists (McMemGS gH gT).
    iSplitL "Hinv Htrauth".
    - iExists memmap.
      iFrame.
      iPureIntro.
      apply initMemMap_works.
    - unfold mem_res, initMemMap in *. iFrame.
        iApply (big_sepM_list_to_map (f := memory_ram μ) (fun a v => pointsto a (DfracOwn 1) v) with "[$]").
        eapply NoDup_memAddrs.
  Qed.

End RiscvPmpIrisAdeqParameters.

Module RiscvPmpIrisInstancePredicates.
  Import RiscvPmpIrisPrelims RiscvPmpIrisBase.
  Import RiscvPmpProgram.

  Definition addr_inc (x : bv 32) (n : nat) : bv 32 :=
    bv.add x (bv.of_nat n).

  Fixpoint get_byte {width : nat} (offset : nat) : bv (width * byte) -> Byte :=
    match width with
    | O   => fun _ => bv.zero
    | S w =>
        fun bytes =>
          let (byte, bytes) := bv.appView byte (w * byte) bytes in
          match offset with
          | O        => byte
          | S offset => get_byte offset bytes
          end
    end.

  Definition s__init : IOState := io_idle SGo.

  (* Tut: Note, trace is kept in reverse order *)
  Inductive mmio_trace_state_pred: Trace -> IOState -> Prop :=
  | Tnil : mmio_trace_state_pred [] s__init
  | Tcons  : forall e tl s s', impl_mmio_event_prot e s s' ->
                         mmio_trace_state_pred tl s ->
                         mmio_trace_state_pred (e :: tl) s'.

  Lemma difference_commute_gset {A} `{Countable A} (X Y Z : gset A) :
    (X ∖ Y) ∖ Z = (X ∖ Z) ∖ Y.
  Proof.
    apply set_eq.
    intros x.
    rewrite ?elem_of_difference.
    split.
    - intros ([HX HY] & HZ).
      repeat split; auto.
    - intros ([HX HZ] & HY).
      repeat split; auto.
  Qed.

  Lemma list_to_set_subseteq : ∀ {A : Type} {HEqDecision : EqDecision A}
                                 {HCountable : Countable A} (l1 l2 : list A),
      (list_to_set l1 : gset A) ⊆ list_to_set l2 <-> l1 ⊆ l2.
  Proof.
    intros ? ? ? l1 l2.
    rewrite ?elem_of_subseteq.
    split; intros Hl e He.
    - rewrite <- (@elem_of_list_to_set _ (gset _) _ _ _ _ _).
      rewrite <- (@elem_of_list_to_set _ (gset _) _ _ _ _ _) in He.
      now apply Hl.
    - apply elem_of_list_to_set.
      apply elem_of_list_to_set in He. auto.
  Qed.

  Lemma list_to_set_cons_subseteq {A : Type} `{Countable A} (y : A) (Y : list A) (X : gset A) :
    NoDup (y :: Y) ->
    list_to_set (y :: Y) ⊆ X -> list_to_set Y ⊆ (X ∖ {[y]}).
  Proof.
    intros Hdup Hsub.
    remember Hdup as HyY. clear HeqHyY.
    rewrite NoDup_cons in HyY.
    destruct HyY as [Hy HY].
    cbn in Hsub.
    rewrite union_subseteq in Hsub.
    destruct Hsub as [HyX Hsub].
    intros x Hx.
    apply elem_of_difference; split.
    - now apply Hsub.
    - intros Helem.
      apply elem_of_singleton in Helem; subst.
      rewrite elem_of_list_to_set in Hx.
      contradiction.
  Qed.

  Lemma big_sepS_delete_multi_list :
    ∀ {Σ} {A : Type} {EqDecision0 : EqDecision A} {H : Countable A} (Φ : A → iProp Σ)
      (X : gset A) (Y : list A),
      NoDup Y ->
      list_to_set Y ⊆ X ->
      ([∗ set] x ∈ X, Φ x) ⊣⊢ ([∗ list] y ∈ Y, Φ y) ∗ ([∗ set] x ∈ (X ∖ list_to_set Y), Φ x).
  Proof.
    intros ? ? ? ? Φ X Y.
    revert X.
    iInduction Y as [|y Y] "IH";
      iIntros (X Hdup Hsub).
    - cbn. rewrite difference_empty_L.
      iSplit.
      iIntros "$".
      iIntros "(_ & $)".
    - iSplit.
      + iIntros "H".
        remember Hsub as Hsub' eqn:Heq. clear Heq.
        cbn in Hsub.
        rewrite union_subseteq in Hsub.
        destruct Hsub as (Hy & Hsub).
        rewrite <- elem_of_subseteq_singleton in Hy.
        cbn.
        iPoseProof (big_sepS_delete _ _ y Hy with "H") as "($ & H)".
        rewrite <- difference_difference_l_L.
        apply list_to_set_cons_subseteq in Hsub'; auto.
        apply NoDup_cons in Hdup. destruct Hdup as [HyY Hdup].
        iSpecialize ("IH" $! (X ∖ {[ y ]}) Hdup Hsub').
        now iApply "IH".
      + iIntros "(HY & HX)".
        cbn. iDestruct "HY" as "(Hy & HY)".
        rewrite <- difference_difference_l_L.
        rewrite difference_commute_gset.
        iPoseProof (@big_sepS_delete_2 _ _ _ _ _ _ _ with "Hy HX") as "H".
        apply NoDup_cons in Hdup.
        destruct Hdup as [HyY Hdup].
        cbn in Hsub. rewrite union_subseteq in Hsub.
        destruct Hsub as [HyX Hsub].
        iApply ("IH" $! _ Hdup Hsub).
        iFrame "HY H".
  Qed.

  Lemma big_sepS_delete_multi :
    ∀ {Σ} {A : Type} {EqDecision0 : EqDecision A} {H : Countable A} (Φ : A → iProp Σ)
      (X : gset A) (Y : gset A),
      Y ⊆ X ->
      ([∗ set] x ∈ X, Φ x) ⊣⊢ ([∗ set] y ∈ Y, Φ y) ∗ ([∗ set] x ∈ (X ∖ Y), Φ x).
  Proof.
    intros ? ? ? ? Φ X Y Hsub.
    remember (elements Y) as l eqn:El.
    assert (Hdup: NoDup l) by (subst; apply NoDup_elements).
    assert (Hl: list_to_set l = Y) by (subst; apply list_to_set_elements_L).
    assert (Hsub': list_to_set l ⊆ X) by (now rewrite Hl).
    iSplit.
    - iIntros "H".
      iPoseProof (big_sepS_delete_multi_list _ Hdup Hsub' with "H") as "H".
      rewrite Hl. iDestruct "H" as "(H & $)".
      rewrite <- Hl.
      now iApply big_sepS_list_to_set.
    - iIntros "(HY & HX)".
      iApply (big_sepS_delete_multi_list _ Hdup Hsub').
      rewrite Hl. iFrame "HX".
      rewrite <- Hl.
      now iApply big_sepS_list_to_set.
  Qed.

  Lemma NoDup_reg_convert_to_idx (l : list (Reg ty_xlenbits)) :
    NoDup l ->
    NoDup (omap reg_convert_to_idx l).
  Proof.
    induction l as [|r l IH]; cbn; intros Hdup; try constructor.
    apply NoDup_cons in Hdup. destruct Hdup as [Hr Hdup].
    specialize (IH Hdup).
    destruct (reg_convert_to_idx r) as [rid|] eqn:E; auto.
    apply NoDup_cons. split; auto.
    intros Helem.
    apply list_elem_of_omap in Helem.
    destruct Helem as (? & Hin & Heq).
    pose proof (reg_convert_to_idx_Some_inj _ _ E Heq) as ?; subst.
    apply (Hr Hin).
  Qed.

  Section WithMemory.
    Context {Σ : gFunctors} {mG : mcMemGS Σ}.

    (* TODO: change back to words instead of bytes... might be an easier first version
             and most likely still convenient in the future *)
    Definition interp_ptsto (addr : Addr) (b : Byte) : iProp Σ :=
      pointsto addr (DfracOwn 1) b ∗ ⌜¬ withinMMIO addr 1⌝.
    Definition ptstoSth : Addr -> iProp Σ := fun a => (∃ w, interp_ptsto a w)%I.
    Definition ptstoSthL : list Addr -> iProp Σ :=
      fun addrs => ([∗ list] k↦a ∈ addrs, ptstoSth a)%I.

    Definition interp_ptstomem' {width : nat} (addr : Addr) (bytes : bv (width * byte)) : iProp Σ :=
      [∗ list] offset ∈ seq 0 width,
        interp_ptsto (addr + bv.of_nat offset) (get_byte offset bytes).
    Fixpoint interp_ptstomem {width : nat} (addr : Addr) : bv (width * byte) -> iProp Σ :=
      match width with
      | O   => fun _ => True
      | S w =>
          fun bytes =>
            let (byte, bytes) := bv.appView byte (w * byte) bytes in
            interp_ptsto addr byte ∗ interp_ptstomem (bv.one + addr) bytes
      end%I.
    Global Arguments interp_ptstomem {width} addr v : simpl never.

    Definition femto_inv_mmio_ns : ns.namespace := (ns.ndot ns.nroot "inv_mmio").
    Definition interp_inv_mmio `{invGS Σ} (width : nat) : iProp Σ :=
      inv femto_inv_mmio_ns (∃ t, tr_frag1 t).
    Definition interp_mmio_ptsto (addr : Addr) (b : Byte) : iProp Σ :=
      pointsto addr (DfracOwn 1) b ∗ ⌜withinMMIO addr 1⌝.
    Definition interp_mmio_ptstommio' {width : nat} (addr : Addr) (bytes : bv (width * byte)) : iProp Σ :=
      [∗ list] offset ∈ seq 0 width,
        interp_mmio_ptsto (addr + bv.of_nat offset) (get_byte offset bytes).
    Fixpoint interp_mmio_ptstommio {width : nat} (addr : Addr) : bv (width * byte) -> iProp Σ :=
      match width with
      | O   => fun _ => True
      | S w =>
          fun bytes =>
            let (byte, bytes) := bv.appView byte (w * byte) bytes in
            interp_mmio_ptsto addr byte ∗ interp_mmio_ptstommio (bv.one + addr) bytes
      end%I.
    Global Arguments interp_mmio_ptstommio {width} addr v : simpl never.

    (* The IO register (Base.v): its bytes, holding the protocol state's
       decision. The pending button events are ghost only: on the board the
       kernel keeps them in t6 while it walks the virtqueue. *)
    Definition interp_io_register (s : IOState) : iProp Σ :=
      ∃ v : bv (bytes_per_word * byte),
        @interp_mmio_ptstommio bytes_per_word ioRegBase v ∗ ⌜decision_of_word v = io_decision s⌝.

    (* The IO invariant: the trace satisfies the protocol, ending in the
       current state, and the IO register holds that state. *)
    Definition interp_mmio_trace_state_inv `{invGS Σ, iostateG IOState Σ} : iProp Σ :=
      inv femto_inv_mmio_ns (∃ (s : IOState) (t : Trace) ,
          tr_frag1 t ∗ st_auth1 s ∗ ⌜mmio_trace_state_pred t s⌝ ∗ interp_io_register s).

    Definition interp_mmio_state_checked_read `{invGS Σ} {width : nat} (addr : Addr) (bytes : bv (width * byte)) (s s': bv iostate_bits)  : iProp Σ :=
      ⌜withinMMIO addr width⌝ ∗
                ⌜let e := {| event_type := IORead;  event_addr := addr;  event_nbbytes := width;  event_contents := bytes |}
          in  impl_mmio_event_prot e (bv2s s) (bv2s s')⌝.

    Definition interp_mmio_state_checked_write `{invGS Σ} {width : nat} (addr : Addr) (bytes : bv (width * byte)) (s s': bv iostate_bits)  : iProp Σ :=
      ⌜withinMMIO addr width⌝ ∗
      ⌜let e := {| event_type := IOWrite;  event_addr := addr;  event_nbbytes := width ;  event_contents := bytes |}
      in  impl_mmio_event_prot e (bv2s s) (bv2s s')⌝.

    (* Current protocol state is: *)
    Definition interp_mmio_state_pred `{iostateG IOState Σ} (s : bv iostate_bits) : iProp Σ :=
      st_frag1 (bv2s s).


    Definition femto_inv_ro_ns : ns.namespace := (ns.ndot ns.nroot "inv_ro").
    Definition interp_ptstomem_readonly `{invGS Σ} {width : nat} (addr : Addr) (b : bv (width * byte)) : iProp Σ :=
      inv femto_inv_ro_ns (interp_ptstomem addr b).


    Section WithAddrs.
      Variable (live_addrs mmio_addrs : list Addr).

      (* Universal contract for single byte/`width` bytes after PMP checks:
         the RAM bytes the adversary may access are its own. An MMIO byte
         carries no ownership; what the adversary may do there is
         mmio_policy below, and its accesses are recorded in the IO trace
         under the IO invariant. *)
      Definition interp_addr_access_byte (a : Addr) : iProp Σ :=
        if decide (a ∈ mmio_addrs) then True%I
        else if decide (a ∈ live_addrs) then ptstoSth a
             else True%I. (* Could be `False` as well *)
      Definition interp_addr_access (base : Addr) (width : nat): iProp Σ :=
        [∗ list] a ∈ bv.seq base (Z.of_nat width), interp_addr_access_byte a.

      (* What the PMP entries let untrusted code at privilege m do with MMIO,
         such that each of its MMIO accesses is a protocol event that leaves
         the protocol state alone (Sig.v):
         - no MMIO byte it can access is the button byte (reads are IOR,
           IORreg or IOdev);
         - no MMIO byte it can write lies in the protocol's ranges, or is the
           shutdown address (writes are IOdev);
         - no access it can make mixes MMIO and other bytes: the RAM path of
           checked_mem_read/write needs every byte of the access to be RAM. *)
      Definition mmio_policy (entries : list PmpEntryCfg) (m : Privilege) : Prop :=
        (∀ a acc, a ∈ mmio_addrs → Pmp_access a (bv.of_nat 1) entries m acc →
           rx_disjoint a 1 = true ∧
           (Sub_perm Write acc → proto_disjoint a 1 = true ∧ a ≠ mmioShutdownAddr)) ∧
        (∀ a n acc, Pmp_access a (bv.of_nat n) entries m acc →
           (bv.unsigned a + Z.of_nat n < 2 ^ Z.of_nat xlenbits)%Z →
           ∀ i j, i < n → j < n →
             bv.add a (bv.of_nat i) ∈ mmio_addrs → bv.add a (bv.of_nat j) ∈ mmio_addrs).

      Lemma mmio_policy_s_u_eq (entries : list PmpEntryCfg) :
        mmio_policy entries User ↔ mmio_policy entries Supervisor.
      Proof.
        unfold mmio_policy, Pmp_access, Gen_Pmp_access.
        setoid_rewrite pmp_check_aux_s_u_eq. reflexivity.
      Qed.

      (* The adversary's view of memory: its RAM bytes, the MMIO policy of its
         PMP entries, and the IO invariant, through which its MMIO accesses
         are recorded. *)
      Definition interp_pmp_addr_access `{invGS Σ, iostateG IOState Σ}
        (entries : list PmpEntryCfg) (m : Privilege) : iProp Σ :=
        ([∗ list] a ∈ all_addrs,
          (⌜∃ p, Pmp_access a (bv.of_nat 1) entries m p⌝ -∗ interp_addr_access_byte a))%I ∗
        ⌜mmio_policy entries m⌝ ∗ interp_mmio_trace_state_inv.

      Lemma interp_pmp_addr_access_s_u_eq `{invGS Σ, iostateG IOState Σ} (entries : list PmpEntryCfg) :
        interp_pmp_addr_access entries User ⊣⊢ interp_pmp_addr_access entries Supervisor.
      Proof.
        pose proof (mmio_policy_s_u_eq entries) as Hpol.
        unfold interp_pmp_addr_access.
        iSplit; iIntros "(Hb & %Hp & #Hinv)"; (iSplitL "Hb"; [ | iSplitR; [ iPureIntro; apply Hpol; exact Hp | iExact "Hinv" ] ]);
          iApply (big_sepL_mono with "Hb"); iIntros (k addr Hk) "H [%p %Hpmp]";
          iApply "H"; iExists p; iPureIntro; unfold Pmp_access, Gen_Pmp_access in *.
        - now rewrite pmp_check_aux_s_u_eq.
        - now rewrite pmp_check_aux_s_u_eq in Hpmp.
      Qed.

      Lemma interp_pmp_addr_access_not_machine `{invGS Σ, iostateG IOState Σ} (entries : list PmpEntryCfg) (m m' : Privilege) :
        m ≠ Machine -> m' ≠ Machine ->
        interp_pmp_addr_access entries m ⊢ interp_pmp_addr_access entries m'.
      Proof.
        intros Hm Hm'; destruct m, m'; try congruence;
          by rewrite ?interp_pmp_addr_access_s_u_eq.
      Qed.

      Definition interp_pmp_addr_access_without `{invGS Σ, iostateG IOState Σ} (addr : Addr) (width : nat)  (entries : list PmpEntryCfg) (m : Privilege) : iProp Σ :=
        (@interp_addr_access addr width -∗ interp_pmp_addr_access entries m)%I.
    End WithAddrs.

    (* TODO: introduce constant for nr of word bytes (replace 4) *)
    Definition interp_ptsto_instr (addr : Addr) (instr : AST) : iProp Σ :=
      (∃ v, @interp_ptstomem 4 addr v ∗ ⌜ pure_decode v = instr ⌝)%I.
  End WithMemory.

  Section WithSailGS.
    Context `{sailRegGS Σ} `{invGS Σ}.

    Definition interp_gprs (exclude : gset (Reg ty_xlenbits)) : iProp Σ :=
      [∗ set] r ∈ GPRS ∖ exclude,
        (∃ v, reg_pointsTo r v)%I.

    Lemma list_to_set_list_difference : ∀ {A : Type} `{Countable A} (l1 l2 : list A),
      (list_to_set (list_difference l1 l2) : gset A) = list_to_set l1 ∖ list_to_set l2.
    Proof.
      intros ? ? ? l1 l2. apply set_eq. revert l2.
      induction l1 as [|e1 l1 IHl1];
        intros l2 e; simpl; split; intros He.
      - inversion He.
      - apply elem_of_difference in He.
        now destruct He as [He _].
      - case_match.
        + rewrite difference_union_distr_l_L.
          apply elem_of_union_r.
          now apply IHl1.
        + cbn in *.
          rewrite difference_union_distr_l_L.
          apply elem_of_union in He.
          destruct He as [He|He].
          * apply elem_of_union_l.
            apply elem_of_difference.
            split; auto.
            rewrite elem_of_list_to_set.
            apply elem_of_singleton in He.
            now subst.
          * apply elem_of_union_r.
            now apply IHl1.
      - rewrite elem_of_difference in He.
        destruct He as [Hl1 Hl2].
        case_match.
        + apply IHl1.
          apply elem_of_union in Hl1.
          destruct Hl1 as [He|He].
          * apply elem_of_singleton in He. subst.
            rewrite elem_of_list_to_set in Hl2. contradiction.
          * now apply elem_of_difference.
        + simpl. apply elem_of_union.
          apply elem_of_union in Hl1.
          destruct Hl1 as [He|He].
          * now left.
          * right. apply IHl1.
            now apply elem_of_difference.
    Qed.

    Lemma interp_gprs_with_excluded `{sailGS Σ} (exclude : gset (Reg ty_xlenbits)) :
      exclude ⊆ GPRS ->
      ([∗ set] r ∈ exclude, ∃ v, reg_pointsTo r v) ∗ interp_gprs exclude ⊣⊢ interp_gprs ∅.
    Proof.
      intros Hsub.
      unfold interp_gprs.
      rewrite difference_empty_L.
      iApply bi.wand_iff_sym.
      now iApply big_sepS_delete_multi.
    Qed.

    (* From the case study (RiscvPmp/IrisInstance.v). *)
    Lemma interp_gprs_with_excluded_gen `{sailGS Σ} (exclude1 exclude2 : gset (Reg ty_xlenbits)) :
      exclude2 ⊆ GPRS ∖ exclude1 ->
      ([∗ set] r ∈ exclude2, ∃ v, reg_pointsTo r v) ∗ interp_gprs (exclude1 ∪ exclude2) ⊣⊢ interp_gprs exclude1.
    Proof.
      intros Hsub1.
      unfold interp_gprs.
      iApply bi.wand_iff_sym.
      rewrite <- difference_difference_l_L.
      now iApply big_sepS_delete_multi.
    Qed.

    (* Moving between two sets of pinned registers in one step: the
       registers pinned before but not after are given back, those pinned
       after but not before are taken out. Both sides own the registers
       outside S1 ∩ S2. *)
    Lemma interp_gprs_regroup `{sailGS Σ} (S1 S2 : gset (Reg ty_xlenbits)) :
      S1 ⊆ GPRS -> S2 ⊆ GPRS ->
      interp_gprs S1 ∗ ([∗ set] r ∈ S1 ∖ S2, ∃ v, reg_pointsTo r v) ⊣⊢
      interp_gprs S2 ∗ ([∗ set] r ∈ S2 ∖ S1, ∃ v, reg_pointsTo r v).
    Proof.
      intros H1 H2. unfold interp_gprs.
      rewrite -!big_sepS_union; [ | set_solver | set_solver ].
    assert (E : (GPRS ∖ S1) ∪ (S1 ∖ S2) = (GPRS ∖ S2) ∪ (S2 ∖ S1)).
    { apply leibniz_equiv. intros r.
      rewrite !elem_of_union !elem_of_difference.
      pose proof (H1 r). pose proof (H2 r).
      destruct (decide (r ∈ S1)), (decide (r ∈ S2)), (decide (r ∈ GPRS)); tauto. }
    by rewrite E.
    Qed.


    Definition PmpEntryCfg : Set := Pmpcfg_ent * Xlenbits.

    Definition interp_pmp_entries (entries : list PmpEntryCfg) : iProp Σ :=
      match entries with
      | (cfg0, addr0) :: (cfg1, addr1) :: (cfg2, addr2) :: (cfg3, addr3) :: (cfg4, addr4) :: (cfg5, addr5) :: (cfg6, addr6) :: (cfg7, addr7) :: (cfg8, addr8) :: (cfg9, addr9) :: (cfg10, addr10) :: (cfg11, addr11) :: (cfg12, addr12) :: (cfg13, addr13) :: (cfg14, addr14) :: (cfg15, addr15) :: [] =>
          reg_pointsTo pmp0cfg cfg0 ∗
          reg_pointsTo pmpaddr0 addr0 ∗
          reg_pointsTo pmp1cfg cfg1 ∗
          reg_pointsTo pmpaddr1 addr1 ∗
          reg_pointsTo pmp2cfg cfg2 ∗
          reg_pointsTo pmpaddr2 addr2 ∗
          reg_pointsTo pmp3cfg cfg3 ∗
          reg_pointsTo pmpaddr3 addr3 ∗
          reg_pointsTo pmp4cfg cfg4 ∗
          reg_pointsTo pmpaddr4 addr4 ∗
          reg_pointsTo pmp5cfg cfg5 ∗
          reg_pointsTo pmpaddr5 addr5 ∗
          reg_pointsTo pmp6cfg cfg6 ∗
          reg_pointsTo pmpaddr6 addr6 ∗
          reg_pointsTo pmp7cfg cfg7 ∗
          reg_pointsTo pmpaddr7 addr7 ∗
          reg_pointsTo pmp8cfg cfg8 ∗
          reg_pointsTo pmpaddr8 addr8 ∗
          reg_pointsTo pmp9cfg cfg9 ∗
          reg_pointsTo pmpaddr9 addr9 ∗
          reg_pointsTo pmp10cfg cfg10 ∗
          reg_pointsTo pmpaddr10 addr10 ∗
          reg_pointsTo pmp11cfg cfg11 ∗
          reg_pointsTo pmpaddr11 addr11 ∗
          reg_pointsTo pmp12cfg cfg12 ∗
          reg_pointsTo pmpaddr12 addr12 ∗
          reg_pointsTo pmp13cfg cfg13 ∗
          reg_pointsTo pmpaddr13 addr13 ∗
          reg_pointsTo pmp14cfg cfg14 ∗
          reg_pointsTo pmpaddr14 addr14 ∗
          reg_pointsTo pmp15cfg cfg15 ∗
          reg_pointsTo pmpaddr15 addr15
      | _ => False
      end.
  End WithSailGS.
End RiscvPmpIrisInstancePredicates.

Module RiscvPmpIrisInstance <:
  IrisInstance RiscvPmpBase RiscvPmpSignature RiscvPmpProgram RiscvPmpSemantics
    RiscvPmpProgramLogic RiscvPmpIrisPrelims RiscvPmpIrisBase.
  Import RiscvPmpIrisPrelims RiscvPmpIrisBase.
  Import RiscvPmpProgram.
  Import RiscvPmpIrisInstancePredicates.

  #[global] Notation "a '↦ₘ' t" := (interp_ptsto a t) (at level 70).

  Section RiscvPmpIrisPredicates.

    Import env.notations.
    Definition resGS := iostateG IOState.

    Equations(noeqns) luser_inst `{sailRegGS Σ, invGS Σ, mcMemGS Σ, iostateG IOState Σ}
      (p : Predicate) (ts : Env Val (𝑯_Ty p)) : iProp Σ :=
    | pmp_entries               | [ v ]                => interp_pmp_entries v
    | pmp_addr_access           | [ entries; m ]       => interp_pmp_addr_access liveAddrs mmioAddrs entries m
    | pmp_addr_access_without bytes | [ addr; entries; m ] => interp_pmp_addr_access_without liveAddrs mmioAddrs addr bytes entries m
    | gprs                      | _                    => interp_gprs ∅ (* For the Universal Contract verification we always need all GPRs, hence the empty exclude list *)
    | ptsto                     | [ addr; w ]          => interp_ptsto addr w
    | ptsto_one _               | [ addr; w ]          => False (* Unary instance has no support for different execution predicates *)
    | ptstomem_readonly _       | [ addr; w ]          => interp_ptstomem_readonly addr w
    | inv_mmio bytes            | _                    => interp_inv_mmio bytes
    | mmio_ptsto                | [ addr; w ]          => interp_mmio_ptsto addr w
    | mmio_ptstommio _          | [ addr; bs ]         => interp_mmio_ptstommio addr bs
    | mmio_state _              | [s] (* [unit] *)     => interp_mmio_state_pred s (* We have ownership over st *)
    | mmio_state_trace bytes    | [env] (* [unit] *)   => interp_mmio_trace_state_inv (* Given st and tr state_prot is satisfied *)
    | mmio_state_checked_read _ | [addr; w; s; s'] => interp_mmio_state_checked_read addr w s s'
    | mmio_state_checked_write _ | [addr; w; s; s'] => interp_mmio_state_checked_write addr w s s'
    | encodes_instr             | [ code; instr ]      => ⌜pure_decode code = instr ⌝%I
    | ptstomem _                | [ addr; bs]          => interp_ptstomem addr bs
    | ptstoinstr                | [ addr; instr ]      => interp_ptsto_instr addr instr.

    Ltac destruct_pmp_entries :=
      repeat match goal with
      | x : Val ty_pmpentry |- _ =>
          destruct x; auto
      | x : Val (ty.list ty_pmpentry) |- _ =>
          destruct x; auto
      | x : list (Val ty_pmpentry) |- _ =>
          destruct x; auto
      end.

    Definition lduplicate_inst `{sailRegGS Σ, invGS Σ, mcMemGS Σ, iostateG IOState Σ} :
      forall (p : Predicate) (ts : Env Val (𝑯_Ty p)),
        is_duplicable p = true ->
        (luser_inst p ts) ⊢ (luser_inst p ts ∗ luser_inst p ts).
    Proof.
      destruct p; intros ts Heq; try discriminate Heq;
        clear Heq; cbn in *; env.destroy ts; cbn; destruct_pmp_entries; auto.
    Qed.

  End RiscvPmpIrisPredicates.

  Section RiscVPmpIrisInstanceProofs.
    Context `{sr : sailRegGS Σ} `{igs : invGS Σ} `{mG : mcMemGS Σ} `{ioG : iostateG IOState Σ}.

    (* Note that the condition on overflow is required: some illegal set-ups are accepted by `pmp_match_addr` as it does not track overflow, and shrinking those might make the output go from match to no match. *)
    Lemma pmp_match_addr_reduced_width (bytes w : Xlenbits) :
      forall paddr rng,
        (bv.unsigned paddr + bv.unsigned bytes < 2 ^ Z.of_nat xlenbits)%Z ->
        bv.zero <ᵘ w ->
        w <=ᵘ bytes ->
        pmp_match_addr paddr bytes rng = PMP_Match ->
        pmp_match_addr paddr w rng = PMP_Match.
    Proof.
      destruct rng as [[lo hi]|]; last by simpl.
      rewrite !pmp_match_addr_match.
      solve_bv.
    Qed.

    Lemma pmp_match_addr_reduced_width_no_match (bytes w : Xlenbits) :
      forall paddr rng,
      (bv.unsigned paddr + bv.unsigned bytes < 2 ^ Z.of_nat xlenbits)%Z ->
      w <=ᵘ bytes ->
      pmp_match_addr paddr bytes rng = PMP_NoMatch ->
      pmp_match_addr paddr w rng = PMP_NoMatch.
    Proof.
      intros paddr [[lo hi]|] Hass Hle; last by simpl.
      rewrite !pmp_match_addr_nomatch.
      intros [|Hcond]; try discriminate. right. intros ? ? Hinv.
      specialize (Hcond _ _ Hinv). inversion Hinv.
      solve_bv.
    Qed.

    Lemma pmp_match_entry_reduced_width (bytes w : Xlenbits) :
      forall paddr p cfg hi lo,
        (bv.unsigned paddr + bv.unsigned bytes < 2 ^ Z.of_nat xlenbits)%Z ->
        bv.zero <ᵘ w ->
        w <=ᵘ bytes ->
        pmp_match_entry paddr bytes p cfg hi lo = PMP_Success ->
        pmp_match_entry paddr w p cfg hi lo = PMP_Success.
    Proof.
      unfold pmp_match_entry.
      intros.
      destruct (pmp_match_addr paddr bytes _) eqn:E; try discriminate.
      apply pmp_match_addr_reduced_width with (w := w) in E; auto.
      now rewrite E.
    Qed.

    Lemma pmp_match_entry_reduced_width_continue (bytes w : Xlenbits) :
      forall paddr p cfg hi lo,
        (bv.unsigned paddr + bv.unsigned bytes < 2 ^ Z.of_nat xlenbits)%Z ->
        w <=ᵘ bytes ->
        pmp_match_entry paddr bytes p cfg hi lo = PMP_Continue ->
        pmp_match_entry paddr w p cfg hi lo = PMP_Continue.
    Proof.
      unfold pmp_match_entry.
      intros.
      destruct (pmp_match_addr paddr bytes _) eqn:E; try discriminate.
      apply pmp_match_addr_reduced_width_no_match with (w := w) in E; auto.
      now rewrite E.
    Qed.

    Lemma pmp_check_aux_access_reduced_width (bytes w : Xlenbits) :
      forall paddr lo entries p acc,
        (bv.unsigned paddr + bv.unsigned bytes < 2 ^ Z.of_nat xlenbits)%Z ->
        bv.zero <ᵘ w ->
        w <=ᵘ bytes ->
        pmp_check_aux paddr bytes lo entries p acc = true ->
        pmp_check_aux paddr w lo entries p acc = true.
    Proof.
      intros paddr lo entries p acc Hrep H0w Hle H.
      generalize dependent lo.
      induction entries as [|[cfg0 hi] es IHentries];
        intros;
        first now simpl in *.
      cbn in *.
      destruct (pmp_match_entry paddr bytes _ _ _) eqn:E; last done.
      - apply pmp_match_entry_reduced_width with (w := w) in E; auto.
        now rewrite E.
      - apply pmp_match_entry_reduced_width_continue with (w := w) in E; auto.
        rewrite E.
        unfold pmp_check_aux in IHentries.
        now apply IHentries.
    Qed.

    Lemma pmp_check_access_reduced_width (bytes w : Xlenbits) :
      forall paddr entries p acc,
        (bv.unsigned paddr + bv.unsigned bytes < 2 ^ Z.of_nat xlenbits)%Z ->
        bv.zero <ᵘ w ->
        w <=ᵘ bytes ->
        pmp_check paddr bytes entries p acc = true ->
        pmp_check paddr w entries p acc = true.
    Proof.
      unfold pmp_check; intros;
        apply pmp_check_aux_access_reduced_width with (bytes := bytes); auto.
    Qed.

    Lemma pmp_access_reduced_width (bytes w : Xlenbits) :
      forall paddr pmp p acc ,
        (bv.unsigned paddr + bv.unsigned bytes < 2 ^ Z.of_nat xlenbits)%Z ->
        bv.zero <ᵘ w ->
        w <=ᵘ bytes ->
        Pmp_access paddr bytes pmp p acc ->
        Pmp_access paddr w pmp p acc.
    Proof.
      unfold Pmp_access, Gen_Pmp_access; intros;
        apply pmp_check_aux_access_reduced_width with (bytes := bytes); auto.
    Qed.

    Lemma pmp_match_addr_addr_S_width_pred (bytes : nat) : forall paddr rng res,
        (0 < @bv.unsigned xlenbits (bv.of_nat bytes))%Z ->
        (bv.unsigned paddr + Z.of_nat (S bytes) < 2 ^ Z.of_nat xlenbits)%Z ->
        res = PMP_NoMatch ∨ res = PMP_Match ->
        pmp_match_addr paddr (bv.of_nat (S bytes)) rng = res ->
        pmp_match_addr (paddr + bv.one) (bv.of_nat bytes) rng = res.
    Proof.
      intros paddr rng res Hb Hrep.
      destruct rng as [[lo hi]|]; subst; auto.
      intros [Hres|Hres]; subst.
      - rewrite !pmp_match_addr_nomatch. intros [|Hcond]; first discriminate. right.
        intros ? ? Hspec. specialize (Hcond _ _ Hspec). solve_bv.
      - rewrite !pmp_match_addr_match. solve_bv.
    Qed.

    Lemma pmp_match_entry_addr_S_width_pred_success (bytes : nat) : forall paddr p cfg lo hi,
        (0 < @bv.unsigned xlenbits (bv.of_nat bytes))%Z ->
        (bv.unsigned paddr + Z.of_nat (S bytes) < 2 ^ Z.of_nat xlenbits)%Z ->
        pmp_match_entry paddr (bv.of_nat (S bytes)) p cfg lo hi = PMP_Success ->
        pmp_match_entry (paddr + bv.one) (bv.of_nat bytes) p cfg lo hi = PMP_Success.
    Proof.
      intros paddr p cfg lo hi Hb Hrep.
      unfold pmp_match_entry.
      intros H.
      destruct (pmp_match_addr paddr _ _) eqn:E;
        apply pmp_match_addr_addr_S_width_pred in E;
        auto;
        try now rewrite E.
      discriminate H.
    Qed.

    Lemma pmp_match_entry_addr_S_width_pred_continue (bytes : nat) : forall paddr p cfg lo hi,
        (0 < @bv.unsigned xlenbits (bv.of_nat bytes))%Z ->
        (bv.unsigned paddr + Z.of_nat (S bytes) < 2 ^ Z.of_nat xlenbits)%Z ->
        pmp_match_entry paddr (bv.of_nat (S bytes)) p cfg lo hi = PMP_Continue ->
        pmp_match_entry (paddr + bv.one) (bv.of_nat bytes) p cfg lo hi = PMP_Continue.
    Proof.
      intros paddr p cfg lo hi Hb Hrep.
      unfold pmp_match_entry.
      intros H.
      destruct (pmp_match_addr paddr _ _) eqn:E;
        apply pmp_match_addr_addr_S_width_pred in E;
        auto;
        try now rewrite E.
      discriminate H.
    Qed.

    Lemma pmp_check_aux_addr_S_width_pred (bytes : nat) : forall paddr lo entries p acc,
        (0 < @bv.unsigned xlenbits (bv.of_nat bytes))%Z ->
        (bv.unsigned paddr + Z.of_nat (S bytes) < 2 ^ Z.of_nat xlenbits)%Z ->
        pmp_check_aux paddr (bv.of_nat (S bytes)) lo entries p acc = true ->
        pmp_check_aux (paddr + bv.one) (bv.of_nat bytes) lo entries p acc = true.
    Proof.
      intros paddr lo entries p acc Hb Hrep.
      generalize dependent lo.
      induction entries as [|[cfg0 hi] entries IHentries];
        intros;
        first now simpl in *.
      unfold pmp_check_aux.
      unfold pmp_check_aux in H.
      simpl in *.
      destruct (pmp_match_entry paddr _ _ cfg0 _ _) eqn:Ecfg0; auto.
      apply pmp_match_entry_addr_S_width_pred_success in Ecfg0; auto.
      now rewrite Ecfg0.
      apply pmp_match_entry_addr_S_width_pred_continue in Ecfg0; auto.
      rewrite Ecfg0.
      now apply IHentries.
    Qed.

    Lemma pmp_access_addr_S_width_pred (bytes : nat) : forall paddr lo entries p acc,
        (0 < @bv.unsigned xlenbits (bv.of_nat bytes))%Z ->
        (bv.unsigned paddr + Z.of_nat (S bytes) < 2 ^ Z.of_nat xlenbits)%Z ->
        Gen_Pmp_access paddr (bv.of_nat (S bytes)) lo entries p acc ->
        Gen_Pmp_access (paddr + bv.one) (bv.of_nat bytes) lo entries p acc.
    Proof.
      intros paddr lo pmp p acc Hb Hrep.
      unfold Gen_Pmp_access.
      now apply pmp_check_aux_addr_S_width_pred.
    Qed.

    Lemma gen_pmp_access_shift (bytes shift: nat) paddr lo entries p acc:
        (0 < @bv.unsigned xlenbits (bv.of_nat bytes))%Z ->
        (bv.unsigned paddr + Z.of_nat (bytes + shift) < 2 ^ Z.of_nat xlenbits)%Z ->
        Gen_Pmp_access paddr (bv.of_nat (bytes + shift)) lo entries p acc ->
        Gen_Pmp_access (paddr + bv.of_nat shift) (bv.of_nat bytes) lo entries p acc.
    Proof.
      intros Hzero. generalize dependent paddr.
      induction shift; intros paddr Hrep Hacc.
      - rewrite bv.add_zero_r. rewrite Nat.add_0_r in Hacc. auto.
      -
        rewrite Nat.add_succ_r in Hacc,Hrep.
        rewrite Nat2Z.inj_succ in Hrep.
        apply pmp_access_addr_S_width_pred in Hacc; try solve_bv.
        apply IHshift in Hacc.
          + rewrite bv.of_nat_S bv.add_assoc. apply Hacc.
          + solve_bv.
    Qed.

    Lemma pmp_access_shift (bytes shift: nat) paddr entries p acc:
        (0 < @bv.unsigned xlenbits (bv.of_nat bytes))%Z ->
        (bv.unsigned paddr + Z.of_nat (bytes + shift) < 2 ^ Z.of_nat xlenbits)%Z ->
        Pmp_access paddr (bv.of_nat (bytes + shift)) entries p acc ->
        Pmp_access (paddr + bv.of_nat shift) (bv.of_nat bytes) entries p acc.
    Proof. apply gen_pmp_access_shift. Qed.

    (* Use `seq` to get rid of conditions on width *)
    (* TODO: intermediate lemma without seq that does shift + restrict? *)
    Lemma pmp_seq_restrict base width k y entries m p:
      (bv.unsigned base + Z.of_nat width < 2 ^ Z.of_nat xlenbits)%Z →
      bv.seq base (Z.of_nat width) !! k = Some y →
      Pmp_access base (bv.of_nat width) entries m p →
      Pmp_access y (bv.of_nat 1) entries m p.
    Proof.
      intros Hrep [-> Hk]%bv.lookup_seq Hacc.
      apply (pmp_access_reduced_width (w := bv.of_nat (1%nat + k))) in Hacc; try solve_bv.
      apply pmp_access_shift in Hacc; [exact Hacc|..]; solve_bv.
    Qed.

    Lemma addr_in_all_addrs (a : Addr): a ∈ all_addrs.
    Proof.
      rewrite all_addrs_eq.
      pose proof (bv.unsigned_bounds a).
      apply bv.elem_of_seq_bounds; rewrite bv.unsigned_zero; lia.
    Qed.

    Local Lemma to_nat_mono (a b : N) : (a < b)%N → N.to_nat a < N.to_nat b.
    Proof. lia. Qed.
    Lemma in_allAddrs_split (addr : Addr) (bytes : nat) :
      (bv.unsigned addr + Z.of_nat bytes < 2 ^ Z.of_nat xlenbits)%Z ->
      exists l1 l2, all_addrs = l1 ++ (bv.seq addr (Z.of_nat bytes)  ++ l2).
    Proof. intros Hrep. rewrite all_addrs_eq.
           pose proof (bv.unsigned_bounds addr).
           apply bv.seq_sub_list; rewrite bv.unsigned_zero; lia.
    Qed.

    Lemma ptstoSthL_app {l1 l2} : (ptstoSthL (l1 ++ l2) ⊣⊢ ptstoSthL l1 ∗ ptstoSthL l2)%I.
    Proof. eapply big_sepL_app. Qed.

    Lemma ptstomem_bv_app :
      forall {n} (a : Addr) (b : bv byte) (bs : bv (n * byte)),
        @interp_ptstomem _ _ (S n)%nat a (bv.app b bs)
        ⊣⊢
        (interp_ptsto a b ∗ interp_ptstomem (bv.one + a) bs).
    Proof. intros; unfold interp_ptstomem; now rewrite bv.appView_app. Qed.

    Lemma mmio_ptstommio_bv_app :
      forall {n} (a : Addr) (b : bv byte) (bs : bv (n * byte)),
        @interp_mmio_ptstommio _ _ (S n)%nat a (bv.app b bs)
        ⊣⊢
        (interp_mmio_ptsto a b ∗ interp_mmio_ptstommio (bv.one + a) bs).
    Proof. intros; unfold interp_mmio_ptstommio; now rewrite bv.appView_app. Qed.

    (* Needed to take the IO register out of the IO invariant. *)
    #[global] Instance interp_mmio_ptstommio_timeless {width} (a : Addr) (v : bv (width * byte)) :
      Timeless (interp_mmio_ptstommio a v).
    Proof.
      revert a v. induction width as [|width IH]; intros a v.
      - change (Timeless (True%I : iProp Σ)). apply _.
      - destruct (bv.appView byte (width * byte) v) as [b bs].
        rewrite mmio_ptstommio_bv_app. apply _.
    Qed.

    (* Owned RAM bytes are not MMIO: interp_ptsto contains ¬ withinMMIO for
       the first byte, and an MMIO access has its first byte in mmioAddrs. *)
    Lemma interp_ptstomem_not_mmio {bytes} (a : Addr) (w : bv (bytes * byte)) :
      interp_ptstomem a w ⊢ interp_ptstomem a w ∗ ⌜¬ withinMMIO a bytes⌝.
    Proof.
      destruct bytes as [|bytes].
      - iIntros "$ !%". intros [? _]. lia.
      - destruct (bv.appView byte (bytes * byte) w) as [b bs].
        rewrite ptstomem_bv_app.
        iIntros "[Hb Hbs]". iDestruct "Hb" as "[Hb %Hnm]".
        iSplitL.
        + iFrame "Hbs". rewrite /interp_ptsto. iFrame (Hnm) "Hb".
        + iPureIntro. intros Hw.
          apply Hnm, withinMMIO_one, (withinMMIO_elem_of_base Hw).
    Qed.

    Lemma interp_ptstomem_readonly_not_mmio {bytes} (a : Addr) (w : bv (bytes * byte)) :
      interp_ptstomem_readonly a w ={⊤}=∗ ⌜¬ withinMMIO a bytes⌝.
    Proof.
      iIntros "#Hinv". iInv "Hinv" as "Hpt" "Hclose".
      iDestruct (bi.later_mono _ _ (interp_ptstomem_not_mmio a w) with "Hpt") as "[Hpt >%Hnm]".
      iMod ("Hclose" with "Hpt") as "_".
      iModIntro. iPureIntro. exact Hnm.
    Qed.

    Lemma pmp_entries_ptsto : ∀ (entries : list PmpEntryCfg),
        interp_pmp_entries entries ⊣⊢
          ∃ (cfg0 : Pmpcfg_ent) (addr0 : Addr) (cfg1 : Pmpcfg_ent) (addr1 : Addr) (cfg2 : Pmpcfg_ent) (addr2 : Addr) (cfg3 : Pmpcfg_ent) (addr3 : Addr) (cfg4 : Pmpcfg_ent) (addr4 : Addr) (cfg5 : Pmpcfg_ent) (addr5 : Addr) (cfg6 : Pmpcfg_ent) (addr6 : Addr) (cfg7 : Pmpcfg_ent) (addr7 : Addr) (cfg8 : Pmpcfg_ent) (addr8 : Addr) (cfg9 : Pmpcfg_ent) (addr9 : Addr) (cfg10 : Pmpcfg_ent) (addr10 : Addr) (cfg11 : Pmpcfg_ent) (addr11 : Addr) (cfg12 : Pmpcfg_ent) (addr12 : Addr) (cfg13 : Pmpcfg_ent) (addr13 : Addr) (cfg14 : Pmpcfg_ent) (addr14 : Addr) (cfg15 : Pmpcfg_ent) (addr15 : Addr),
            ⌜entries = [(cfg0, addr0); (cfg1, addr1); (cfg2, addr2); (cfg3, addr3); (cfg4, addr4); (cfg5, addr5); (cfg6, addr6); (cfg7, addr7); (cfg8, addr8); (cfg9, addr9); (cfg10, addr10); (cfg11, addr11); (cfg12, addr12); (cfg13, addr13); (cfg14, addr14); (cfg15, addr15)]⌝ ∗
            reg_pointsTo pmp0cfg cfg0 ∗ reg_pointsTo pmpaddr0 addr0 ∗
            reg_pointsTo pmp1cfg cfg1 ∗ reg_pointsTo pmpaddr1 addr1 ∗
            reg_pointsTo pmp2cfg cfg2 ∗ reg_pointsTo pmpaddr2 addr2 ∗
            reg_pointsTo pmp3cfg cfg3 ∗ reg_pointsTo pmpaddr3 addr3 ∗
            reg_pointsTo pmp4cfg cfg4 ∗ reg_pointsTo pmpaddr4 addr4 ∗
            reg_pointsTo pmp5cfg cfg5 ∗ reg_pointsTo pmpaddr5 addr5 ∗
            reg_pointsTo pmp6cfg cfg6 ∗ reg_pointsTo pmpaddr6 addr6 ∗
            reg_pointsTo pmp7cfg cfg7 ∗ reg_pointsTo pmpaddr7 addr7 ∗
            reg_pointsTo pmp8cfg cfg8 ∗ reg_pointsTo pmpaddr8 addr8 ∗
            reg_pointsTo pmp9cfg cfg9 ∗ reg_pointsTo pmpaddr9 addr9 ∗
            reg_pointsTo pmp10cfg cfg10 ∗ reg_pointsTo pmpaddr10 addr10 ∗
            reg_pointsTo pmp11cfg cfg11 ∗ reg_pointsTo pmpaddr11 addr11 ∗
            reg_pointsTo pmp12cfg cfg12 ∗ reg_pointsTo pmpaddr12 addr12 ∗
            reg_pointsTo pmp13cfg cfg13 ∗ reg_pointsTo pmpaddr13 addr13 ∗
            reg_pointsTo pmp14cfg cfg14 ∗ reg_pointsTo pmpaddr14 addr14 ∗
            reg_pointsTo pmp15cfg cfg15 ∗ reg_pointsTo pmpaddr15 addr15.
    Proof.
      intros entries; iSplit; iIntros  "H".
      - unfold interp_pmp_entries.
        destruct entries as [|[cfg0 addr0] [|[cfg1 addr1] [|[cfg2 addr2] [|[cfg3 addr3] [|[cfg4 addr4] [|[cfg5 addr5] [|[cfg6 addr6] [|[cfg7 addr7] [|[cfg8 addr8] [|[cfg9 addr9] [|[cfg10 addr10] [|[cfg11 addr11] [|[cfg12 addr12] [|[cfg13 addr13] [|[cfg14 addr14] [|[cfg15 addr15] [|]]]]]]]]]]]]]]]]] eqn:?; try done.
        repeat iExists _.
        now iFrame.
     -  iDestruct "H" as "(% & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & % & -> & ? & ? & ? & ?)"; iFrame.
    Qed.

    Lemma interp_ptstomem_exists_intro (bytes : nat) :
      ⊢ ∀ (paddr : Addr) (w : bv (bytes * byte)),
          interp_ptstomem paddr w -∗
          ∃ (w : bv (bytes * byte)), interp_ptstomem paddr w.
    Proof. auto. Qed.

    Lemma interp_ptstomem_big_sepS (bytes : nat) (paddr : Addr):
      (∃ (w : bv (bytes * byte)), interp_ptstomem paddr w) ⊣⊢
        ptstoSthL (bv.seq paddr (Z.of_nat bytes)).
    Proof.
      generalize dependent paddr.
      iInduction bytes as [|bytes] "IHbytes"; iIntros (paddr).
      - unfold ptstoSthL. unshelve auto. exact bv.zero.
      - rewrite Nat2Z.inj_succ bv.seq_succ; last lia.
        rewrite (app_comm_cons []) ptstoSthL_app.
        iDestruct ("IHbytes" $! (bv.one + paddr)) as "[IHL IHR]".
        iSplit.
        *  iIntros "[%w H]".
           destruct (bv.appView byte (bytes * byte) w) as [b bs].
           rewrite ptstomem_bv_app.
           iDestruct "H" as "[Hb Hbs]".
           iSplitL "Hb".
           + cbn. iSplit; [by iExists _ | auto].
           + iApply "IHL"; by iExists _.
        * iIntros "[[[%b Hhd] _] Htl]".
          iDestruct ("IHR" with "Htl") as "[%btl Htl]".
          iExists (bv.app b btl).
          rewrite ptstomem_bv_app. iFrame.
    Qed.

    Lemma interp_addr_access_app base width width':
      interp_addr_access liveAddrs mmioAddrs base (width + width') ⊣⊢
      interp_addr_access liveAddrs mmioAddrs base width ∗ interp_addr_access liveAddrs mmioAddrs (base + bv.of_nat width) width'.
    Proof.
      unfold interp_addr_access.
      rewrite Nat2Z.inj_add bv.seq_add ?bv.of_Z_nat ?big_sepL_app //; lia.
    Qed.

    Lemma interp_addr_access_cons base width:
      interp_addr_access liveAddrs mmioAddrs base (S width) ⊣⊢
      interp_addr_access_byte liveAddrs mmioAddrs base ∗ interp_addr_access liveAddrs mmioAddrs (base + bv.of_nat 1) width.
    Proof. rewrite <-Nat.add_1_l.
           rewrite interp_addr_access_app.
           unfold interp_addr_access, interp_addr_access_byte.
           by rewrite bv.seq_one big_sepL_singleton.
    Qed.

    Lemma interp_addr_access_single base:
      interp_addr_access liveAddrs mmioAddrs base 1 ⊣⊢
      interp_addr_access_byte liveAddrs mmioAddrs base.
    Proof. rewrite interp_addr_access_cons.
           iSplit; iIntros "H"; [iDestruct "H" as "[H _]"|]; iFrame.
           unfold interp_addr_access. now cbn.
    Qed.

    (* Induction does not work here due to shape of `interp_pmp_addr_access_without`*)
    Lemma interp_pmp_addr_inj_extr {entries m p} base width :
      (bv.unsigned base + Z.of_nat width < 2 ^ Z.of_nat xlenbits)%Z →
      Pmp_access base (bv.of_nat width) entries m p →
      (interp_pmp_addr_access liveAddrs mmioAddrs entries m ⊣⊢
      (interp_addr_access liveAddrs mmioAddrs base width ∗ interp_pmp_addr_access_without liveAddrs mmioAddrs base width entries m))%I.
    Proof.
      intros Hrep Hpmp.
      (* Discharge easy direction *)
      iSplit ; last (iIntros "[H Hcont]"; by iApply "Hcont").
      unfold interp_pmp_addr_access_without, interp_pmp_addr_access.
      (* Hard direction: create `interp_addr_access` from scratch *)
      unfold interp_pmp_addr_access.
      pose proof (in_allAddrs_split base width Hrep) as [l1 [l2 Hall]]. rewrite Hall.
      rewrite !big_sepL_app.
      iIntros "((Hlow & Hia & Hhigh) & %Hpol & #Hinv)".
      iSplitL "Hia".
      - iApply (big_sepL_mono with "Hia"). iIntros (? ? ?) "Hyp".
        iApply "Hyp". iPureIntro.
        eexists; eapply pmp_seq_restrict; eauto.
      - iIntros "Hia".
        iSplitR "Hinv"; last (iSplitR; [ iPureIntro; exact Hpol | iExact "Hinv" ]).
        iFrame "Hlow Hhigh".
        iApply (big_sepL_mono with "Hia").
        iIntros (? ? ?) "H _". iExact "H".
      Qed.

    (* The facts the universal MMIO contracts take from the adversary's
       memory, which stays as it is. *)
    Lemma interp_pmp_addr_access_facts entries m :
      interp_pmp_addr_access liveAddrs mmioAddrs entries m -∗
      ⌜mmio_policy mmioAddrs entries m⌝ ∗ interp_mmio_trace_state_inv ∗
      interp_pmp_addr_access liveAddrs mmioAddrs entries m.
    Proof.
      iIntros "(Hb & %Hp & #Hi)".
      iSplitR; first (iPureIntro; exact Hp).
      iSplitR; first iExact "Hi".
      iFrame "Hb". iSplitR; first (iPureIntro; exact Hp). iExact "Hi".
    Qed.

    (* A byte of an access the PMP allows is allowed on its own. *)
    Lemma pmp_access_byte {entries m acc} {a : Addr} {n i : nat} :
      (bv.unsigned a + Z.of_nat n < 2 ^ Z.of_nat xlenbits)%Z → i < n →
      Pmp_access a (bv.of_nat n) entries m acc →
      Pmp_access (bv.add a (bv.of_nat i)) (bv.of_nat 1) entries m acc.
    Proof.
      intros Hrep Hi Hpmp.
      eapply pmp_seq_restrict with (k := i); [ exact Hrep | | exact Hpmp ].
      apply bv.lookup_seq. split; [ reflexivity | lia ].
    Qed.

    (* An access that misses a (non-empty) range byte by byte misses it. *)
    Lemma range_disjoint_bytes (r : N * N) (a : Addr) (n : nat) :
      (0 < r.2)%N → (Z.of_N (r.1 + r.2) < 2 ^ Z.of_nat xlenbits)%Z → n ≠ 0%nat →
      (∀ i, i < n → range_disjoint r (bv.add a (bv.of_nat i)) 1 = true) →
      range_disjoint r a n = true.
    Proof.
      intros Hpos Hfit Hn Hb. unfold range_disjoint in *.
      destruct (Z.leb_spec (Z.of_N (r.1 + r.2)) (bv.unsigned a)) as [H1|H1]; first reflexivity.
      destruct (Z.leb_spec (bv.unsigned a + Z.of_nat n) (Z.of_N r.1)) as [H2|H2]; first reflexivity.
      exfalso.
      pose proof (bv.unsigned_bounds a) as Ha.
      assert (Hx : (2 ^ Z.of_nat xlenbits = 4294967296)%Z) by reflexivity.
      (* the byte at max(a, r.1) lies in r *)
      pose (i := Z.to_nat (Z.max 0 (Z.of_N r.1 - bv.unsigned a))).
      assert (Hiz : Z.of_nat i = Z.max 0 (Z.of_N r.1 - bv.unsigned a)) by (unfold i; lia).
      clearbody i.
      assert (Hi : i < n) by lia.
      assert (Hof : bv.unsigned (@bv.of_nat xlenbits i) = Z.of_nat i).
      { rewrite <- bv.of_Z_nat. symmetry. apply bv.unsigned_of_Z_small. lia. }
      assert (Hu : bv.unsigned (bv.add a (bv.of_nat i)) = (bv.unsigned a + Z.of_nat i)%Z).
      { rewrite <- bv.unsigned_add_small; rewrite Hof; [ reflexivity | lia ]. }
      specialize (Hb i Hi). rewrite Hu in Hb.
      apply orb_true_iff in Hb as [Hb|Hb]; apply Z.leb_le in Hb; lia.
    Qed.

    Lemma proto_disjoint_bytes (a : Addr) (n : nat) :
      n ≠ 0%nat →
      (∀ i, i < n → proto_disjoint (bv.add a (bv.of_nat i)) 1 = true) →
      proto_disjoint a n = true.
    Proof.
      intros Hn Hb. unfold proto_disjoint. apply forallb_forall. intros r Hr.
      assert (Hr' : (0 < r.2)%N ∧ (Z.of_N (r.1 + r.2) < 2 ^ Z.of_nat xlenbits)%Z).
      { assert (Hok : forallb (λ r : N * N, N.ltb 0 r.2 && Z.ltb (Z.of_N (r.1 + r.2)) (2 ^ Z.of_nat xlenbits))
                        ioProtoRanges = true) by (vm_compute; reflexivity).
        rewrite forallb_forall in Hok. pose proof (Hok r Hr) as Hrk.
        apply andb_true_iff in Hrk as [H1 H2].
        split; [ apply N.ltb_lt | apply Z.ltb_lt ]; assumption. }
      apply range_disjoint_bytes; [ apply Hr' | apply Hr' | exact Hn | ].
      intros i Hi. specialize (Hb i Hi). unfold proto_disjoint in Hb.
      rewrite forallb_forall in Hb. exact (Hb r Hr).
    Qed.

    (* What mmio_policy gives the universal MMIO contracts. *)
    Lemma mmio_policy_read {entries m acc} {a : Addr} {n : nat} :
      mmio_policy mmioAddrs entries m → withinMMIO a n →
      (bv.unsigned a + Z.of_nat n < 2 ^ Z.of_nat xlenbits)%Z →
      Pmp_access a (bv.of_nat n) entries m acc →
      rx_disjoint a n = true.
    Proof.
      intros [Hb _] [Hn Hw] Hrep Hpmp. unfold rx_disjoint.
      apply range_disjoint_bytes; [ vm_compute; reflexivity | vm_compute; reflexivity | exact Hn | ].
      intros i Hi.
      apply (proj1 (Hb (bv.add a (bv.of_nat i)) acc (Hw i Hi) ltac:(eapply pmp_access_byte; eauto))).
    Qed.

    Lemma mmio_policy_write {entries m acc} {a : Addr} {n : nat} :
      mmio_policy mmioAddrs entries m → withinMMIO a n →
      (bv.unsigned a + Z.of_nat n < 2 ^ Z.of_nat xlenbits)%Z →
      Pmp_access a (bv.of_nat n) entries m acc → Sub_perm Write acc →
      proto_disjoint a n = true ∧ ¬ isShutdownAddr a.
    Proof.
      intros [Hb _] [Hn Hw] Hrep Hpmp Hwr.
      assert (Hbyte : ∀ i, i < n →
                proto_disjoint (bv.add a (bv.of_nat i)) 1 = true ∧
                bv.add a (bv.of_nat i) ≠ mmioShutdownAddr).
      { intros i Hi.
        apply (proj2 (Hb (bv.add a (bv.of_nat i)) acc (Hw i Hi) ltac:(eapply pmp_access_byte; eauto))).
        exact Hwr. }
      split.
      - apply proto_disjoint_bytes; [ exact Hn | ]. intros i Hi. apply (Hbyte i Hi).
      - intros Hsd. destruct (Hbyte 0%nat ltac:(lia)) as [_ Hne]. apply Hne.
        rewrite <- (bv.add_of_nat_0_r a). exact Hsd.
    Qed.

    (* An access the PMP allows that is not entirely MMIO has no MMIO byte. *)
    Lemma mmio_policy_not_within {entries m p} {paddr : Addr} {bytes : nat} :
      mmio_policy mmioAddrs entries m →
      Pmp_access paddr (bv.of_nat bytes) entries m p →
      ¬ withinMMIO paddr bytes → noMMIO paddr bytes.
    Proof.
      intros [_ Hmix] Hpmp Hnw Hrep i Hi Hin.
      apply Hnw. split; first lia.
      intros j Hj. exact (Hmix _ _ _ Hpmp Hrep i j Hi Hj Hin).
    Qed.

    (* PMP entries under which no byte the adversary can access is MMIO
       satisfy the policy. *)
    Lemma mmio_policy_no_mmio_access entries m :
      (∀ a acc, Pmp_access a (bv.of_nat 1) entries m acc → a ∉ mmioAddrs) →
      mmio_policy mmioAddrs entries m.
    Proof.
      intros Hna. split.
      - intros a acc Hm Hp. exfalso. exact (Hna a acc Hp Hm).
      - intros a n acc Hp Hrep i j Hi Hj Him. exfalso.
        apply (Hna (bv.add a (bv.of_nat i)) acc); [ | exact Him ].
        eapply pmp_access_byte; eauto.
    Qed.

    (* Bidirectional version of the Iris lemma *)
    Lemma big_sepL_mono_iff {PROP : bi} {A : Type} (Φ Ψ : nat → A → PROP) (l : list A) :
    (∀ k y, l !! k = Some y → Φ k y ⊣⊢ Ψ k y) →
    ([∗ list] k ↦ y ∈ l, Φ k y) ⊣⊢ [∗ list] k ↦ y ∈ l, Ψ k y.
    Proof.
      intros Hiff.
      iSplit; iApply big_sepL_mono; iIntros; iApply Hiff; auto.
    Qed.

    (* Use knowledge of RAM to extract byte *)
    Lemma interp_addr_access_byte_extr  base :
      base ∈ liveAddrs -> base ∉ mmioAddrs ->
      (interp_addr_access_byte liveAddrs mmioAddrs base ⊢
      ptstoSth base).
    Proof.
      intros Hlive Hnm.
      rewrite /interp_addr_access_byte (decide_False _ _ Hnm) (decide_True _ _ Hlive).
      done.
    Qed.

    (* Inserting a byte is always possible *)
    Lemma interp_addr_access_byte_inj base :
       ptstoSth base -∗ interp_addr_access_byte liveAddrs mmioAddrs base.
    Proof.
      unfold interp_addr_access_byte, ptstoSth, interp_ptsto.
      iIntros "HFalse". iDestruct "HFalse" as (?) "[Hmapsto %HFalse]".
      case_decide.
      - done.
      - case_decide; auto.
    Qed.

    (* Use knowledge of RAM to extract range. A byte in the RAM range is live
       or lies in an MMIO window; noMMIO rules the latter out. *)
    Lemma interp_addr_access_extr base width :
      (Z.of_N minAddr ≤ bv.unsigned base)%Z →
      (bv.unsigned base + Z.of_nat width ≤ Z.of_N maxAddr)%Z →
      (bv.unsigned base + Z.of_nat width < 2 ^ Z.of_nat xlenbits)%Z →
      noMMIO base width →
      interp_addr_access liveAddrs mmioAddrs base width ⊢
      (∃ (w : bv (width * byte)), interp_ptstomem base w).
    Proof.
      intros HminOK HmaxOK Hrep Hnm.
      rewrite interp_ptstomem_big_sepS.
      unfold interp_addr_access, ptstoSthL.
      iApply big_sepL_mono.
      iIntros (k y Hseq) "//".
      pose proof Hseq as Hk. apply bv.lookup_seq in Hk as [Hy Hk].
      assert (Hnmy : y ∉ mmioAddrs) by (rewrite Hy; apply Hnm; [ exact Hrep | lia ]).
      apply list_elem_of_lookup_2 in Hseq.
      apply bv.elem_of_seq_bounds in Hseq; try lia.
      assert (Hram : (Z.of_N minAddr ≤ bv.unsigned y < Z.of_N maxAddr)%Z) by lia.
      destruct (ram_live_or_mmio y Hram) as [Hlive|Hmmio]; last contradiction.
      by iApply (interp_addr_access_byte_extr Hlive Hnmy).
    Qed.

    (* Inserting a range is always possible *)
    Lemma interp_addr_access_inj base width:
      (∃ (w : bv (width * byte)), interp_ptstomem base w) ⊢
      interp_addr_access liveAddrs mmioAddrs base width.
    Proof.
      iIntros "Hint".
      rewrite interp_ptstomem_big_sepS.
      unfold interp_addr_access, ptstoSthL.
      iApply big_sepL_mono; last auto.
      iIntros (? y Hseq) "/=".
      iApply interp_addr_access_byte_inj.
    Qed.

    (* TODO: This lemma is not a special case of the above, because of strange semantics of `Pmp_access`*)
    Lemma interp_pmp_addr_access_without_0 {entries m} base :
      interp_pmp_addr_access liveAddrs mmioAddrs entries m ⊣⊢ interp_pmp_addr_access_without liveAddrs mmioAddrs base 0 entries m.
    Proof. unfold interp_pmp_addr_access_without, interp_addr_access.
           iSplit; iIntros "H".
           - now iIntros "_".
           - now iApply "H".
    Qed.

  End RiscVPmpIrisInstanceProofs.


  Include IrisSignatureRules RiscvPmpBase RiscvPmpSignature RiscvPmpProgram
    RiscvPmpSemantics RiscvPmpProgramLogic RiscvPmpIrisPrelims RiscvPmpIrisBase.
  Include IrisAdequacy RiscvPmpBase RiscvPmpSignature RiscvPmpProgram
    RiscvPmpSemantics RiscvPmpProgramLogic RiscvPmpIrisPrelims RiscvPmpIrisBase RiscvPmpIrisAdeqParameters.

  Lemma gprs_equiv `{sailGS Σ, iostateG IOState Σ} : ∀ {Σ} (ι : Valuation Σ) (exclude : gset (Reg ty_xlenbits)),
      interp_gprs exclude ⊣⊢
        asn.interpret (asn_regs_ptsto exclude) ι.
  Proof.
    iIntros (? ι exclude).
    unfold interp_gprs, asn_regs_ptsto, asn_and_regs.
    remember (elements (GPRS ∖ exclude)) as l eqn:El.
    assert (Hdup: NoDup l) by (subst; apply NoDup_elements).
    assert (Hl: list_to_set l = GPRS ∖ exclude) by (subst; apply list_to_set_elements_L).
    rewrite <- Hl.
    rewrite big_sepS_list_to_set; last auto.
    clear El Hdup Hl.
    iInduction l as [|gpr gprs] "IH";
      iSplit; iIntros "H"; simpl; auto.
    - iDestruct "H" as "($ & H)".
      now iApply ("IH" with "H").
    - iDestruct "H" as "($ & H)".
      now iApply ("IH" with "H").
  Qed.

End RiscvPmpIrisInstance.
