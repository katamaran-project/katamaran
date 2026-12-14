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

From Stdlib Require Import
     ZArith.ZArith
     Lists.List
     Strings.String.
From Katamaran Require Import
     Base
     Bitvector
     SmallStep.Step
     RiscvPmp.GVT.PmpCheck
     RiscvPmp.GVT.Spec
     RiscvPmp.GVT.TotalVerifier
     RiscvPmp.GVT.IrisModel
     RiscvPmp.GVT.IrisInstance
     RiscvPmp.GVT.Machine
     RiscvPmp.GVT.Logic
     RiscvPmp.GVT.trace
     RiscvPmp.iostate
     RiscvPmp.GVT.Sig
     RiscvPmp.GVT.Target
     RiscvPmp.GVT.StopButtonSMode.Kernel
     RiscvPmp.GVT.StopButtonSMode.BlockVerification.
From Katamaran Require
     RiscvPmp.GVT.Contracts
     RiscvPmp.GVT.LoopVerification
     RiscvPmp.GVT.Model.
From iris.base_logic Require lib.gen_heap lib.iprop invariants.
From iris.bi Require interface big_op.
From iris.algebra Require dfrac big_op.
From iris.program_logic Require weakestpre adequacy.
From iris.proofmode Require string_ident proofmode.
From stdpp Require namespaces.

Import RiscvPmpProgram.

Set Implicit Arguments.
Import ctx.resolution.
Import ctx.notations.
Import env.notations.
Import ListNotations.
Open Scope ctx_scope.

Module inv := invariants.

Import iris.program_logic.weakestpre.
Import iris.proofmode.proofmode.

Import MicroSail.ShallowExecutor.

Import RiscvPmp.GVT.Contracts.
Import RiscvPmpIrisPrelims RiscvPmpIrisBase.
Import RiscvPmpIrisInstancePredicates.
Import RiscvPmpIrisInstance.
Import RiscvPmpBlockVerifSpec.
Import RiscvPmpIrisInstanceWithContracts.
Import RiscvPmpShallowExec.

(* Safety and end-to-end theorem for the S-mode StopButton femtokernel.

   To be ported from examples/GVT/StopButtonUMode.v, after Section FemtoKernel:
   - advAddrs / liveAddrs and the PMP lemmas (adv_in_pmp, pmp_in_adv,
     memAdv_pmpPolicy),
   - femtokernel_handler_safe*, femtokernel_init_safe (loop verification),
   - memory splitting (intro_ptsto*, femtokernel_splitMemory) and
     femtokernel_endToEnd. *)

(* ------------------------------------------------------------------------ *)
(* Composition infrastructure                                               *)
(* ------------------------------------------------------------------------ *)

(* Finite sets of registers as lists, for subset goals and for the big
     separating conjunctions over pinned registers. From
     StopButtonUMode.v. *)
  Ltac set_to_list s l Hl Hel :=
    remember (elements s) as l eqn:Hel;
    assert (Hl : list_to_set l = s) by (subst; apply list_to_set_elements_L).

  Ltac set_subseteq_to_list :=
    match goal with
    | |- ?s1 ⊆@{gset _} ?s2 =>
        let l1 := fresh "l" in
        let l2 := fresh "l" in
        let Hl1 := fresh "Hl" in
        let Hl2 := fresh "Hl" in
        let Hel1 := fresh "Hel" in
        let Hel2 := fresh "Hel" in
        set_to_list s1 l1 Hl1 Hel1;
        set_to_list s2 l2 Hl2 Hel2;
        vm_compute in Hel1;
        vm_compute in Hel2;
        rewrite <- Hl1, <- Hl2;
        apply list_to_set_subseteq;
        rewrite Hel1 Hel2
    end.

  Ltac solve_elem_of :=
    repeat (try apply list_elem_of_here;
            try apply list_elem_of_further).

  Ltac solve_list_subseteq :=
    repeat
      match goal with
      | |- []%list ⊆ ?l =>
          apply list_subseteq_nil
      | |- ?l1 ⊆ ?l2 =>
          apply list_subseteq_cons_iff
      | |- ?P ∧ ?q =>
          split
      | |- ?e ∈ ?l =>
          solve_elem_of
      end.

  Ltac solve_subseteq :=
    set_subseteq_to_list;
    solve_list_subseteq.

  Ltac reduce_big_sepS_big_sepL :=
    repeat
      match goal with
      | |- context[big_opS ?op ?f ?s] =>
          let l := fresh "l" in
          let Hl := fresh "Hl" in
          let Hel := fresh "Hel" in
          set_to_list s l Hl Hel;
          rewrite <- Hl;
          assert (Hdup : NoDup l) by (subst; apply NoDup_elements);
          rewrite (big_sepS_list_to_set _ _ Hdup);
          vm_compute in Hel;
          rewrite Hel
      end.

  (* The pinned sets of the handler's contexts are register sets. Ltac
     definitions stay at the top level: in a section they would end with
     it. *)
  Goal {[x1; x2; x31; x10]} ⊆ GPRS.
  Proof. solve_subseteq. Qed.

  (* The blocks are non-empty, as WP_loop_semTripleBlock_later needs. *)
  Goal filter_AST femtokernel_virqhead_gen ≠ []%list.
  Proof. vm_compute. discriminate. Qed.

(* ------------------------------------------------------------------------ *)
(* __skip_done: the parcel at mepc                                          *)
(* ------------------------------------------------------------------------ *)

(* A boolean bitvector comparison in the goal: split on it and state the
   outcome in unsigned integers; constants (terms without v) are computed,
   v + 2 is rewritten with Hv2. Branches the facts rule out close by lia. *)
Ltac unsigned_consts v E :=
  repeat match type of E with
    | context [ bv.unsigned ?c ] =>
        lazymatch c with
        | context [ v ] => fail
        | _ => let z := eval vm_compute in (bv.unsigned c) in
               change (bv.unsigned c) with z in E
        end
    end.

Ltac bv_cmp_destruct v Hv2 :=
  match goal with
  | |- context [ bv.uleb ?x ?y ] =>
      let E := fresh "E" in
      destruct (bv.uleb x y) eqn:E;
      [ apply bv.uleb_ule, bv.ule_iff_unsigned_le in E
      | apply bv.uleb_ugt, bv.ult_iff_unsigned_lt in E ];
      try rewrite Hv2 in E; unsigned_consts v E; try (exfalso; lia)
  | |- context [ bv.ultb ?x ?y ] =>
      let E := fresh "E" in
      destruct (bv.ultb x y) eqn:E;
      [ apply bv.ultb_ult, bv.ult_iff_unsigned_lt in E
      | apply bv.ultb_uge, bv.ule_iff_unsigned_le in E ];
      try rewrite Hv2 in E; unsigned_consts v E; try (exfalso; lia)
  end.

Section SkipParcel.
  Import bv.notations.

  (* The low bit is clear: the address is even. *)
  Lemma land1_even (v : bv 32) : bv.land v [bv 1] = [bv 0] -> ∃ k, bv.unsigned v = (2 * k)%Z.
  Proof.
    revert v. intros v H. revert H.
    destruct (bv.view v) as [b r]. intros H.
    change (@bv.mk 32 1 I) with (@bv.cons 31 true bv.zero) in H.
    rewrite bv.land_cons bv.land_zero_r in H.
    destruct b.
    - exfalso. vm_compute in H. discriminate H.
    - exists (bv.unsigned r). rewrite bv.unsigned_cons. cbn [Z.b2z]. lia.
  Qed.

  (* The model's bounds (Kernel.v): adversary ROM [0x18000, 0x1c000),
     kernel RAM [0x1c000, 0x20000), adversary RAM [0x20000, 0x24000). *)
  Lemma skip_bounds :
    (Z.of_N adv_addr = 0x18000 ∧ Z.of_N kernel_ram_start_addr = 0x1c000 ∧
     Z.of_N adv_ram_addr = 0x20000 ∧ Z.of_N ram_end_addr = 0x24000 ∧
     Z.of_N maxAddr = 0x24000 ∧ Z.of_N minAddr = 0x14000)%Z.
  Proof. repeat split; vm_compute; reflexivity. Qed.

  (* S-mode may read an even halfword in adversary ROM or RAM: entry 11
     resp. 14 of smode_pmpentries matches, every entry before it misses. *)
  Lemma smode_parcel_pmp (v : bv 32) (k : Z) :
    bv.unsigned v = (2 * k)%Z ->
    ((0x18000 <= bv.unsigned v < 0x1c000) ∨ (0x20000 <= bv.unsigned v < 0x24000))%Z ->
    Pmp_access v (bv.of_nat 2) smode_pmpentries User Read.
  Proof.
    intros Hk Hr.
    assert (Hv2 : bv.unsigned (bv.add v (bv.of_nat 2)) = (bv.unsigned v + 2)%Z).
    { rewrite <- bv.unsigned_add_small; [ reflexivity | ].
      change (bv.unsigned (@bv.of_nat 32 2)) with 2%Z.
      change (2 ^ Z.of_nat 32)%Z with 4294967296%Z. lia. }
    unfold Pmp_access, Gen_Pmp_access, pmp_check_aux, smode_pmpentries.
    cbv [pmp_check_rec pmp_match_entry pmp_addr_range pmp_match_addr].
    cbn - [bv.uleb bv.ultb bv.add bv.unsigned bv.of_nat].
    destruct Hr as [Hr|Hr];
      repeat (bv_cmp_destruct v Hv2; cbn - [bv.uleb bv.ultb bv.add bv.unsigned bv.of_nat]);
      first [ reflexivity | (vm_compute; reflexivity) | (exfalso; lia) ].
  Qed.


  (* The bounds of an in_range fact as literals, comparisons left alone. *)
  Local Ltac range_lits H :=
    lazymatch type of H with
    | (Z.of_N ?lo <= ?x < Z.of_N ?hi)%Z =>
        let l := eval vm_compute in (Z.of_N lo) in
        let h := eval vm_compute in (Z.of_N hi) in
        change (l <= x < h)%Z in H
    end.

  (* Adversary ROM and adversary RAM hold no MMIO window: the device window
     ends below RAM, and the windows inside RAM lie in kernel RAM. *)
  Lemma adv_not_mmio (a : Addr) :
    ((0x18000 <= bv.unsigned a < 0x1c000) ∨ (0x20000 <= bv.unsigned a < 0x24000))%Z ->
    a ∉ mmioAddrs.
  Proof.
    intros Hr Hm. apply elem_of_mmioAddrs in Hm. unfold is_mmio, in_ram_window in Hm.
    remember (bv.unsigned a) as ua eqn:Hua.
    apply orb_true_iff in Hm as [Hm|Hm].
    - apply in_range_bounds in Hm. rewrite <- Hua in Hm. range_lits Hm. lia.
    - apply existsb_exists in Hm as [r [Hin Hm]].
      apply in_range_bounds in Hm. rewrite <- Hua in Hm.
      cbn in Hin. destruct Hin as [<-|[<-|[<-|[]]]]; range_lits Hm; lia.
  Qed.

  (* What the checks' fall-throughs give __skip_read: the parcel facts of
     its precondition, and the PMP access to borrow the halfword with. *)
  Lemma skip_parcel_facts (v : bv 32) :
    bv.land v [bv 1] = [bv 0] ->
    ((bv.ule (bv.of_N adv_addr) v ∧ bv.ult v (bv.of_N kernel_ram_start_addr)) ∨
     (bv.ule (bv.of_N adv_ram_addr) v ∧ bv.ult v (bv.of_N ram_end_addr))) ->
    ∃ k, bv.unsigned v = (2 * k)%Z ∧
      (Z.of_N adv_addr <= bv.unsigned v)%Z ∧
      (bv.unsigned v + 2 <= Z.of_N maxAddr)%Z ∧
      (Z.of_N minAddr <= bv.unsigned v)%Z ∧
      Pmp_access v (bv.of_nat 2) smode_pmpentries User Read ∧
      noMMIO v 2.
  Proof.
    intros Hev Hr. destruct (land1_even Hev) as [k Hk]. exists k.
    pose proof skip_bounds as (Ea & Ek & Er & Ee & Em & Emin).
    setoid_rewrite bv.ule_iff_unsigned_le in Hr.
    setoid_rewrite bv.ult_iff_unsigned_lt in Hr.
    change (bv.unsigned (bv.of_N ?y)) with (Z.of_N y) in Hr.
    assert (Hr' : ((0x18000 <= bv.unsigned v < 0x1c000) ∨
                   (0x20000 <= bv.unsigned v < 0x24000))%Z) by lia.
    split; [ exact Hk | ]. split; [ lia | ]. split; [ lia | ]. split; [ lia | ].
    split; [ apply smode_parcel_pmp with k; [ apply Hk | apply Hr' ] | ].
    (* the two bytes stay in the same region: v is even *)
    intros Hrep i Hi. apply adv_not_mmio. change xlenbits with 32%nat in *.
    assert (Hof : bv.unsigned (@bv.of_nat 32 i) = Z.of_nat i).
    { rewrite <- bv.of_Z_nat. symmetry. apply bv.unsigned_of_Z_small.
      change (2 ^ Z.of_nat 32)%Z with 4294967296%Z. lia. }
    rewrite <- bv.unsigned_add_small; rewrite Hof; [ lia | ].
    change (2 ^ Z.of_nat 32)%Z with 4294967296%Z. lia.
  Qed.
End SkipParcel.

(* ------------------------------------------------------------------------ *)
(* The adversary's memory under smode_pmpentries                            *)
(* ------------------------------------------------------------------------ *)

(* What S-mode can reach. An access the PMP allows lies inside one entry
   (pmp_check_rec_regions); for smode_pmpentries the entries S-mode can use
   are the device window (writable only below the virtio slots), adversary
   ROM, the two MMIO windows iostate and LED word (read-only), and adversary
   RAM (smode_access_cases). Everything else follows from that by
   arithmetic: mmio_policy for smode_pmpentries, and that every non-MMIO
   byte S-mode can access is adversary ROM or RAM. *)

(* The regions of a TOR entry list: each entry with the bound before it. *)
Fixpoint pmp_regions (lo : Xlenbits) (es : list PmpEntryCfg) : list (Pmpcfg_ent * Xlenbits * Xlenbits) :=
  match es with
  | [] => []
  | (cfg, hi) :: es => (cfg, lo, hi) :: pmp_regions hi es
  end%list.

Section AdvMemoryPure.
  Import bv.notations.

  (* Below Machine, an access the PMP allows matches one entry entirely and
     that entry permits it. *)
  Lemma pmp_check_rec_regions (Q : Prop) (a w lo : Xlenbits) (es : list PmpEntryCfg)
    (p : Privilege) (acc : AccessType) :
    p ≠ Machine →
    Forall (λ r : Pmpcfg_ent * Xlenbits * Xlenbits,
              pmp_match_addr a w (pmp_addr_range r.1.1 r.2 r.1.2) = PMP_Match →
              decide_access_pmp_perm acc (pmp_get_perms r.1.1 p) = true → Q)
           (pmp_regions lo es) →
    pmp_check_rec a w lo es p acc = true → Q.
  Proof.
    intros Hp. revert lo. induction es as [|[cfg hi] es IH]; intros lo HF Hc.
    - cbn in Hc. destruct p; try discriminate Hc. exfalso. apply Hp. reflexivity.
    - cbn [pmp_regions] in HF.
      pose proof (Forall_inv HF) as Hhd. pose proof (Forall_inv_tail HF) as Htl.
      cbn [pmp_check_rec] in Hc. unfold pmp_match_entry in Hc. cbv beta zeta in Hc.
      destruct (pmp_match_addr a w (pmp_addr_range cfg hi lo)) eqn:E.
      all: first [ discriminate Hc | exact (Hhd E Hc) | exact (IH hi Htl Hc) ].
  Qed.

  Lemma pmp_match_addr_Match_bounds (a w lo hi : Xlenbits) :
    pmp_match_addr a w (Some (lo, hi)) = PMP_Match →
    (bv.unsigned lo <= bv.unsigned a)%Z ∧ (bv.unsigned (bv.add a w) <= bv.unsigned hi)%Z.
  Proof.
    unfold pmp_match_addr. cbv beta iota.
    destruct (bv.ultb hi lo); [ intros Hc; discriminate Hc | ].
    destruct (bv.uleb (bv.add a w) lo || bv.uleb hi a)%bool; [ intros Hc; discriminate Hc | ].
    destruct (bv.uleb lo a) eqn:E1; [ | intros Hc; discriminate Hc ].
    destruct (bv.uleb (bv.add a w) hi) eqn:E2; [ | intros Hc; discriminate Hc ].
    intros _. split.
    - apply bv.ule_iff_unsigned_le, bv.uleb_ule. exact E1.
    - apply bv.ule_iff_unsigned_le, bv.uleb_ule. exact E2.
  Qed.

  Lemma unsigned_add_of_nat {a : Addr} {i : nat} :
    (bv.unsigned a + Z.of_nat i < 2 ^ Z.of_nat xlenbits)%Z →
    bv.unsigned (bv.add a (bv.of_nat i)) = (bv.unsigned a + Z.of_nat i)%Z.
  Proof.
    intros Hrep. pose proof (bv.unsigned_bounds a).
    assert (Hof : bv.unsigned (@bv.of_nat xlenbits i) = Z.of_nat i).
    { rewrite <- bv.of_Z_nat. symmetry. apply bv.unsigned_of_Z_small. lia. }
    rewrite <- bv.unsigned_add_small; rewrite Hof; [ reflexivity | lia ].
  Qed.

  Definition acc_ro (acc : AccessType) : Prop := Sub_perm Write acc → False.

  (* Where an access S-mode may make lies. *)
  Lemma smode_access_cases {a : Addr} {n : nat} {acc : AccessType} :
    (bv.unsigned a + Z.of_nat n < 2 ^ Z.of_nat xlenbits)%Z →
    Pmp_access a (bv.of_nat n) smode_pmpentries User acc →
    (bv.unsigned a + Z.of_nat n <= 0xe000)%Z
    ∨ ((bv.unsigned a + Z.of_nat n <= 0x14000)%Z ∧ acc_ro acc)
    ∨ (0x18000 <= bv.unsigned a ∧ bv.unsigned a + Z.of_nat n <= 0x1c000)%Z
    ∨ ((0x1c000 <= bv.unsigned a)%Z ∧ (bv.unsigned a + Z.of_nat n <= 0x1c008)%Z ∧ acc_ro acc)
    ∨ (0x20000 <= bv.unsigned a ∧ bv.unsigned a + Z.of_nat n <= 0x24000)%Z.
  Proof.
    intros Hrep Hp.
    pose proof (unsigned_add_of_nat Hrep) as Hadd.
    unfold Pmp_access, Gen_Pmp_access, pmp_check_aux in Hp.
    apply (@pmp_check_rec_regions _ a (bv.of_nat n) bv.zero smode_pmpentries User acc);
      [ discriminate | | exact Hp ].
    unfold smode_pmpentries. cbn [pmp_regions].
    repeat apply List.Forall_cons; try apply List.Forall_nil.
    all: cbv beta; cbn [fst snd]; intros Hm Hperm; destruct acc; vm_compute in Hperm; try discriminate Hperm.
    all: unfold pmp_addr_range in Hm;
         cbn [A smode_cfg_rwx smode_cfg_rx smode_cfg_none default_pmpcfg_ent] in Hm.
    all: apply pmp_match_addr_Match_bounds in Hm as [Hlo Hhi];
         rewrite Hadd in Hhi; unsigned_consts a Hlo; unsigned_consts a Hhi.
    all: first [ left; lia
               | right; left; split; [ lia | intros Hw; vm_compute in Hw; discriminate Hw ]
               | right; right; left; lia
               | right; right; right; left;
                 split; [ lia | split; [ lia | intros Hw; vm_compute in Hw; discriminate Hw ] ]
               | right; right; right; right; lia ].
  Qed.

  (* A one-byte access the PMP allows does not wrap around: the last address
     matches no entry. *)
  Lemma smode_access_fits1 (a : Addr) (acc : AccessType) :
    Pmp_access a (bv.of_nat 1) smode_pmpentries User acc →
    (bv.unsigned a + Z.of_nat 1 < 2 ^ Z.of_nat xlenbits)%Z.
  Proof.
    intros Hp. pose proof (bv.unsigned_bounds a) as Hb.
    assert (Hx : (2 ^ Z.of_nat xlenbits = 4294967296)%Z) by reflexivity.
    destruct (Z_lt_le_dec (bv.unsigned a + Z.of_nat 1) (2 ^ Z.of_nat xlenbits)) as [Hl|Hge];
      first exact Hl.
    exfalso.
    assert (Hua : bv.unsigned a = 4294967295%Z) by lia.
    rewrite <- (@bv.of_Z_unsigned _ a), Hua in Hp.
    vm_compute in Hp. discriminate Hp.
  Qed.

  (* Membership by bounds. *)
  Lemma device_mmio (a : Addr) : (bv.unsigned a < 0x14000)%Z → a ∈ mmioAddrs.
  Proof.
    intros H. apply elem_of_mmioAddrs. unfold is_mmio. apply orb_true_iff. left.
    apply in_range_bounds. pose proof (bv.unsigned_bounds a).
    assert (E1 : Z.of_N mmioDevRange.1 = 0%Z) by reflexivity.
    assert (E2 : Z.of_N (mmioDevRange.1 + mmioDevRange.2) = 0x14000%Z) by reflexivity.
    rewrite E1 E2. lia.
  Qed.

  Lemma window_mmio (a : Addr) : (0x1c000 <= bv.unsigned a < 0x1c008)%Z → a ∈ mmioAddrs.
  Proof.
    intros H. apply elem_of_mmioAddrs. unfold is_mmio, in_ram_window. apply orb_true_iff. right.
    apply existsb_exists.
    destruct (Z.lt_ge_cases (bv.unsigned a) 0x1c004) as [Hl|Hl].
    - exists ioRegRange. split; [ cbn; left; reflexivity | ].
      cbv beta. apply in_range_bounds.
      assert (E1 : Z.of_N ioRegRange.1 = 0x1c000%Z) by reflexivity.
      assert (E2 : Z.of_N (ioRegRange.1 + ioRegRange.2) = 0x1c004%Z) by reflexivity.
      rewrite E1 E2. lia.
    - exists Target.io_led_range. split; [ cbn; right; left; reflexivity | ].
      cbv beta. apply in_range_bounds.
      assert (E1 : Z.of_N Target.io_led_range.1 = 0x1c004%Z) by reflexivity.
      assert (E2 : Z.of_N (Target.io_led_range.1 + Target.io_led_range.2) = 0x1c008%Z) by reflexivity.
      rewrite E1 E2. lia.
  Qed.

  Definition advRomAddrs : list Addr :=
    bv.seq (bv.of_N adv_addr) (Z.of_N (kernel_ram_start_addr - adv_addr)).
  Definition advRamAddrs : list Addr :=
    bv.seq (bv.of_N adv_ram_addr) (Z.of_N (ram_end_addr - adv_ram_addr)).

  Lemma in_advRom (a : Addr) : (0x18000 <= bv.unsigned a < 0x1c000)%Z → a ∈ advRomAddrs.
  Proof.
    intros H. unfold advRomAddrs.
    apply bv.elem_of_seq_bounds; [ vm_compute; discriminate | ].
    assert (E1 : bv.unsigned (@bv.of_N xlenbits adv_addr) = 0x18000%Z) by reflexivity.
    assert (E2 : Z.of_N (kernel_ram_start_addr - adv_addr) = 0x4000%Z) by reflexivity.
    rewrite E1 E2. lia.
  Qed.

  Lemma in_advRam (a : Addr) : (0x20000 <= bv.unsigned a < 0x24000)%Z → a ∈ advRamAddrs.
  Proof.
    intros H. unfold advRamAddrs.
    apply bv.elem_of_seq_bounds; [ vm_compute; discriminate | ].
    assert (E1 : bv.unsigned (@bv.of_N xlenbits adv_ram_addr) = 0x20000%Z) by reflexivity.
    assert (E2 : Z.of_N (ram_end_addr - adv_ram_addr) = 0x4000%Z) by reflexivity.
    rewrite E1 E2. lia.
  Qed.

  Lemma range_disjoint_of (r : N * N) (a : Addr) (n : nat) :
    (Z.of_N (r.1 + r.2) <= bv.unsigned a ∨ bv.unsigned a + Z.of_nat n <= Z.of_N r.1)%Z →
    range_disjoint r a n = true.
  Proof.
    intros [H|H]; unfold range_disjoint; apply orb_true_iff; [ left | right ];
      apply Z.leb_le; exact H.
  Qed.

  Lemma rx_disjoint_of (a : Addr) :
    (bv.unsigned a + 1 <= 0x1f000 ∨ 0x1f001 <= bv.unsigned a)%Z → rx_disjoint a 1 = true.
  Proof.
    intros H. unfold rx_disjoint. apply range_disjoint_of.
    assert (E1 : Z.of_N rxByteRange.1 = 0x1f000%Z) by reflexivity.
    assert (E2 : Z.of_N (rxByteRange.1 + rxByteRange.2) = 0x1f001%Z) by reflexivity.
    rewrite E1 E2. lia.
  Qed.

  Lemma proto_disjoint_of (a : Addr) :
    (bv.unsigned a + 1 <= 0x1c000 ∨ 0x1f001 <= bv.unsigned a)%Z → proto_disjoint a 1 = true.
  Proof.
    intros H. unfold proto_disjoint, ioProtoRanges, Target.led_ranges. cbn [forallb app].
    apply andb_true_iff; split; [ | apply andb_true_iff; split; [ | apply andb_true_iff; split; [ | reflexivity ] ] ];
      apply range_disjoint_of.
    - assert (E1 : Z.of_N ioRegRange.1 = 0x1c000%Z) by reflexivity.
      assert (E2 : Z.of_N (ioRegRange.1 + ioRegRange.2) = 0x1c004%Z) by reflexivity.
      rewrite E1 E2. lia.
    - assert (E1 : Z.of_N Target.io_led_range.1 = 0x1c004%Z) by reflexivity.
      assert (E2 : Z.of_N (Target.io_led_range.1 + Target.io_led_range.2) = 0x1c008%Z) by reflexivity.
      rewrite E1 E2. lia.
    - assert (E1 : Z.of_N rxByteRange.1 = 0x1f000%Z) by reflexivity.
      assert (E2 : Z.of_N (rxByteRange.1 + rxByteRange.2) = 0x1f001%Z) by reflexivity.
      rewrite E1 E2. lia.
  Qed.

  Lemma not_shutdown_of (a : Addr) : bv.unsigned a ≠ 0x13ffc%Z → a ≠ mmioShutdownAddr.
  Proof. intros H ->. apply H. reflexivity. Qed.

  (* mmio_policy for smode_pmpentries. *)
  Lemma smode_byte_policy (a : Addr) (acc : AccessType) :
    Pmp_access a (bv.of_nat 1) smode_pmpentries User acc →
    rx_disjoint a 1 = true ∧
    (Sub_perm Write acc → proto_disjoint a 1 = true ∧ a ≠ mmioShutdownAddr).
  Proof.
    intros Hp. pose proof (smode_access_fits1 Hp) as Hrep.
    destruct (smode_access_cases Hrep Hp) as [H|[[H Hro]|[H|[[H1 [H2 Hro]]|H]]]];
      split; try (apply rx_disjoint_of; lia).
    - intros _. split; [ apply proto_disjoint_of; lia | apply not_shutdown_of; lia ].
    - intros Hw. exfalso. exact (Hro Hw).
    - intros _. split; [ apply proto_disjoint_of; lia | apply not_shutdown_of; lia ].
    - intros Hw. exfalso. exact (Hro Hw).
    - intros _. split; [ apply proto_disjoint_of; lia | apply not_shutdown_of; lia ].
  Qed.

  Lemma smode_no_mixing (a : Addr) (n : nat) (acc : AccessType) :
    Pmp_access a (bv.of_nat n) smode_pmpentries User acc →
    (bv.unsigned a + Z.of_nat n < 2 ^ Z.of_nat xlenbits)%Z →
    ∀ (i j : nat), (i < n)%nat → (j < n)%nat →
      bv.add a (bv.of_nat i) ∈ mmioAddrs → bv.add a (bv.of_nat j) ∈ mmioAddrs.
  Proof.
    intros Hp Hrep i j Hi Hj Hin.
    assert (Ui : bv.unsigned (bv.add a (bv.of_nat i)) = (bv.unsigned a + Z.of_nat i)%Z)
      by (apply unsigned_add_of_nat; lia).
    assert (Uj : bv.unsigned (bv.add a (bv.of_nat j)) = (bv.unsigned a + Z.of_nat j)%Z)
      by (apply unsigned_add_of_nat; lia).
    destruct (smode_access_cases Hrep Hp) as [H|[[H _]|[H|[[H1 [H2 _]]|H]]]].
    - apply device_mmio. rewrite Uj. lia.
    - apply device_mmio. rewrite Uj. lia.
    - exfalso. apply (@adv_not_mmio (bv.add a (bv.of_nat i))); [ rewrite Ui; lia | exact Hin ].
    - apply window_mmio. rewrite Uj. lia.
    - exfalso. apply (@adv_not_mmio (bv.add a (bv.of_nat i))); [ rewrite Ui; lia | exact Hin ].
  Qed.

  Lemma smode_mmio_policy : mmio_policy mmioAddrs smode_pmpentries User.
  Proof.
    split.
    - intros a acc _ Hp. exact (smode_byte_policy Hp).
    - intros a n acc Hp Hrep. exact (smode_no_mixing Hp Hrep).
  Qed.

  (* A non-MMIO byte S-mode can access is adversary ROM or RAM. *)
  Lemma smode_byte_adv (a : Addr) (acc : AccessType) :
    Pmp_access a (bv.of_nat 1) smode_pmpentries User acc → a ∉ mmioAddrs →
    a ∈ advRomAddrs ∨ a ∈ advRamAddrs.
  Proof.
    intros Hp Hm. pose proof (smode_access_fits1 Hp) as Hrep.
    destruct (smode_access_cases Hrep Hp) as [H|[[H _]|[H|[[H1 [H2 _]]|H]]]].
    - exfalso. apply Hm. apply device_mmio. lia.
    - exfalso. apply Hm. apply device_mmio. lia.
    - left. apply in_advRom. lia.
    - exfalso. apply Hm. apply window_mmio. lia.
    - right. apply in_advRam. lia.
  Qed.

  Lemma filter_all_addrs_perm (l : list Addr) :
    NoDup l → filter (λ a, a ∈ l) all_addrs ≡ₚ l.
  Proof.
    intros Hl. apply NoDup_Permutation.
    - apply NoDup_filter. rewrite all_addrs_eq. apply bv.NoDup_seq.
      pose proof (Z.pow_nonneg 2 (Z.of_nat xlenbits)). lia.
    - exact Hl.
    - intros x. rewrite list_elem_of_filter.
      split; [ by intros [? ?] | intros Hx; split; [ exact Hx | apply addr_in_all_addrs ] ].
  Qed.

  Lemma NoDup_advRom : NoDup advRomAddrs.
  Proof. apply bv.NoDup_seq. now compute. Qed.
  Lemma NoDup_advRam : NoDup advRamAddrs.
  Proof. apply bv.NoDup_seq. now compute. Qed.
End AdvMemoryPure.

Section AdvMemory.
  Context `{sg : sailGS Σ} {rG : iostateG IOState Σ}.

  Lemma big_sepL_if_filter {A : Type} (l : list A) (φ : A → Prop) `{∀ x, Decision (φ x)}
    (Φ : A → iProp Σ) :
    ([∗ list] x ∈ l, if decide (φ x) then Φ x else True) ⊣⊢ [∗ list] x ∈ filter φ l, Φ x.
  Proof.
    induction l as [|x l IH]; first done.
    rewrite filter_cons big_sepL_cons.
    destruct (decide (φ x)); rewrite IH.
    - by rewrite big_sepL_cons.
    - iSplit; [ iIntros "[_ H]"; iExact "H" | iIntros "H"; iSplitR; [ done | iExact "H" ] ].
  Qed.

  (* One address: its share of adversary ROM and RAM gives the adversary's
     view of it. *)
  Lemma adv_byte (a : Addr) :
    ((if decide (a ∈ advRomAddrs) then ptstoSth a else True) ∗
     (if decide (a ∈ advRamAddrs) then ptstoSth a else True))%I ⊢
    (⌜∃ p, Pmp_access a (bv.of_nat 1) smode_pmpentries User p⌝ -∗
       interp_addr_access_byte liveAddrs mmioAddrs a).
  Proof.
    assert (Hdm : a ∈ mmioAddrs ∨ a ∉ mmioAddrs) by (destruct (decide (a ∈ mmioAddrs)); auto).
    assert (Hdl : a ∈ liveAddrs ∨ a ∉ liveAddrs) by (destruct (decide (a ∈ liveAddrs)); auto).
    destruct Hdm as [Hm|Hm].
    { rewrite /interp_addr_access_byte (decide_True _ _ Hm). iIntros "_ _". done. }
    destruct Hdl as [Hl|Hl].
    2: { rewrite /interp_addr_access_byte (decide_False _ _ Hm) (decide_False _ _ Hl).
         iIntros "_ _". done. }
    rewrite /interp_addr_access_byte (decide_False _ _ Hm) (decide_True _ _ Hl).
    iIntros "[Hrom Hram] [%p %Hp]".
    destruct (smode_byte_adv Hp Hm) as [Hr|Hr].
    - iEval (rewrite (decide_True _ _ Hr)) in "Hrom". iExact "Hrom".
    - iEval (rewrite (decide_True _ _ Hr)) in "Hram". iExact "Hram".
  Qed.

  (* The adversary's memory at the first mret: adversary ROM and RAM, the
     MMIO policy of smode_pmpentries and the IO invariant. *)
  Lemma memAdv_pmpPolicy :
    interp_mmio_trace_state_inv ∗ ptstoSthL advRomAddrs ∗ ptstoSthL advRamAddrs ⊢
      interp_pmp_addr_access liveAddrs mmioAddrs smode_pmpentries User.
  Proof.
    rewrite /ptstoSthL
      -(big_opL_permutation _ _ _ (filter_all_addrs_perm NoDup_advRom))
      -(big_opL_permutation _ _ _ (filter_all_addrs_perm NoDup_advRam))
      -!big_sepL_if_filter.
    iIntros "(#Hinv & Hrom & Hram)".
    unfold interp_pmp_addr_access.
    iSplitL "Hrom Hram"; last (iSplitR; [ iPureIntro; exact smode_mmio_policy | iExact "Hinv" ]).
    iPoseProof (big_sepL_sep_2 with "Hrom Hram") as "H".
    iApply (big_sepL_mono with "H"). iIntros (k a _) "Ha".
    iApply (adv_byte with "Ha").
  Qed.
End AdvMemory.

(* The pinned sets around virtio_btn_handle_byte's return: the decoder
   pins ra (x1), the loop tail does not. *)
Lemma regs_tail_sub1 : ({[x1; x2; x31; x6]} : gset (Reg ty_xlenbits)) ⊆ GPRS.
Proof. solve_subseteq. Qed.
Lemma regs_tail_sub2 : ({[x2; x31; x6]} : gset (Reg ty_xlenbits)) ⊆ GPRS.
Proof. solve_subseteq. Qed.

Lemma regs_tail_diff :
  ({[x1; x2; x31; x6]} : gset (Reg ty_xlenbits)) ∖ {[x2; x31; x6]} = {[x1]}.
Proof.
  apply leibniz_equiv. intros r.
  rewrite elem_of_difference !elem_of_union !elem_of_singleton.
  split; intros H; intuition (try (subst; discriminate)).
Qed.

(* ------------------------------------------------------------------------ *)
(* The handler: code, data, and its two ends                                *)
(* ------------------------------------------------------------------------ *)

Section HandlerEnds.
  Context `{sg : sailGS Σ} {rG : iostateG IOState Σ}.

  Import LoopVerification.
  Import ArchState (ArchState).
  Import asn.notations.

  (* mmioAddrs is a list of ~80000 addresses (Base.v): cbn must not build it. *)
  Local Opaque mmioAddrs.

  (* Every handler block at its address. sbi_time_block1 is verified in two
     pieces (Handler.v); the code is owned in the same two pieces. *)
  Definition femtokernel_handler_blocks : list (N * Block) :=
    [ (handler_block0_addr, femtokernel_handler0_gen);
      (handler_block1_addr, femtokernel_handler1_gen);
      (handler_block2_addr, femtokernel_handler2_gen);
      (handler_block3_addr, femtokernel_handler3_gen);
      (isr_block0_addr, femtokernel_isr0_gen);
      (isr_block1_addr, femtokernel_isr1_gen);
      (isr_block2_addr, femtokernel_isr2_gen);
      (isr_block3_addr, femtokernel_isr3_gen);
      (mtip_addr, femtokernel_mtip_gen);
      (forward_s_mode_addr, femtokernel_fwd_gen);
      (sbi_ecall_block0_addr, femtokernel_sbi0_gen);
      (sbi_ecall_block1_addr, femtokernel_sbi1_gen);
      (sbi_ecall_block2_addr, femtokernel_sbi2_gen);
      (sbi_time_block0_addr, femtokernel_sbitime0_gen);
      (sbi_time_block1_addr, femtokernel_sbitime1a_gen);
      (sbitime1b_addr, femtokernel_sbitime1b_gen);
      (sbi_notsup_addr, femtokernel_sbinotsup_gen);
      (sbi_srst_addr, femtokernel_sbisrst_gen);
      (sbi_srst_loop_addr, femtokernel_sbisrstloop_gen);
      (sbi_done_addr, femtokernel_sbidone_gen);
      (button_block0_addr, femtokernel_button0_gen);
      (button_block1_addr, femtokernel_button1_gen);
      (update_mmio_addr, femtokernel_ummio_gen);
      (skip_done_block0_addr, femtokernel_skip0_gen);
      (skip_done_block1_addr, femtokernel_skip1_gen);
      (skip_done_block2_addr, femtokernel_skip2_gen);
      (skip_done_block3_addr, femtokernel_skip3_gen);
      (skip_done_block4_addr, femtokernel_skip4_gen);
      (skip_read_addr, femtokernel_skipread_gen);
      (skip_read32_addr, femtokernel_skipread32_gen);
      (skip_set_addr, femtokernel_skipset_gen);
      (skip_reflect_addr, femtokernel_skipreflect_gen);
      (unhandled_addr, femtokernel_unhandled_gen);
      (rr_addr, femtokernel_rr_gen);
      (virtio_irq_block0_addr, femtokernel_virq0_gen);
      (virtio_irq_head_addr, femtokernel_virqhead_gen);
      (virtio_irq_body_addr, femtokernel_virqbody_gen);
      (virtio_irq_tail_addr, femtokernel_virqtail_gen);
      (virtio_irq_exit_addr, femtokernel_virqexit_gen);
      (handle_byte_block0_addr, femtokernel_hb0_gen);
      (handle_byte_block1_addr, femtokernel_hb1_gen);
      (handle_byte_other_addr, femtokernel_hbother_gen);
      (handle_byte_is_r_addr, femtokernel_hbisr_gen);
      (handle_byte_is_s_addr, femtokernel_hbiss_gen) ]%list.

  Definition handler_code : iProp Σ :=
    [∗ list] ab ∈ femtokernel_handler_blocks, ptsto_instrs (bv.of_N ab.1) (filter_AST ab.2).

  (* A block lemma takes the whole code, runs its own block from it and
     gives it back. *)
  Lemma handler_code_take (a : N) (b : Block) :
    (a, b) ∈ femtokernel_handler_blocks ->
    handler_code ⊢ ptsto_instrs (bv.of_N a) (filter_AST b) ∗
                   (ptsto_instrs (bv.of_N a) (filter_AST b) -∗ handler_code).
  Proof.
    intros [i Hi]%list_elem_of_lookup.
    unfold handler_code.
    exact (big_sepL_lookup_acc _ _ i (a, b) Hi).
  Qed.

  (* What the handler owns between traps, besides its code: the stack
     frame, rx_used_seen, the spilled-ra word, the IO-protocol state (no
     button event pending) and the IO invariant. *)
  Definition asn_handler_data {Σ'} : Assertion Σ' :=
    asn_handler_frame ∗
    (∃ "v", term_val ty_xlenbits (bv.of_N rx_used_seen_addr) ↦ₘ term_var "v") ∗
    asn_frame_word frame_ra_addr ∗
    asn_iostate_idle ∗
    asn.chunk (chunk_user (mmio_state_trace bytes_per_word) [env]).

  Definition handler_data : iProp Σ :=
    asn.interpret (@asn_handler_data [ctx]) [env].

  #[local] Typeclasses Opaque handler_code handler_data ptsto_instrs.

  (* The machine state the adversary runs in: the CSRs init_block0 set and
     the handler never changes are fixed (mtvec, the PMP entries, and
     mscratch, which rr restores), the rest is whatever it is. *)
  Definition femto_mstate (ms : ArchState.MState) : ArchState.MState :=
    {| ArchState.mtvec      := bv.of_N handler_block0_addr;
       ArchState.pmpentries := smode_pmpentries;
       ArchState.mpp        := ArchState.mpp ms;
       ArchState.mcause     := ArchState.mcause ms;
       ArchState.mtval      := ArchState.mtval ms;
       ArchState.mscratch   := bv.of_N kernel_stack_top_addr;
       ArchState.mepc       := ArchState.mepc ms;
       ArchState.mpie       := ArchState.mpie ms;
       ArchState.mie        := ArchState.mie ms;
       ArchState.mideleg    := ArchState.mideleg ms;
       ArchState.medeleg    := ArchState.medeleg ms |}.

  Definition femto_archstate (priv : Privilege) (ms : ArchState.MState) (ss : ArchState.SState)
    (pc : Xlenbits) : ArchState :=
    {| ArchState.m := priv; ArchState.mstate := femto_mstate ms;
       ArchState.sstate := ss; ArchState.pc := pc |}.

  (* Handling the next trap is safe. *)
  Definition femto_handler_cont : iProp Σ :=
    ∀ priv ms ss pc, ⌜priv ≠ Machine⌝ -∗
      handler_code -∗ handler_data -∗
      M_Trap (femto_archstate priv ms ss pc) -∗ WP_loop.

  Lemma loop_pre_WP_loop (archstate : ArchState) :
    loop_pre archstate ⊢ WP_loop.
  Proof.
    iIntros "H".
    iApply (semWP_mono with "[H]").
    { iApply (valid_semTriple_loop with "H"). }
    by iIntros.
  Qed.

  Definition asn_iprop_pre (asn : Assertion (Σ__csrs ▻▻ ["a" :: ty_xlenbits]))
    (csrs : CSRVals) (addr : N) : iProp Σ :=
    asn.interpret asn (CSRVals_Valuation csrs).["a" ∷ ty_xlenbits ↦ bv.of_N addr].

  (* The exit: rr restores the trapped context and mrets into it. Its post
     is the step contract's precondition in the state the adversary
     resumes in; the trap case of the loop goes back to the handler. *)
  Lemma femtokernel_rr_safe (csrs : CSRVals) (Hmpp : vmstatus_mpp csrs ≠ Machine) :
    ⊢ exec_instructions_prologue (bv.of_N rr_addr) (filter_AST femtokernel_rr_gen) -∗
      asn_iprop_pre femtokernel_rr_pre csrs rr_addr -∗
      interp_pmp_addr_access liveAddrs mmioAddrs smode_pmpentries User -∗
      (ptsto_instrs (bv.of_N rr_addr) (filter_AST femtokernel_rr_gen) -∗ handler_code) -∗
      ▷ femto_handler_cont -∗
      WP_loop.
  Proof.
    iIntros "Hpro Hpre HaccU Hcode Hk".
    iPoseProof (contract_femtorr_verified (bv.of_N rr_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "Hpro Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & (Hcurpriv & Hmtvec & Hmcause & Hmepc & Hmie & [%vmip Hmip]
                            & [%vmtval Hmtval] & Hmideleg & Hmedeleg & Hsepc & Hscause & Hsscratch
                            & Hstvec & Hmstatus) & (Hpmp & Hframe & Hrx & Hinv)
                           & ((Hgprs & Hmscratch & Hfra) & Hidle))".
    subst an.
    iAssert (interp_pmp_addr_access liveAddrs mmioAddrs smode_pmpentries (vmstatus_mpp csrs))
      with "[HaccU]" as "Hacc".
    { iApply (interp_pmp_addr_access_not_machine with "HaccU");
        first [ discriminate | exact Hmpp ]. }
    iApply (loop_pre_WP_loop
              (femto_archstate (vmstatus_mpp csrs)
                 {| ArchState.mtvec      := bv.of_N handler_block0_addr;
                    ArchState.pmpentries := smode_pmpentries;
                    ArchState.mpp        := User;
                    ArchState.mcause     := vmcause csrs;
                    ArchState.mtval      := vmtval;
                    ArchState.mscratch   := bv.of_N kernel_stack_top_addr;
                    ArchState.mepc       := vmepc csrs;
                    ArchState.mpie       := true;
                    ArchState.mie        := vmstatus_mpie csrs;
                    ArchState.mideleg    := vmideleg csrs;
                    ArchState.medeleg    := vmedeleg csrs |}
                 {| ArchState.stvec    := vstvec csrs;
                    ArchState.spp      := vmstatus_spp csrs;
                    ArchState.scause   := vscause csrs;
                    ArchState.sscratch := vsscratch csrs;
                    ArchState.sepc     := vsepc csrs;
                    ArchState.spie     := vmstatus_spie csrs;
                    ArchState.sie      := vmstatus_sie csrs |}
                 (vmepc csrs))).
    unfold loop_pre.
    iSplitR "Hk Hcode Hinstrs Hframe Hrx Hfra Hidle Hinv".
    { unfold Step_pre; cbn - [interp_pmp_entries].
      (* as in StopButtonUMode.v: the step contract's gprs chunk as the
         handler's register points-tos *)
      rewrite gprs_equiv.
      iFrame "Hacc Hgprs Hpmp Hmie Hmip Hcurpriv Hpc Hnpc Hmtvec Hstvec Hmstatus Hmepc Hsepc
              Hmideleg Hmedeleg Hmscratch Hmcause Hmtval Hsscratch Hscause".
      auto. }
    iSplitR.
    { iIntros "!> H'". iDestruct (M_CSRMod_machine with "H'") as %Heq. cbn in Heq. contradiction. }
    iSplitL "Hk Hcode Hinstrs Hframe Hrx Hfra Hidle Hinv".
    { iIntros "!> Htrap".
      iApply ("Hk" $! (vmstatus_mpp csrs) with "[//] [Hcode Hinstrs] [Hframe Hrx Hfra Hidle Hinv] Htrap").
      - iApply ("Hcode" with "Hinstrs").
      - unfold handler_data, asn_handler_data. cbn - [interp_ptstomem].
        iFrame "Hframe Hrx Hfra Hidle Hinv". }
    iSplitR.
    { iIntros "!> H'". iDestruct (MRET_machine with "H'") as %Heq. cbn in Heq. contradiction. }
    iIntros "!> H'". iDestruct (SRET_machine with "H'") as %Heq. cbn in Heq. contradiction.
  Qed.

  (* What every block lemma states: from its precondition, at its address,
     with the handler's code, the adversary's PMP access (passed through to
     rr) and the next trap's continuation, the machine runs safely. *)

  Definition block_safe (pre : Assertion (Σ__csrs ▻▻ ["a" :: ty_xlenbits])) (addr : N) : iProp Σ :=
    (∀ csrs, ⌜vmstatus_mpp csrs ≠ Machine⌝ -∗
      reg_pointsTo pc (bv.of_N addr) -∗ bi_exist (λ npc : Val ty_xlenbits, reg_pointsTo nextpc npc) -∗
      handler_code -∗
      interp_pmp_addr_access liveAddrs mmioAddrs smode_pmpentries User -∗
      asn_iprop_pre pre csrs addr -∗
      ▷ femto_handler_cont -∗
      WP_loop)%I.

  (* The entry: a trap from S- or U-mode lands at handler_block0 in the
     state its precondition describes. The CSRs the trap left are the
     valuation. *)
  Lemma femtokernel_trap_entry (priv : Privilege) ms ss pc :
    priv ≠ Machine ->
    ⊢ M_Trap (femto_archstate priv ms ss pc) -∗
      handler_code -∗ handler_data -∗
      block_safe femtokernel_handler0_pre handler_block0_addr -∗
      ▷ femto_handler_cont -∗
      WP_loop.
  Proof.
    iIntros (Hpriv) "Htrap Hcode Hdata Hsafe Hk".
    iDestruct (M_Trap_SU_irrelevant (femto_archstate priv ms ss pc)
                 (femto_archstate User ms ss pc) Hpriv
                 ltac:(cbn; discriminate) eq_refl with "Htrap") as "Htrap".
    iEval (unfold M_Trap, transition; cbn - [interp_ptstomem interp_pmp_entries]) in "Htrap".
    iDestruct "Htrap" as "(HaccU & Hgprs & Hpmp & [%c_mie Hmie] & [%c_mip Hmip] & Hcurpriv
                           & Hpc & Hnpc & Hmtvec & [%c_stvec Hstvec]
                           & [%c_spp [%c_mpie [%c_spie [%c_sie [%c_mpp (Hmstatus & [%Hmpp _])]]]]]
                           & [%c_mepc Hmepc] & [%c_sepc Hsepc] & Hmideleg & Hmedeleg & Hmscratch
                           & [%c_mcause Hmcause] & [%c_mtval Hmtval] & [%c_sscratch Hsscratch]
                           & [%c_scause Hscause])".
    set (csrs := {| vmtvec := bv.of_N handler_block0_addr; vmcause := c_mcause;
                    vmscratch := bv.of_N kernel_stack_top_addr; vmepc := c_mepc;
                    vmie := c_mie; vmip := c_mip;
                    vmstatus_mpie := c_mpie; vmstatus_mpp := c_mpp; vmstatus_spp := c_spp;
                    vmstatus_spie := c_spie; vmstatus_sie := c_sie;
                    vmideleg := ArchState.mideleg ms; vmedeleg := ArchState.medeleg ms;
                    vscause := c_scause; vsscratch := c_sscratch; vsepc := c_sepc;
                    vstvec := c_stvec |}).
    iPoseProof (gprs_equiv (CSRVals_Valuation csrs).["a" ∷ ty_xlenbits ↦ bv.of_N handler_block0_addr] ∅
                  with "Hgprs") as "Hgprs".
    iApply ("Hsafe" $! csrs with "[] Hpc [Hnpc] Hcode HaccU [-Hk] Hk").
    - iPureIntro. exact Hmpp.
    - iExists _. iExact "Hnpc".
    - unfold asn_iprop_pre, handler_data, asn_handler_data.
      iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hdata".
      iDestruct "Hdata" as "(Hframe & Hrx & Hfra & Hidle & Hinv)".
      cbn - [interp_ptstomem interp_pmp_entries].
      iFrame "Hcurpriv Hmtvec Hmcause Hmepc Hmie Hmip Hmtval Hmideleg Hmedeleg Hsepc Hscause
              Hsscratch Hstvec Hmstatus Hpmp Hframe Hrx Hinv Hgprs Hmscratch Hfra Hidle".
      auto.
  Qed.

  (* rr in the block_safe form. *)
  Lemma femtokernel_rr_block_safe : ⊢ block_safe femtokernel_rr_pre rr_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iDestruct (handler_code_take (a := rr_addr) (b := femtokernel_rr_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iApply (femtokernel_rr_safe csrs Hmpp with "[$Hpc $Hinstrs $Hnpc] Hpre Hacc Hcode Hk").
  Qed.

  (* __mtip -> rr *)
  Lemma femtokernel_mtip_safe :
    ⊢ block_safe femtokernel_rr_pre rr_addr -∗
      block_safe femtokernel_mtip_pre mtip_addr.
  Proof.
    iIntros "Hnext" (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iDestruct (handler_code_take (a := mtip_addr) (b := femtokernel_mtip_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtomtip_verified (bv.of_N mtip_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iSpecialize ("Hnext" $! csrs).
    iDestruct "Hpost" as "([%Han _] & Hpost)".
    subst.
    iApply ("Hnext" with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
    iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR.
    - done.
    - iExact "Hpost".
  Qed.

  (* __unhandled: halts by jumping to itself. Each round goes through the
     loop's call to itself, which pays for the later the induction
     hypothesis is under. *)
  Lemma femtokernel_unhandled_safe :
    ⊢ block_safe femtokernel_unhandled_pre unhandled_addr.
  Proof.
    iLöb as "IH".
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iDestruct (handler_code_take (a := unhandled_addr) (b := femtokernel_unhandled_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    assert (Hne : filter_AST femtokernel_unhandled_gen ≠ []%list) by (vm_compute; discriminate).
    iPoseProof (contract_femtounhandled_verified (bv.of_N unhandled_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock_later with "[$Hpc $Hinstrs $Hnpc] Hpre H"). exact Hne.
    iClear "H".
    iIntros "!>" (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hpost)".
    subst.
    iApply ("IH" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
    iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR.
    - done.
    - iExact "Hpost".
  Qed.

  (* __isr block 3 -> unhandled *)
  Lemma femtokernel_isr3_safe :
    ⊢ block_safe femtokernel_isr3_pre isr_block3_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof femtokernel_unhandled_safe as "Hnext".
    iDestruct (handler_code_take (a := isr_block3_addr) (b := femtokernel_isr3_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtoisr3_verified (bv.of_N isr_block3_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hpost)".
    subst.
    iApply ("Hnext" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
    iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR.
    - done.
    - iExact "Hpost".
  Qed.

  (* __forward_s_mode -> rr. The block rewrites mepc, sepc, scause and
     mstatus, so rr runs at a new valuation: the old one with those four
     updated. SPP comes out existential (Handler.v); it becomes the new
     valuation's spp. *)
  Lemma femtokernel_fwd_safe :
    ⊢ block_safe femtokernel_fwd_pre forward_s_mode_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof femtokernel_rr_block_safe as "Hnext".
    iDestruct (handler_code_take (a := forward_s_mode_addr) (b := femtokernel_fwd_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtofwd_verified (bv.of_N forward_s_mode_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hcurpriv & Hmtvec & Hmcause & Hmepc & Hmie & Hmip & Hmtval
                           & Hmideleg & Hmedeleg & Hsepc & Hscause & Hsscratch & Hstvec
                           & [%spp Hmstatus] & Hcommon & Hctx & Hidle)".
    subst an.
    set (csrs' := {| vmtvec := vmtvec csrs; vmcause := vmcause csrs;
                     vmscratch := vmscratch csrs; vmepc := vstvec csrs;
                     vmie := vmie csrs; vmip := vmip csrs;
                     vmstatus_mpie := true; vmstatus_mpp := Supervisor;
                     vmstatus_spp := spp;
                     vmstatus_spie := vmstatus_spie csrs; vmstatus_sie := vmstatus_sie csrs;
                     vmideleg := vmideleg csrs; vmedeleg := vmedeleg csrs;
                     vscause := vmcause csrs; vsscratch := vsscratch csrs;
                     vsepc := vmepc csrs; vstvec := vstvec csrs |}).
    iApply ("Hnext" $! csrs' with "[] Hpc [$Hnpc] Hcode Hacc [-Hk] Hk").
    - iPureIntro. subst csrs'. cbn. discriminate.
    - iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iFrame "Hcurpriv Hmtvec Hmcause Hmepc Hmie Hmip Hmtval Hmideleg Hmedeleg
              Hsepc Hscause Hsscratch Hstvec Hmstatus Hcommon Hctx Hidle".
      auto.
  Qed.

  (* __isr block 2: forward to S-mode, or on to isr3. *)
  Lemma femtokernel_isr2_safe :
    ⊢ block_safe femtokernel_isr2_pre isr_block2_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof femtokernel_fwd_safe as "Hfwd".
    iPoseProof femtokernel_isr3_safe as "Hisr3".
    iDestruct (handler_code_take (a := isr_block2_addr) (b := femtokernel_isr2_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtoisr2_verified (bv.of_N isr_block2_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([[%Han _]|[%Han _]] & Hpost)"; subst.
    - iApply ("Hfwd" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | iExact "Hpost" ].
    - iApply ("Hisr3" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | iExact "Hpost" ].
  Qed.

  (* __isr block 1: the M timer, or on to isr2. *)
  Lemma femtokernel_isr1_safe :
    ⊢ block_safe femtokernel_isr1_pre isr_block1_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof (femtokernel_mtip_safe with "[]") as "Hmtip".
    { iApply femtokernel_rr_block_safe. }
    iPoseProof femtokernel_isr2_safe as "Hisr2".
    iDestruct (handler_code_take (a := isr_block1_addr) (b := femtokernel_isr1_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtoisr1_verified (bv.of_N isr_block1_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([[%Han _]|[%Han _]] & Hpost)"; subst.
    - iApply ("Hmtip" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | iExact "Hpost" ].
    - iApply ("Hisr2" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | iExact "Hpost" ].
  Qed.

  (* __sbi_srst loop: halts by jumping to itself, as unhandled. *)
  Lemma femtokernel_sbisrstloop_safe :
    ⊢ block_safe femtokernel_sbisrstloop_pre sbi_srst_loop_addr.
  Proof.
    iLöb as "IH".
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iDestruct (handler_code_take (a := sbi_srst_loop_addr) (b := femtokernel_sbisrstloop_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    assert (Hne : filter_AST femtokernel_sbisrstloop_gen ≠ []%list) by (vm_compute; discriminate).
    iPoseProof (contract_femtosbisrstloop_verified (bv.of_N sbi_srst_loop_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock_later with "[$Hpc $Hinstrs $Hnpc] Hpre H"). exact Hne.
    iClear "H".
    iIntros "!>" (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hpost)"; subst.
    iApply ("IH" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
    iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR; [ done | iExact "Hpost" ].
  Qed.

  (* __sbi_done -> rr *)
  Lemma femtokernel_sbidone_safe :
    ⊢ block_safe femtokernel_sbidone_pre sbi_done_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof femtokernel_rr_block_safe as "Hnext".
    iDestruct (handler_code_take (a := sbi_done_addr) (b := femtokernel_sbidone_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtosbidone_verified (bv.of_N sbi_done_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hpost)"; subst.
    iApply ("Hnext" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
    iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR; [ done | iExact "Hpost" ].
  Qed.

  (* __sbi_ecall block 2 -> sbi_done *)
  Lemma femtokernel_sbi2_safe :
    ⊢ block_safe femtokernel_sbi2_pre sbi_ecall_block2_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof femtokernel_sbidone_safe as "Hnext".
    iDestruct (handler_code_take (a := sbi_ecall_block2_addr) (b := femtokernel_sbi2_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtosbi2_verified (bv.of_N sbi_ecall_block2_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hpost)"; subst.
    iApply ("Hnext" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
    iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR; [ done | iExact "Hpost" ].
  Qed.

  (* __sbi_notsup -> sbi_done *)
  Lemma femtokernel_sbinotsup_safe :
    ⊢ block_safe femtokernel_sbinotsup_pre sbi_notsup_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof femtokernel_sbidone_safe as "Hnext".
    iDestruct (handler_code_take (a := sbi_notsup_addr) (b := femtokernel_sbinotsup_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtosbinotsup_verified (bv.of_N sbi_notsup_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hpost)"; subst.
    iApply ("Hnext" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
    iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR; [ done | iExact "Hpost" ].
  Qed.

  (* __sbi_time block 1, second piece -> sbi_done *)
  Lemma femtokernel_sbitime1b_safe :
    ⊢ block_safe femtokernel_sbitime1b_pre sbitime1b_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof femtokernel_sbidone_safe as "Hnext".
    iDestruct (handler_code_take (a := sbitime1b_addr) (b := femtokernel_sbitime1b_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtosbitime1b_verified (bv.of_N sbitime1b_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hpost)"; subst.
    iApply ("Hnext" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
    iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR; [ done | iExact "Hpost" ].
  Qed.

  (* __sbi_time block 1, first piece -> second piece *)
  Lemma femtokernel_sbitime1a_safe :
    ⊢ block_safe femtokernel_sbitime1_pre sbi_time_block1_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof femtokernel_sbitime1b_safe as "Hnext".
    iDestruct (handler_code_take (a := sbi_time_block1_addr) (b := femtokernel_sbitime1a_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtosbitime1a_verified (bv.of_N sbi_time_block1_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hpost)"; subst.
    iApply ("Hnext" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
    iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR; [ done | iExact "Hpost" ].
  Qed.

  (* __sbi_time block 0: not supported, or set the timer *)
  Lemma femtokernel_sbitime0_safe :
    ⊢ block_safe femtokernel_sbitime0_pre sbi_time_block0_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof femtokernel_sbinotsup_safe as "Htaken".
    iPoseProof femtokernel_sbitime1a_safe as "Hfall".
    iDestruct (handler_code_take (a := sbi_time_block0_addr) (b := femtokernel_sbitime0_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtosbitime0_verified (bv.of_N sbi_time_block0_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([[%Han _]|[%Han _]] & Hpost)"; subst.
    - iApply ("Htaken" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | iExact "Hpost" ].
    - iApply ("Hfall" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | iExact "Hpost" ].
  Qed.

  (* __sbi_srst: not supported, or halt *)
  Lemma femtokernel_sbisrst_safe :
    ⊢ block_safe femtokernel_sbisrst_pre sbi_srst_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof femtokernel_sbinotsup_safe as "Htaken".
    iPoseProof femtokernel_sbisrstloop_safe as "Hfall".
    iDestruct (handler_code_take (a := sbi_srst_addr) (b := femtokernel_sbisrst_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtosbisrst_verified (bv.of_N sbi_srst_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([[%Han _]|[%Han _]] & Hpost)"; subst.
    - iApply ("Htaken" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | iExact "Hpost" ].
    - iApply ("Hfall" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | iExact "Hpost" ].
  Qed.

  (* __sbi_ecall block 1: srst, or on to block 2 *)
  Lemma femtokernel_sbi1_safe :
    ⊢ block_safe femtokernel_sbi1_pre sbi_ecall_block1_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof femtokernel_sbisrst_safe as "Htaken".
    iPoseProof femtokernel_sbi2_safe as "Hfall".
    iDestruct (handler_code_take (a := sbi_ecall_block1_addr) (b := femtokernel_sbi1_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtosbi1_verified (bv.of_N sbi_ecall_block1_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([[%Han _]|[%Han _]] & Hpost)"; subst.
    - iApply ("Htaken" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | iExact "Hpost" ].
    - iApply ("Hfall" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | iExact "Hpost" ].
  Qed.

  (* __sbi_ecall block 0: skips the ecall (mepc + 4), then dispatches.
     The successors run at the valuation with that mepc. *)
  Lemma femtokernel_sbi0_safe :
    ⊢ block_safe femtokernel_sbi0_pre sbi_ecall_block0_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof femtokernel_sbitime0_safe as "Htaken".
    iPoseProof femtokernel_sbi1_safe as "Hfall".
    iDestruct (handler_code_take (a := sbi_ecall_block0_addr) (b := femtokernel_sbi0_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtosbi0_verified (bv.of_N sbi_ecall_block0_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    set (csrs' := {| vmtvec := vmtvec csrs; vmcause := vmcause csrs;
                     vmscratch := vmscratch csrs;
                     vmepc := bv.add (vmepc csrs) (bv.of_N 4);
                     vmie := vmie csrs; vmip := vmip csrs;
                     vmstatus_mpie := vmstatus_mpie csrs; vmstatus_mpp := vmstatus_mpp csrs;
                     vmstatus_spp := vmstatus_spp csrs;
                     vmstatus_spie := vmstatus_spie csrs; vmstatus_sie := vmstatus_sie csrs;
                     vmideleg := vmideleg csrs; vmedeleg := vmedeleg csrs;
                     vscause := vscause csrs; vsscratch := vsscratch csrs;
                     vsepc := vsepc csrs; vstvec := vstvec csrs |}).
    iDestruct "Hpost" as "([[%Han _]|[%Han _]] & Hpost)"; subst an.
    - iApply ("Htaken" $! csrs' with "[] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
      { iPureIntro. exact Hmpp. }
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | iExact "Hpost" ].
    - iApply ("Hfall" $! csrs' with "[] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
      { iPureIntro. exact Hmpp. }
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | iExact "Hpost" ].
  Qed.


  (* ---- __skip_done ------------------------------------------------------ *)

  (* The halfword at an even mepc in adversary ROM or RAM: the adversary's
     memory hands it out, and takes it back. *)
  Lemma adv_parcel_borrow (v : Addr) :
    Pmp_access v (bv.of_nat 2) smode_pmpentries User Read ->
    (Z.of_N minAddr <= bv.unsigned v)%Z ->
    (bv.unsigned v + 2 <= Z.of_N maxAddr)%Z ->
    noMMIO v 2 ->
    interp_pmp_addr_access liveAddrs mmioAddrs smode_pmpentries User ⊢
      bi_exist (λ w : bv (2 * byte), interp_ptstomem v w) ∗
      (bi_exist (λ w : bv (2 * byte), interp_ptstomem v w) -∗
                                                              interp_pmp_addr_access liveAddrs mmioAddrs smode_pmpentries User).
  Proof.
    intros Hpmp Hlo Hhi Hnm.
    assert (Hmax : (Z.of_N maxAddr < 2 ^ Z.of_nat xlenbits)%Z) by (vm_compute; reflexivity).
    assert (Hrep : (bv.unsigned v + Z.of_nat 2 < 2 ^ Z.of_nat xlenbits)%Z) by lia.
    rewrite (interp_pmp_addr_inj_extr Hrep Hpmp).
    unfold interp_pmp_addr_access_without.
    iIntros "[Hacc Hwithout]". iSplitL "Hacc".
    - iApply (interp_addr_access_extr with "Hacc"); [ lia | lia | lia | exact Hnm ].
    - iIntros "Hw". iFrame. by iApply interp_addr_access_inj.
  Qed.

  (* __skip_reflect -> forward_s_mode *)
  Lemma femtokernel_skipreflect_safe :
    ⊢ block_safe femtokernel_skipreflect_pre skip_reflect_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof femtokernel_fwd_safe as "Hnext".
    iDestruct (handler_code_take (a := skip_reflect_addr) (b := femtokernel_skipreflect_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtoskipreflect_verified (bv.of_N skip_reflect_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hpost)"; subst an.
    iApply ("Hnext" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
    iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR; [ done | iExact "Hpost" ].
  Qed.

  (* __skip_set -> rr, at the valuation with the new mepc *)
  Lemma femtokernel_skipset_safe :
    ⊢ block_safe femtokernel_skipset_pre skip_set_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof femtokernel_rr_block_safe as "Hnext".
    iDestruct (handler_code_take (a := skip_set_addr) (b := femtokernel_skipset_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtoskipset_verified (bv.of_N skip_set_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hcurpriv & Hmtvec & Hmcause & [%e Hmepc] & Hmie & Hmip & Hmtval
                           & Hmideleg & Hmedeleg & Hsepc & Hscause & Hsscratch & Hstvec
                           & Hmstatus & Hcommon & Hctx & Hidle)".
    subst an.
    set (csrs' := {| vmtvec := vmtvec csrs; vmcause := vmcause csrs;
                     vmscratch := vmscratch csrs; vmepc := e;
                     vmie := vmie csrs; vmip := vmip csrs;
                     vmstatus_mpie := vmstatus_mpie csrs; vmstatus_mpp := vmstatus_mpp csrs;
                     vmstatus_spp := vmstatus_spp csrs;
                     vmstatus_spie := vmstatus_spie csrs; vmstatus_sie := vmstatus_sie csrs;
                     vmideleg := vmideleg csrs; vmedeleg := vmedeleg csrs;
                     vscause := vscause csrs; vsscratch := vsscratch csrs;
                     vsepc := vsepc csrs; vstvec := vstvec csrs |}).
    iApply ("Hnext" $! csrs' with "[] Hpc [$Hnpc] Hcode Hacc [-Hk] Hk").
    - iPureIntro. exact Hmpp.
    - iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iFrame "Hcurpriv Hmtvec Hmcause Hmepc Hmie Hmip Hmtval Hmideleg Hmedeleg
              Hsepc Hscause Hsscratch Hstvec Hmstatus Hcommon Hctx Hidle".
      auto.
  Qed.

  (* __skip_read + 0x14 (32-bit instruction: + 2 more) -> __skip_set *)
  Lemma femtokernel_skipread32_safe :
    ⊢ block_safe femtokernel_skipread32_pre skip_read32_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof femtokernel_skipset_safe as "Hnext".
    iDestruct (handler_code_take (a := skip_read32_addr) (b := femtokernel_skipread32_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtoskipread32_verified (bv.of_N skip_read32_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hpost)"; subst an.
    iApply ("Hnext" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
    iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR; [ done | iExact "Hpost" ].
  Qed.

  (* __skip_read runs with the halfword at mepc borrowed from the adversary:
     instead of the adversary's whole memory it gets the means to give it
     back, and does so before going on. *)
  Definition skipread_safe : iProp Σ :=
    (∀ csrs, ⌜vmstatus_mpp csrs ≠ Machine⌝ -∗
      reg_pointsTo pc (bv.of_N skip_read_addr) -∗
      bi_exist (λ npc : Val ty_xlenbits, reg_pointsTo nextpc npc) -∗
      handler_code -∗
      (bi_exist (λ w : bv (2 * byte), interp_ptstomem (vmepc csrs) w) -∗
         interp_pmp_addr_access liveAddrs mmioAddrs smode_pmpentries User) -∗
      asn_iprop_pre femtokernel_skipread_pre csrs skip_read_addr -∗
      ▷ femto_handler_cont -∗
      WP_loop)%I.

  Lemma femtokernel_skipread_safe : ⊢ skipread_safe.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hback Hpre Hk".
    iPoseProof femtokernel_skipset_safe as "Hset".
    iPoseProof femtokernel_skipread32_safe as "H32".
    iDestruct (handler_code_take (a := skip_read_addr) (b := femtokernel_skipread_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtoskipread_verified (bv.of_N skip_read_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([[%Han _]|[%Han _]] & Hcsrs & Hcommon & Hw & Hrest)"; subst an.
    all: iSpecialize ("Hback" with "Hw").
    - iApply ("Hset" $! csrs with "[//] Hpc [$Hnpc] Hcode Hback [-Hk] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | ]. iSplitL "Hcsrs"; [ iExact "Hcsrs" | ].
      iSplitL "Hcommon"; [ iExact "Hcommon" | ].
      iExact "Hrest".
    - iApply ("H32" $! csrs with "[//] Hpc [$Hnpc] Hcode Hback [-Hk] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | ]. iSplitL "Hcsrs"; [ iExact "Hcsrs" | ].
      iSplitL "Hcommon"; [ iExact "Hcommon" | ].
      iExact "Hrest".
  Qed.

  (* __skip_done block 4: beyond RAM -> reflect; else read *)
  Lemma femtokernel_skip4_safe :
    ⊢ block_safe femtokernel_skip4_pre skip_done_block4_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof femtokernel_skipreflect_safe as "Hrefl".
    iPoseProof femtokernel_skipread_safe as "Hread".
    iDestruct (handler_code_take (a := skip_done_block4_addr) (b := femtokernel_skip4_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtoskip4_verified (bv.of_N skip_done_block4_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([[%Han _]|[[%Han _] [%Hlt _]]] & Hcsrs & Hcommon & [%Hev _] & [%Hge _] & Hctx)";
      subst an.
    - iApply ("Hrefl" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [-Hk] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | ]. iSplitL "Hcsrs"; [ iExact "Hcsrs" | ].
      iSplitL "Hcommon"; [ iExact "Hcommon" | ].
      iExact "Hctx".
    -       destruct (skip_parcel_facts Hev (or_intror (conj Hge Hlt)))   (* or_introl in skip2 *)
              as (kk & Hkk & Hlo & Hhi & Hmin & Hpmp & Hnm).
      pose proof skip_bounds as (Ea & Ek & Er & Ee & Em & Emin).
      iDestruct (adv_parcel_borrow Hpmp Hmin Hhi Hnm with "Hacc") as "[Hw Hback]".
      iApply ("Hread" $! csrs with "[//] Hpc [$Hnpc] Hcode Hback [-Hk] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | ]. iSplitL "Hcsrs"; [ iExact "Hcsrs" | ].
      iSplitL "Hcommon"; [ iExact "Hcommon" | ].
      iSplitL "Hw".
      { iSplitR; [ iSplit; [ iPureIntro; lia | done ] | ].
        iSplitR; [ iSplit; [ iPureIntro; lia | done ] | ].
        iSplitR; [ iExists kk; iSplit; [ iPureIntro; lia | done ] | ].
        iExact "Hw". }
      iExact "Hctx".
  Qed.

  (* __skip_done block 3: in kernel RAM -> reflect; else block 4 *)
  Lemma femtokernel_skip3_safe :
    ⊢ block_safe femtokernel_skip3_pre skip_done_block3_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof femtokernel_skipreflect_safe as "Hrefl".
    iPoseProof femtokernel_skip4_safe as "Hnext".
    iDestruct (handler_code_take (a := skip_done_block3_addr) (b := femtokernel_skip3_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtoskip3_verified (bv.of_N skip_done_block3_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([[%Han _]|[[%Han _] [%Hge _]]] & Hcsrs & Hcommon & [%Hev _] & Hctx)";
      subst an.
    - iApply ("Hrefl" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [-Hk] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | ]. iSplitL "Hcsrs"; [ iExact "Hcsrs" | ].
      iSplitL "Hcommon"; [ iExact "Hcommon" | ].
      iExact "Hctx".
    - iApply ("Hnext" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [-Hk] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | ]. iSplitL "Hcsrs"; [ iExact "Hcsrs" | ].
      iSplitL "Hcommon"; [ iExact "Hcommon" | ].
      iSplitR; [ iSplit; [ iPureIntro; exact Hev | done ] | ].
      iSplitR; [ iSplit; [ iPureIntro; exact Hge | done ] | ].
      iExact "Hctx".
  Qed.

  (* __skip_done block 2: in adversary ROM -> read; else block 3 *)
  Lemma femtokernel_skip2_safe :
    ⊢ block_safe femtokernel_skip2_pre skip_done_block2_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof femtokernel_skipread_safe as "Hread".
    iPoseProof femtokernel_skip3_safe as "Hnext".
    iDestruct (handler_code_take (a := skip_done_block2_addr) (b := femtokernel_skip2_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtoskip2_verified (bv.of_N skip_done_block2_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([[[%Han _] [%Hlt _]]|[[%Han _] [%Hge2 _]]] & Hcsrs & Hcommon
                           & [%Hev _] & [%Hge _] & Hctx)"; subst an.
    - destruct (skip_parcel_facts Hev (or_introl (conj Hge Hlt)))
        as (kk & Hkk & Hlo & Hhi & Hmin & Hpmp & Hnm).
      pose proof skip_bounds as (Ea & Ek & Er & Ee & Em & Emin).
      iDestruct (adv_parcel_borrow Hpmp Hmin Hhi Hnm with "Hacc") as "[Hw Hback]".
      iApply ("Hread" $! csrs with "[//] Hpc [$Hnpc] Hcode Hback [-Hk] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | ]. iSplitL "Hcsrs"; [ iExact "Hcsrs" | ].
      iSplitL "Hcommon"; [ iExact "Hcommon" | ].
      iSplitL "Hw".
      { iSplitR; [ iSplit; [ iPureIntro; lia | done ] | ].
        iSplitR; [ iSplit; [ iPureIntro; lia | done ] | ].
        iSplitR; [ iExists kk; iSplit; [ iPureIntro; lia | done ] | ].
        iExact "Hw". }
      iExact "Hctx".
    - iApply ("Hnext" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [-Hk] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | ]. iSplitL "Hcsrs"; [ iExact "Hcsrs" | ].
      iSplitL "Hcommon"; [ iExact "Hcommon" | ].
      iSplitR; [ iSplit; [ iPureIntro; exact Hev | done ] | ].
      iSplitR; [ iSplit; [ iPureIntro; exact Hge2 | done ] | ].
      iExact "Hctx".
  Qed.

  (* __skip_done block 1: below adversary ROM -> reflect; else block 2 *)
  Lemma femtokernel_skip1_safe :
    ⊢ block_safe femtokernel_skip1_pre skip_done_block1_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof femtokernel_skipreflect_safe as "Hrefl".
    iPoseProof femtokernel_skip2_safe as "Hnext".
    iDestruct (handler_code_take (a := skip_done_block1_addr) (b := femtokernel_skip1_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtoskip1_verified (bv.of_N skip_done_block1_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([[%Han _]|[[%Han _] [%Hge _]]] & Hcsrs & Hcommon & [%Hev _] & Hctx)";
      subst an.
    - iApply ("Hrefl" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [-Hk] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | ]. iSplitL "Hcsrs"; [ iExact "Hcsrs" | ].
      iSplitL "Hcommon"; [ iExact "Hcommon" | ].
      iExact "Hctx".
    - iApply ("Hnext" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [-Hk] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | ]. iSplitL "Hcsrs"; [ iExact "Hcsrs" | ].
      iSplitL "Hcommon"; [ iExact "Hcommon" | ].
      iSplitR; [ iSplit; [ iPureIntro; exact Hev | done ] | ].
      iSplitR; [ iSplit; [ iPureIntro; exact Hge | done ] | ].
      iExact "Hctx".
  Qed.

  (* __skip_done block 0: odd -> reflect; else block 1 *)
  Lemma femtokernel_skip0_safe :
    ⊢ block_safe femtokernel_skip0_pre skip_done_block0_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof femtokernel_skipreflect_safe as "Hrefl".
    iPoseProof femtokernel_skip1_safe as "Hnext".
    iDestruct (handler_code_take (a := skip_done_block0_addr) (b := femtokernel_skip0_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtoskip0_verified (bv.of_N skip_done_block0_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([[%Han _]|[[%Han _] [%Hev _]]] & Hcsrs & Hcommon & Hctx)"; subst an.
    - iApply ("Hrefl" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [-Hk] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | ]. iSplitL "Hcsrs"; [ iExact "Hcsrs" | ].
      iSplitL "Hcommon"; [ iExact "Hcommon" | ].
      iExact "Hctx".
    - iApply ("Hnext" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [-Hk] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | ]. iSplitL "Hcsrs"; [ iExact "Hcsrs" | ].
      iSplitL "Hcommon"; [ iExact "Hcommon" | ].
      iSplitR; [ iSplit; [ iPureIntro; exact Hev | done ] | ].
      iExact "Hctx".
  Qed.

  (* ---- the exception path ---------------------------------------------- *)

  (* __update_mmio: the LED write, then on into __skip_done *)
  Lemma femtokernel_ummio_safe :
    ⊢ block_safe femtokernel_ummio_pre update_mmio_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof femtokernel_skip0_safe as "Hnext".
    iDestruct (handler_code_take (a := update_mmio_addr) (b := femtokernel_ummio_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtoummio_verified (bv.of_N update_mmio_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hpost)"; subst an.
    iApply ("Hnext" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
    iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR; [ done | iExact "Hpost" ].
  Qed.

  (* handler_block3 -> __skip_done *)
  Lemma femtokernel_handler3_safe :
    ⊢ block_safe femtokernel_handler3_pre handler_block3_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof femtokernel_skip0_safe as "Hnext".
    iDestruct (handler_code_take (a := handler_block3_addr) (b := femtokernel_handler3_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtohandler3_verified (bv.of_N handler_block3_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hpost)"; subst an.
    iApply ("Hnext" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
    iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR; [ done | iExact "Hpost" ].
  Qed.

  (* handler_block2: an LED fault -> __update_mmio; else block 3 *)
  Lemma femtokernel_handler2_safe :
    ⊢ block_safe femtokernel_handler2_pre handler_block2_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof femtokernel_ummio_safe as "Htaken".
    iPoseProof femtokernel_handler3_safe as "Hfall".
    iDestruct (handler_code_take (a := handler_block2_addr) (b := femtokernel_handler2_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtohandler2_verified (bv.of_N handler_block2_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([[%Han _]|[%Han _]] & Hpost)"; subst an.
    - iApply ("Htaken" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | iExact "Hpost" ].
    - iApply ("Hfall" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | iExact "Hpost" ].
  Qed.

  (* handler_block1: an S-mode ecall -> SBI; else block 2 *)
  Lemma femtokernel_handler1_safe :
    ⊢ block_safe femtokernel_handler1_pre handler_block1_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof femtokernel_sbi0_safe as "Htaken".
    iPoseProof femtokernel_handler2_safe as "Hfall".
    iDestruct (handler_code_take (a := handler_block1_addr) (b := femtokernel_handler1_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtohandler1_verified (bv.of_N handler_block1_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([[%Han _]|[%Han _]] & Hpost)"; subst an.
    - iApply ("Htaken" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | iExact "Hpost" ].
    - iApply ("Hfall" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | iExact "Hpost" ].
  Qed.

  (* ---- the button path ------------------------------------------------- *)

  (* __button after the call: the decision, then rr *)
  Lemma femtokernel_button1_safe :
    ⊢ block_safe femtokernel_button1_pre button_block1_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof femtokernel_rr_block_safe as "Hnext".
    iDestruct (handler_code_take (a := button_block1_addr) (b := femtokernel_button1_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtobutton1_verified (bv.of_N button_block1_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hpost)"; subst an.
    iApply ("Hnext" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
    iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR; [ done | iExact "Hpost" ].
  Qed.

  (* virtio_btn_irq_handler's exit -> __button *)
  Lemma femtokernel_virqexit_safe :
    ⊢ block_safe femtokernel_virqexit_pre virtio_irq_exit_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof femtokernel_button1_safe as "Hnext".
    iDestruct (handler_code_take (a := virtio_irq_exit_addr) (b := femtokernel_virqexit_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtovirqexit_verified (bv.of_N virtio_irq_exit_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hpost)"; subst an.
    iApply ("Hnext" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
    iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR; [ done | iExact "Hpost" ].
  Qed.

  (* The virtqueue loop: head -> body -> the decoder -> tail -> head. The
     lemmas inside the loop take the head's lemma under a later; the tail
     pays for it (WP_loop_semTripleBlock_later), and the head proves itself
     by Löb induction. *)
  (* the loop tail -> head *)
  Lemma femtokernel_virqtail_safe :
    ⊢ ▷ block_safe femtokernel_virqhead_pre virtio_irq_head_addr -∗
      block_safe femtokernel_virqtail_pre virtio_irq_tail_addr.
  Proof.
    iIntros "IH" (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iDestruct (handler_code_take (a := virtio_irq_tail_addr) (b := femtokernel_virqtail_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    assert (Hne : filter_AST femtokernel_virqtail_gen ≠ []%list) by (vm_compute; discriminate).
    iPoseProof (contract_femtovirqtail_verified (bv.of_N virtio_irq_tail_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock_later with "[$Hpc $Hinstrs $Hnpc] Hpre H"). exact Hne.
    iClear "H".
    iIntros "!>" (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hpost)"; subst an.
    iApply ("IH" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
    iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR; [ done | iExact "Hpost" ].
  Qed.

  (* 'r' -> the loop tail *)
  Lemma femtokernel_hbisr_safe :
    ⊢ ▷ block_safe femtokernel_virqhead_pre virtio_irq_head_addr -∗
      block_safe femtokernel_hbisr_pre handle_byte_is_r_addr.
  Proof.
    iIntros "IH" (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iDestruct (handler_code_take (a := handle_byte_is_r_addr) (b := femtokernel_hbisr_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtohbisr_verified (bv.of_N handle_byte_is_r_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries asn_regs_ptsto]) in "Hpost".
    iPoseProof (femtokernel_virqtail_safe with "IH") as "Hnext".
    iDestruct "Hpost" as "([%Han _] & Hcsrs & Hcommon & (Hregs & Hx1 & Hx2 & Hms & Hra) & Htail)";
      subst an.
    iEval (rewrite -gprs_equiv) in "Hregs".
    iPoseProof (interp_gprs_regroup regs_tail_sub1 regs_tail_sub2) as "[Hto _]".
    iDestruct ("Hto" with "[Hregs Hx1]") as "[Hregs _]".
    { iSplitL "Hregs"; [ iExact "Hregs" | ].
      rewrite regs_tail_diff big_sepS_singleton. iExists _. iExact "Hx1". }
    iApply ("Hnext" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [-Hk] Hk").
    iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries asn_regs_ptsto]).
    iSplitR; [ done | ]. iSplitL "Hcsrs"; [ iExact "Hcsrs" | ].
    iSplitL "Hcommon"; [ iExact "Hcommon" | ].
    iSplitR "Htail"; [ | iExact "Htail" ].
    iEval (rewrite -gprs_equiv).
    iSplitL "Hregs"; [ iExact "Hregs" | iFrame "Hx2 Hms Hra" ].
  Qed.

  (* 's' -> the loop tail *)
  Lemma femtokernel_hbiss_safe :
    ⊢ ▷ block_safe femtokernel_virqhead_pre virtio_irq_head_addr -∗
      block_safe femtokernel_hbiss_pre handle_byte_is_s_addr.
  Proof.
    iIntros "IH" (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iDestruct (handler_code_take (a := handle_byte_is_s_addr) (b := femtokernel_hbiss_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtohbiss_verified (bv.of_N handle_byte_is_s_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries asn_regs_ptsto]) in "Hpost".
    iPoseProof (femtokernel_virqtail_safe with "IH") as "Hnext".
    iDestruct "Hpost" as "([%Han _] & Hcsrs & Hcommon & (Hregs & Hx1 & Hx2 & Hms & Hra) & Htail)";
      subst an.
    iEval (rewrite -gprs_equiv) in "Hregs".
    iPoseProof (interp_gprs_regroup regs_tail_sub1 regs_tail_sub2) as "[Hto _]".
    iDestruct ("Hto" with "[Hregs Hx1]") as "[Hregs _]".
    { iSplitL "Hregs"; [ iExact "Hregs" | ].
      rewrite regs_tail_diff big_sepS_singleton. iExists _. iExact "Hx1". }
    iApply ("Hnext" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [-Hk] Hk").
    iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries asn_regs_ptsto]).
    iSplitR; [ done | ]. iSplitL "Hcsrs"; [ iExact "Hcsrs" | ].
    iSplitL "Hcommon"; [ iExact "Hcommon" | ].
    iSplitR "Htail"; [ | iExact "Htail" ].
    iEval (rewrite -gprs_equiv).
    iFrame "Hregs Hx2 Hms Hra".
  Qed.

  (* any other byte -> the loop tail *)
  Lemma femtokernel_hbother_safe :
    ⊢ ▷ block_safe femtokernel_virqhead_pre virtio_irq_head_addr -∗
      block_safe femtokernel_hbother_pre handle_byte_other_addr.
  Proof.
    iIntros "IH" (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iDestruct (handler_code_take (a := handle_byte_other_addr) (b := femtokernel_hbother_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtohbother_verified (bv.of_N handle_byte_other_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries asn_regs_ptsto]) in "Hpost".
    iPoseProof (femtokernel_virqtail_safe with "IH") as "Hnext".
    iDestruct "Hpost" as "([%Han _] & Hcsrs & Hcommon & (Hregs & Hx1 & Hx2 & Hms & Hra) & Htail)";
      subst an.
    iEval (rewrite -gprs_equiv) in "Hregs".
    iPoseProof (interp_gprs_regroup regs_tail_sub1 regs_tail_sub2) as "[Hto _]".
    iDestruct ("Hto" with "[Hregs Hx1]") as "[Hregs _]".
    { iSplitL "Hregs"; [ iExact "Hregs" | ].
      rewrite regs_tail_diff big_sepS_singleton. iExists _. iExact "Hx1". }
    iApply ("Hnext" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [-Hk] Hk").
    iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries asn_regs_ptsto]).
    iSplitR; [ done | ]. iSplitL "Hcsrs"; [ iExact "Hcsrs" | ].
    iSplitL "Hcommon"; [ iExact "Hcommon" | ].
    iSplitR "Htail"; [ | iExact "Htail" ].
    iEval (rewrite -gprs_equiv).
    iFrame "Hregs Hx2 Hms Hra".
  Qed.

  (* decoder block 1: 's', or any other byte *)
  Lemma femtokernel_hb1_safe :
    ⊢ ▷ block_safe femtokernel_virqhead_pre virtio_irq_head_addr -∗
      block_safe femtokernel_hb1_pre handle_byte_block1_addr.
  Proof.
    iIntros "IH" (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iDestruct (handler_code_take (a := handle_byte_block1_addr) (b := femtokernel_hb1_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtohb1_verified (bv.of_N handle_byte_block1_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([[%Han _]|[%Han _]] & Hcsrs & Hcommon & Hctx
                           & [%s [%t6 [%a0 (Hst & Hx31 & Hx10 & Hrel)]]])"; subst an.
    - iDestruct "Hrel" as "[[_ Hrx]|[[%Hr _] _]]";
        last (exfalso; vm_compute in Hr; discriminate Hr).
      iPoseProof (femtokernel_hbiss_safe with "IH") as "Hnext".
      iApply ("Hnext" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [-Hk] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | ]. iSplitL "Hcsrs"; [ iExact "Hcsrs" | ].
      iSplitL "Hcommon"; [ iExact "Hcommon" | ].
      iSplitL "Hctx"; [ iExact "Hctx" | ].
      iExists s, t6, a0. iFrame "Hst Hx31 Hx10 Hrx".
    - iDestruct "Hrel" as "[[[%Hr _] _]|[_ Hrx]]";
        first (exfalso; vm_compute in Hr; discriminate Hr).
      iPoseProof (femtokernel_hbother_safe with "IH") as "Hnext".
      iApply ("Hnext" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [-Hk] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | ]. iSplitL "Hcsrs"; [ iExact "Hcsrs" | ].
      iSplitL "Hcommon"; [ iExact "Hcommon" | ].
      iSplitL "Hctx"; [ iExact "Hctx" | ].
      iExists s, t6, a0. iFrame "Hst Hx31 Hx10 Hrx".
  Qed.

  (* decoder block 0: 'r', or on to block 1 *)
  Lemma femtokernel_hb0_safe :
    ⊢ ▷ block_safe femtokernel_virqhead_pre virtio_irq_head_addr -∗
      block_safe femtokernel_hb0_pre handle_byte_block0_addr.
  Proof.
    iIntros "IH" (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iDestruct (handler_code_take (a := handle_byte_block0_addr) (b := femtokernel_hb0_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtohb0_verified (bv.of_N handle_byte_block0_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([[%Han _]|[%Han _]] & Hcsrs & Hcommon & Hctx
                           & [%s [%t6 [%a0 (Hst & Hx31 & Hx10 & Hrel)]]])"; subst an.
    - iDestruct "Hrel" as "[[_ Hrx]|[[%Hr _] _]]";
        last (exfalso; vm_compute in Hr; discriminate Hr).
      iPoseProof (femtokernel_hbisr_safe with "IH") as "Hnext".
      iApply ("Hnext" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [-Hk] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | ]. iSplitL "Hcsrs"; [ iExact "Hcsrs" | ].
      iSplitL "Hcommon"; [ iExact "Hcommon" | ].
      iSplitL "Hctx"; [ iExact "Hctx" | ].
      iExists s, t6, a0. iFrame "Hst Hx31 Hx10 Hrx".
    - iDestruct "Hrel" as "[[[%Hr _] _]|[_ Hrx]]";
        first (exfalso; vm_compute in Hr; discriminate Hr).
      iPoseProof (femtokernel_hb1_safe with "IH") as "Hnext".
      iApply ("Hnext" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [-Hk] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | ]. iSplitL "Hcsrs"; [ iExact "Hcsrs" | ].
      iSplitL "Hcommon"; [ iExact "Hcommon" | ].
      iSplitL "Hctx"; [ iExact "Hctx" | ].
      iExists s, t6, a0. iFrame "Hst Hx31 Hx10 Hrx".
  Qed.

  (* the loop body: read the event byte -> the decoder *)
  Lemma femtokernel_virqbody_safe :
    ⊢ ▷ block_safe femtokernel_virqhead_pre virtio_irq_head_addr -∗
      block_safe femtokernel_virqbody_pre virtio_irq_body_addr.
  Proof.
    iIntros "IH" (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iDestruct (handler_code_take (a := virtio_irq_body_addr) (b := femtokernel_virqbody_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtovirqbody_verified (bv.of_N virtio_irq_body_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iPoseProof (femtokernel_hb0_safe with "IH") as "Hnext".
    iDestruct "Hpost" as "([%Han _] & Hpost)"; subst an.
    iApply ("Hnext" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
    iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR; [ done | iExact "Hpost" ].
  Qed.

  (* the loop head: done -> exit; else the body *)
  Lemma femtokernel_virqhead_safe :
    ⊢ block_safe femtokernel_virqhead_pre virtio_irq_head_addr.
  Proof.
    iLöb as "IH".
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof femtokernel_virqexit_safe as "Hexit".
    iDestruct (handler_code_take (a := virtio_irq_head_addr) (b := femtokernel_virqhead_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtovirqhead_verified (bv.of_N virtio_irq_head_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iPoseProof (femtokernel_virqbody_safe with "IH") as "Hbody".
    iDestruct "Hpost" as "([[%Han _]|[%Han _]] & Hpost)"; subst an.
    - iApply ("Hexit" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | iExact "Hpost" ].
    - iApply ("Hbody" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | iExact "Hpost" ].
  Qed.

  (* virtio_btn_irq_handler, block 0 -> the loop head *)
  Lemma femtokernel_virq0_safe :
    ⊢ block_safe femtokernel_virq0_pre virtio_irq_block0_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof femtokernel_virqhead_safe as "Hnext".
    iDestruct (handler_code_take (a := virtio_irq_block0_addr) (b := femtokernel_virq0_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtovirq0_verified (bv.of_N virtio_irq_block0_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hpost)"; subst an.
    iApply ("Hnext" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
    iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR; [ done | iExact "Hpost" ].
  Qed.

  (* __button: the call *)
  Lemma femtokernel_button0_safe :
    ⊢ block_safe femtokernel_button0_pre button_block0_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof femtokernel_virq0_safe as "Hnext".
    iDestruct (handler_code_take (a := button_block0_addr) (b := femtokernel_button0_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtobutton0_verified (bv.of_N button_block0_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hpost)"; subst an.
    iApply ("Hnext" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
    iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR; [ done | iExact "Hpost" ].
  Qed.

  (* __isr block 0: the button, or on to isr1 *)
  Lemma femtokernel_isr0_safe :
    ⊢ block_safe femtokernel_isr0_pre isr_block0_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof femtokernel_button0_safe as "Htaken".
    iPoseProof femtokernel_isr1_safe as "Hfall".
    iDestruct (handler_code_take (a := isr_block0_addr) (b := femtokernel_isr0_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtoisr0_verified (bv.of_N isr_block0_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([[%Han _]|[%Han _]] & Hpost)"; subst an.
    - iApply ("Htaken" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | iExact "Hpost" ].
    - iApply ("Hfall" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | iExact "Hpost" ].
  Qed.

  (* handler_block0: an interrupt -> __isr; else block 1 *)
  Lemma femtokernel_handler0_safe :
    ⊢ block_safe femtokernel_handler0_pre handler_block0_addr.
  Proof.
    iIntros (csrs Hmpp) "Hpc Hnpc Hcode Hacc Hpre Hk".
    iPoseProof femtokernel_isr0_safe as "Htaken".
    iPoseProof femtokernel_handler1_safe as "Hfall".
    iDestruct (handler_code_take (a := handler_block0_addr) (b := femtokernel_handler0_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    iPoseProof (contract_femtohandler0_verified (bv.of_N handler_block0_addr) csrs) as "H".
    iApply (WP_loop_semTripleBlock with "[$Hpc $Hinstrs $Hnpc] Hpre H"). iClear "H".
    iIntros (an) "(Hpost & Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([[%Han _]|[%Han _]] & Hpost)"; subst an.
    - iApply ("Htaken" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | iExact "Hpost" ].
    - iApply ("Hfall" $! csrs with "[//] Hpc [$Hnpc] Hcode Hacc [Hpost] Hk").
      iEval (unfold asn_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
      iSplitR; [ done | iExact "Hpost" ].
  Qed.

  (* ---- the handler ----------------------------------------------------- *)

  (* Every trap from S- or U-mode is handled safely, the next one included:
     Löb induction over the traps, the later paid by the step between rr's
     mret and the next trap. *)
  Lemma femtokernel_handler_safe : ⊢ femto_handler_cont.
  Proof.
    iLöb as "IH".
    iIntros (priv ms ss pc Hpriv) "Hcode Hdata Htrap".
    iApply (femtokernel_trap_entry with "Htrap Hcode Hdata [] IH").
    all: first [ exact Hpriv | iApply femtokernel_handler0_safe ].
  Qed.

  (* ---------------------------------------------------------------------- *)
  (* The init chain, up to the first mret                                    *)
  (* ---------------------------------------------------------------------- *)

  (* Every init block at its address, in the pieces InitChain.v verifies. *)
  Definition femtokernel_init_blocks : list (N * Block) :=
    [ (entry_addr, femtokernel_entry_gen);
      (init_block0_addr, femtokernel_init0a_gen);
      (init0a2_addr, femtokernel_init0a2_gen);
      (init0b_addr, femtokernel_init0b_gen);
      (init0c_addr, femtokernel_init0c_gen);
      (init0d_addr, femtokernel_init0d_gen);
      (virtio_init_addr, femtokernel_virtio_v1_gen);
      (virtio_v2_addr, femtokernel_virtio_v2_gen);
      (virtio_v3_addr, femtokernel_virtio_v3_gen);
      (virtio_v4_addr, femtokernel_virtio_v4_gen);
      (init_block1_addr, femtokernel_init1a_gen);
      (init1b_addr, femtokernel_init1b_gen);
      (init1c_addr, femtokernel_init1c_gen);
      (init1d_addr, femtokernel_init1d_gen);
      (init1e_addr, femtokernel_init1e_gen) ]%list.

  Definition init_code : iProp Σ :=
    [∗ list] ab ∈ femtokernel_init_blocks, ptsto_instrs (bv.of_N ab.1) (filter_AST ab.2).

  Lemma init_code_take (a : N) (b : Block) :
    (a, b) ∈ femtokernel_init_blocks ->
    init_code ⊢ ptsto_instrs (bv.of_N a) (filter_AST b) ∗
                (ptsto_instrs (bv.of_N a) (filter_AST b) -∗ init_code).
  Proof.
    intros [i Hi]%list_elem_of_lookup.
    unfold init_code.
    exact (big_sepL_lookup_acc _ _ i (a, b) Hi).
  Qed.

  (* The handler's stack frame and spilled-ra word: kernel RAM the init
     chain does not touch, handed to the handler at the first trap. *)
  Definition asn_init_frame {Σ'} : Assertion Σ' :=
    asn_handler_frame ∗ asn_frame_word frame_ra_addr.
  Definition init_frame : iProp Σ :=
    asn.interpret (@asn_init_frame [ctx]) [env].

  (* What the init chain carries along untouched, for the first mret: the
     handler's code and frame, mtval (which no init block mentions), and the
     adversary's memory. *)
  Definition init_rest : iProp Σ :=
    handler_code ∗ init_frame ∗ bi_exist (λ v : Val ty_xlenbits, reg_pointsTo mtval v) ∗
    interp_pmp_addr_access liveAddrs mmioAddrs smode_pmpentries User.

  #[local] Typeclasses Opaque init_code init_frame.

  Definition init_block_safe (pre : Assertion ["a" :: ty_xlenbits]) (addr : N) : iProp Σ :=
    (reg_pointsTo pc (bv.of_N addr) -∗ bi_exist (λ npc : Val ty_xlenbits, reg_pointsTo nextpc npc) -∗
      init_code -∗ init_rest -∗ init_iprop_pre pre (bv.of_N addr) -∗ WP_loop)%I.

  Lemma regs_x1x2_sub : ({[x1; x2]} : gset (Reg ty_xlenbits)) ⊆ GPRS.
  Proof. solve_subseteq. Qed.

  (* init_block1's last piece: csrw mepc, mret into S-mode at adv_start.
     The machine is then in the state the adversary runs in; its first trap
     goes to the handler. *)
  Lemma femtokernel_init1e_safe : ⊢ init_block_safe femtokernel_init1e_pre init1e_addr.
  Proof.
    iIntros "Hpc Hnpc Hcode Hrest Hpre".
    iDestruct "Hrest" as "(Hhcode & Hframe & [%tv Hmtval] & HaccU)".
    iDestruct (init_code_take (a := init1e_addr) (b := femtokernel_init1e_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    pose proof (@contract_femtoinit1e_verified Σ sg rG (bv.of_N init1e_addr)) as Hc.
    (* explicit arguments: unifying ?PRE ?a against the interpreted
       precondition makes Coq compute the assertion *)
    iApply (WP_loop_semTripleBlock (init_iprop_pre femtokernel_init1e_pre) (bv.of_N init1e_addr)
              (filter_AST femtokernel_init1e_gen) (init_iprop_post femtokernel_init_post)
              with "[$Hpc $Hinstrs $Hnpc] Hpre []").
    { iStopProof. etrans; [ | exact Hc ]. by iIntros "_". }
    iIntros (an) "[Hpost Hepi]".
    iEval (unfold exec_instructions_epilogue) in "Hepi".
    iDestruct "Hepi" as "(Hpc & _ & Hnpc)".
    iEval (unfold init_iprop_post; cbn - [interp_ptstomem interp_pmp_entries asn_regs_ptsto]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hmtvec & [%c Hmcause] & [%d Hmideleg] & [%e Hmedeleg]
                           & [%ip Hmip] & [%ie Hmie] & Hmepc & Hmscratch & [%st Hstvec] & [%se Hsepc]
                           & [%sc Hscause] & [%ss Hsscratch] & Hmstatus & Hcurpriv
                           & Hregs & Hx1 & Hx2 & Hrx & Hpmp & Hinv & Hst)".
    subst an.
    (* all registers back to the adversary's *)
    iEval (rewrite -gprs_equiv) in "Hregs".
    iAssert (interp_gprs ∅) with "[Hregs Hx1 Hx2]" as "Hgprs".
    { rewrite -(interp_gprs_with_excluded regs_x1x2_sub).
      iSplitL "Hx1 Hx2"; [ | iExact "Hregs" ].
      rewrite big_sepS_union;
        [ | apply disjoint_singleton_l, not_elem_of_singleton; discriminate ].
      rewrite !big_sepS_singleton.
      iSplitL "Hx1"; iExists _; [ iExact "Hx1" | iExact "Hx2" ]. }
    iAssert (interp_pmp_addr_access liveAddrs mmioAddrs smode_pmpentries Supervisor)
      with "[HaccU]" as "Hacc".
    { iApply (interp_pmp_addr_access_not_machine with "HaccU"); discriminate. }
    iApply (loop_pre_WP_loop
              (femto_archstate Supervisor
                 {| ArchState.mtvec      := bv.of_N handler_block0_addr;
                    ArchState.pmpentries := smode_pmpentries;
                    ArchState.mpp        := User;
                    ArchState.mcause     := c;
                    ArchState.mtval      := tv;
                    ArchState.mscratch   := bv.of_N kernel_stack_top_addr;
                    ArchState.mepc       := bv.of_N adv_addr;
                    ArchState.mpie       := true;
                    ArchState.mie        := false;
                    ArchState.mideleg    := d;
                    ArchState.medeleg    := e |}
                 {| ArchState.stvec    := st;
                    ArchState.spp      := User;
                    ArchState.scause   := sc;
                    ArchState.sscratch := ss;
                    ArchState.sepc     := se;
                    ArchState.spie     := false;
                    ArchState.sie      := false |}
                 (bv.of_N adv_addr))).
    unfold loop_pre.
    iSplitR "Hhcode Hframe Hrx Hst Hinv".
    { unfold Step_pre.
      cbn [asn.interpret sep_contract_precondition RiscvPmpSpecification.sep_contract_step
                  ArchState.archstate_valuation femto_archstate femto_mstate].
      iFrame "Hacc Hgprs Hpmp Hmie Hmip Hcurpriv Hpc Hnpc Hmtvec Hstvec Hmstatus Hmepc Hsepc
              Hmideleg Hmedeleg Hmscratch Hmcause Hmtval Hsscratch Hscause".
      auto. }
    iSplitR.
    { iIntros "!> H'". iDestruct (M_CSRMod_machine with "H'") as %Heq. cbn in Heq. discriminate Heq. }
    iSplitL "Hhcode Hframe Hrx Hst Hinv".
    { iIntros "!> Htrap".
      iPoseProof femtokernel_handler_safe as "Hk".
      iApply ("Hk" $! Supervisor with "[] Hhcode [Hframe Hrx Hst Hinv] Htrap").
      - iPureIntro. discriminate.
      - unfold init_frame, asn_init_frame, handler_data, asn_handler_data.
        iEval (cbn - [interp_ptstomem]) in "Hframe".
        iDestruct "Hframe" as "[Hframe Hfra]".
        cbn - [interp_ptstomem].
        iFrame "Hframe Hrx Hfra Hinv".
        iExists bv.zero. iFrame "Hst". iSplit; [ iPureIntro; reflexivity | done ]. }
    iSplitR.
    { iIntros "!> H'". iDestruct (MRET_machine with "H'") as %Heq. cbn in Heq. discriminate Heq. }
    iIntros "!> H'". iDestruct (SRET_machine with "H'") as %Heq. cbn in Heq. discriminate Heq.
  Qed.

  Lemma femtokernel_init1d_safe : ⊢ init_block_safe femtokernel_init1d_pre init1d_addr.
  Proof.
    iIntros "Hpc Hnpc Hcode Hrest Hpre".
    iPoseProof femtokernel_init1e_safe as "Hnext".
    iDestruct (init_code_take (a := init1d_addr) (b := femtokernel_init1d_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    pose proof (@contract_femtoinit1d_verified Σ sg rG (bv.of_N init1d_addr)) as Hc.
    (* explicit arguments: unifying ?PRE ?a against the interpreted
       precondition makes Coq compute the assertion *)
    iApply (WP_loop_semTripleBlock (init_iprop_pre femtokernel_init1d_pre) (bv.of_N init1d_addr)
              (filter_AST femtokernel_init1d_gen) (init_iprop_post femtokernel_init1d_post)
              with "[$Hpc $Hinstrs $Hnpc] Hpre []").
    { iStopProof. etrans; [ | exact Hc ]. by iIntros "_". }
    iIntros (an) "[Hpost Hepi]".
    iEval (unfold exec_instructions_epilogue) in "Hepi".
    iDestruct "Hepi" as "(Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (unfold init_iprop_post; cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hpost)"; subst an.
    iApply ("Hnext" with "Hpc [$Hnpc] Hcode Hrest [Hpost]").
    iEval (unfold init_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR; [ done | iExact "Hpost" ].
  Qed.

  Lemma femtokernel_init1c_safe : ⊢ init_block_safe femtokernel_init1c_pre init1c_addr.
  Proof.
    iIntros "Hpc Hnpc Hcode Hrest Hpre".
    iPoseProof femtokernel_init1d_safe as "Hnext".
    iDestruct (init_code_take (a := init1c_addr) (b := femtokernel_init1c_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    pose proof (@contract_femtoinit1c_verified Σ sg rG (bv.of_N init1c_addr)) as Hc.
    (* explicit arguments: unifying ?PRE ?a against the interpreted
       precondition makes Coq compute the assertion *)
    iApply (WP_loop_semTripleBlock (init_iprop_pre femtokernel_init1c_pre) (bv.of_N init1c_addr)
              (filter_AST femtokernel_init1c_gen) (init_iprop_post femtokernel_init1c_post)
              with "[$Hpc $Hinstrs $Hnpc] Hpre []").
    { iStopProof. etrans; [ | exact Hc ]. by iIntros "_". }
    iIntros (an) "[Hpost Hepi]".
    iEval (unfold exec_instructions_epilogue) in "Hepi".
    iDestruct "Hepi" as "(Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (unfold init_iprop_post; cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hpost)"; subst an.
    iApply ("Hnext" with "Hpc [$Hnpc] Hcode Hrest [Hpost]").
    iEval (unfold init_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR; [ done | iExact "Hpost" ].
  Qed.

  Lemma femtokernel_init1b_safe : ⊢ init_block_safe femtokernel_init1b_pre init1b_addr.
  Proof.
    iIntros "Hpc Hnpc Hcode Hrest Hpre".
    iPoseProof femtokernel_init1c_safe as "Hnext".
    iDestruct (init_code_take (a := init1b_addr) (b := femtokernel_init1b_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    pose proof (@contract_femtoinit1b_verified Σ sg rG (bv.of_N init1b_addr)) as Hc.
    (* explicit arguments: unifying ?PRE ?a against the interpreted
       precondition makes Coq compute the assertion *)
    iApply (WP_loop_semTripleBlock (init_iprop_pre femtokernel_init1b_pre) (bv.of_N init1b_addr)
              (filter_AST femtokernel_init1b_gen) (init_iprop_post femtokernel_init1b_post)
              with "[$Hpc $Hinstrs $Hnpc] Hpre []").
    { iStopProof. etrans; [ | exact Hc ]. by iIntros "_". }
    iIntros (an) "[Hpost Hepi]".
    iEval (unfold exec_instructions_epilogue) in "Hepi".
    iDestruct "Hepi" as "(Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (unfold init_iprop_post; cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hpost)"; subst an.
    iApply ("Hnext" with "Hpc [$Hnpc] Hcode Hrest [Hpost]").
    iEval (unfold init_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR; [ done | iExact "Hpost" ].
  Qed.

  Lemma femtokernel_init1a_safe : ⊢ init_block_safe femtokernel_init1_pre init_block1_addr.
  Proof.
    iIntros "Hpc Hnpc Hcode Hrest Hpre".
    iPoseProof femtokernel_init1b_safe as "Hnext".
    iDestruct (init_code_take (a := init_block1_addr) (b := femtokernel_init1a_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    pose proof (@contract_femtoinit1a_verified Σ sg rG (bv.of_N init_block1_addr)) as Hc.
    (* explicit arguments: unifying ?PRE ?a against the interpreted
       precondition makes Coq compute the assertion *)
    iApply (WP_loop_semTripleBlock (init_iprop_pre femtokernel_init1_pre) (bv.of_N init_block1_addr)
              (filter_AST femtokernel_init1a_gen) (init_iprop_post femtokernel_init1a_post)
              with "[$Hpc $Hinstrs $Hnpc] Hpre []").
    { iStopProof. etrans; [ | exact Hc ]. by iIntros "_". }
    iIntros (an) "[Hpost Hepi]".
    iEval (unfold exec_instructions_epilogue) in "Hepi".
    iDestruct "Hepi" as "(Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (unfold init_iprop_post; cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hpost)"; subst an.
    iApply ("Hnext" with "Hpc [$Hnpc] Hcode Hrest [Hpost]").
    iEval (unfold init_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR; [ done | iExact "Hpost" ].
  Qed.

  Lemma femtokernel_virtio_v4_safe : ⊢ init_block_safe femtokernel_virtio_v4_pre virtio_v4_addr.
  Proof.
    iIntros "Hpc Hnpc Hcode Hrest Hpre".
    iPoseProof femtokernel_init1a_safe as "Hnext".
    iDestruct (init_code_take (a := virtio_v4_addr) (b := femtokernel_virtio_v4_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    pose proof (@contract_femtovirtio_v4_verified Σ sg rG (bv.of_N virtio_v4_addr)) as Hc.
    (* explicit arguments: unifying ?PRE ?a against the interpreted
       precondition makes Coq compute the assertion *)
    iApply (WP_loop_semTripleBlock (init_iprop_pre femtokernel_virtio_v4_pre) (bv.of_N virtio_v4_addr)
              (filter_AST femtokernel_virtio_v4_gen) (init_iprop_post femtokernel_virtio_init_post)
              with "[$Hpc $Hinstrs $Hnpc] Hpre []").
    { iStopProof. etrans; [ | exact Hc ]. by iIntros "_". }
    iIntros (an) "[Hpost Hepi]".
    iEval (unfold exec_instructions_epilogue) in "Hepi".
    iDestruct "Hepi" as "(Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (unfold init_iprop_post; cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hpost)"; subst an.
    iApply ("Hnext" with "Hpc [$Hnpc] Hcode Hrest [Hpost]").
    iEval (unfold init_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR; [ done | iExact "Hpost" ].
  Qed.

  Lemma femtokernel_virtio_v3_safe : ⊢ init_block_safe femtokernel_virtio_v3_pre virtio_v3_addr.
  Proof.
    iIntros "Hpc Hnpc Hcode Hrest Hpre".
    iPoseProof femtokernel_virtio_v4_safe as "Hnext".
    iDestruct (init_code_take (a := virtio_v3_addr) (b := femtokernel_virtio_v3_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    pose proof (@contract_femtovirtio_v3_verified Σ sg rG (bv.of_N virtio_v3_addr)) as Hc.
    (* explicit arguments: unifying ?PRE ?a against the interpreted
       precondition makes Coq compute the assertion *)
    iApply (WP_loop_semTripleBlock (init_iprop_pre femtokernel_virtio_v3_pre) (bv.of_N virtio_v3_addr)
              (filter_AST femtokernel_virtio_v3_gen) (init_iprop_post femtokernel_virtio_v3_post)
              with "[$Hpc $Hinstrs $Hnpc] Hpre []").
    { iStopProof. etrans; [ | exact Hc ]. by iIntros "_". }
    iIntros (an) "[Hpost Hepi]".
    iEval (unfold exec_instructions_epilogue) in "Hepi".
    iDestruct "Hepi" as "(Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (unfold init_iprop_post; cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hpost)"; subst an.
    iApply ("Hnext" with "Hpc [$Hnpc] Hcode Hrest [Hpost]").
    iEval (unfold init_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR; [ done | iExact "Hpost" ].
  Qed.

  Lemma femtokernel_virtio_v2_safe : ⊢ init_block_safe femtokernel_virtio_v2_pre virtio_v2_addr.
  Proof.
    iIntros "Hpc Hnpc Hcode Hrest Hpre".
    iPoseProof femtokernel_virtio_v3_safe as "Hnext".
    iDestruct (init_code_take (a := virtio_v2_addr) (b := femtokernel_virtio_v2_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    pose proof (@contract_femtovirtio_v2_verified Σ sg rG (bv.of_N virtio_v2_addr)) as Hc.
    (* explicit arguments: unifying ?PRE ?a against the interpreted
       precondition makes Coq compute the assertion *)
    iApply (WP_loop_semTripleBlock (init_iprop_pre femtokernel_virtio_v2_pre) (bv.of_N virtio_v2_addr)
              (filter_AST femtokernel_virtio_v2_gen) (init_iprop_post femtokernel_virtio_v2_post)
              with "[$Hpc $Hinstrs $Hnpc] Hpre []").
    { iStopProof. etrans; [ | exact Hc ]. by iIntros "_". }
    iIntros (an) "[Hpost Hepi]".
    iEval (unfold exec_instructions_epilogue) in "Hepi".
    iDestruct "Hepi" as "(Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (unfold init_iprop_post; cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hpost)"; subst an.
    iApply ("Hnext" with "Hpc [$Hnpc] Hcode Hrest [Hpost]").
    iEval (unfold init_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR; [ done | iExact "Hpost" ].
  Qed.

  Lemma femtokernel_virtio_v1_safe : ⊢ init_block_safe femtokernel_virtio_init_pre virtio_init_addr.
  Proof.
    iIntros "Hpc Hnpc Hcode Hrest Hpre".
    iPoseProof femtokernel_virtio_v2_safe as "Hnext".
    iDestruct (init_code_take (a := virtio_init_addr) (b := femtokernel_virtio_v1_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    pose proof (@contract_femtovirtio_v1_verified Σ sg rG (bv.of_N virtio_init_addr)) as Hc.
    (* explicit arguments: unifying ?PRE ?a against the interpreted
       precondition makes Coq compute the assertion *)
    iApply (WP_loop_semTripleBlock (init_iprop_pre femtokernel_virtio_init_pre) (bv.of_N virtio_init_addr)
              (filter_AST femtokernel_virtio_v1_gen) (init_iprop_post femtokernel_virtio_v1_post)
              with "[$Hpc $Hinstrs $Hnpc] Hpre []").
    { iStopProof. etrans; [ | exact Hc ]. by iIntros "_". }
    iIntros (an) "[Hpost Hepi]".
    iEval (unfold exec_instructions_epilogue) in "Hepi".
    iDestruct "Hepi" as "(Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (unfold init_iprop_post; cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hpost)"; subst an.
    iApply ("Hnext" with "Hpc [$Hnpc] Hcode Hrest [Hpost]").
    iEval (unfold init_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR; [ done | iExact "Hpost" ].
  Qed.

  Lemma femtokernel_init0d_safe : ⊢ init_block_safe femtokernel_init0d_pre init0d_addr.
  Proof.
    iIntros "Hpc Hnpc Hcode Hrest Hpre".
    iPoseProof femtokernel_virtio_v1_safe as "Hnext".
    iDestruct (init_code_take (a := init0d_addr) (b := femtokernel_init0d_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    pose proof (@contract_femtoinit0d_verified Σ sg rG (bv.of_N init0d_addr)) as Hc.
    (* explicit arguments: unifying ?PRE ?a against the interpreted
       precondition makes Coq compute the assertion *)
    iApply (WP_loop_semTripleBlock (init_iprop_pre femtokernel_init0d_pre) (bv.of_N init0d_addr)
              (filter_AST femtokernel_init0d_gen) (init_iprop_post femtokernel_init0d_post)
              with "[$Hpc $Hinstrs $Hnpc] Hpre []").
    { iStopProof. etrans; [ | exact Hc ]. by iIntros "_". }
    iIntros (an) "[Hpost Hepi]".
    iEval (unfold exec_instructions_epilogue) in "Hepi".
    iDestruct "Hepi" as "(Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (unfold init_iprop_post; cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hpost)"; subst an.
    iApply ("Hnext" with "Hpc [$Hnpc] Hcode Hrest [Hpost]").
    iEval (unfold init_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR; [ done | iExact "Hpost" ].
  Qed.

  Lemma femtokernel_init0c_safe : ⊢ init_block_safe femtokernel_init0c_pre init0c_addr.
  Proof.
    iIntros "Hpc Hnpc Hcode Hrest Hpre".
    iPoseProof femtokernel_init0d_safe as "Hnext".
    iDestruct (init_code_take (a := init0c_addr) (b := femtokernel_init0c_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    pose proof (@contract_femtoinit0c_verified Σ sg rG (bv.of_N init0c_addr)) as Hc.
    (* explicit arguments: unifying ?PRE ?a against the interpreted
       precondition makes Coq compute the assertion *)
    iApply (WP_loop_semTripleBlock (init_iprop_pre femtokernel_init0c_pre) (bv.of_N init0c_addr)
              (filter_AST femtokernel_init0c_gen) (init_iprop_post femtokernel_init0c_post)
              with "[$Hpc $Hinstrs $Hnpc] Hpre []").
    { iStopProof. etrans; [ | exact Hc ]. by iIntros "_". }
    iIntros (an) "[Hpost Hepi]".
    iEval (unfold exec_instructions_epilogue) in "Hepi".
    iDestruct "Hepi" as "(Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (unfold init_iprop_post; cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hpost)"; subst an.
    iApply ("Hnext" with "Hpc [$Hnpc] Hcode Hrest [Hpost]").
    iEval (unfold init_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR; [ done | iExact "Hpost" ].
  Qed.

  Lemma femtokernel_init0b_safe : ⊢ init_block_safe femtokernel_init0b_pre init0b_addr.
  Proof.
    iIntros "Hpc Hnpc Hcode Hrest Hpre".
    iPoseProof femtokernel_init0c_safe as "Hnext".
    iDestruct (init_code_take (a := init0b_addr) (b := femtokernel_init0b_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    pose proof (@contract_femtoinit0b_verified Σ sg rG (bv.of_N init0b_addr)) as Hc.
    (* explicit arguments: unifying ?PRE ?a against the interpreted
       precondition makes Coq compute the assertion *)
    iApply (WP_loop_semTripleBlock (init_iprop_pre femtokernel_init0b_pre) (bv.of_N init0b_addr)
              (filter_AST femtokernel_init0b_gen) (init_iprop_post femtokernel_init0b_post)
              with "[$Hpc $Hinstrs $Hnpc] Hpre []").
    { iStopProof. etrans; [ | exact Hc ]. by iIntros "_". }
    iIntros (an) "[Hpost Hepi]".
    iEval (unfold exec_instructions_epilogue) in "Hepi".
    iDestruct "Hepi" as "(Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (unfold init_iprop_post; cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hpost)"; subst an.
    iApply ("Hnext" with "Hpc [$Hnpc] Hcode Hrest [Hpost]").
    iEval (unfold init_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR; [ done | iExact "Hpost" ].
  Qed.

  Lemma femtokernel_init0a2_safe : ⊢ init_block_safe femtokernel_init0a2_pre init0a2_addr.
  Proof.
    iIntros "Hpc Hnpc Hcode Hrest Hpre".
    iPoseProof femtokernel_init0b_safe as "Hnext".
    iDestruct (init_code_take (a := init0a2_addr) (b := femtokernel_init0a2_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    pose proof (@contract_femtoinit0a2_verified Σ sg rG (bv.of_N init0a2_addr)) as Hc.
    (* explicit arguments: unifying ?PRE ?a against the interpreted
       precondition makes Coq compute the assertion *)
    iApply (WP_loop_semTripleBlock (init_iprop_pre femtokernel_init0a2_pre) (bv.of_N init0a2_addr)
              (filter_AST femtokernel_init0a2_gen) (init_iprop_post femtokernel_init0a2_post)
              with "[$Hpc $Hinstrs $Hnpc] Hpre []").
    { iStopProof. etrans; [ | exact Hc ]. by iIntros "_". }
    iIntros (an) "[Hpost Hepi]".
    iEval (unfold exec_instructions_epilogue) in "Hepi".
    iDestruct "Hepi" as "(Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (unfold init_iprop_post; cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hpost)"; subst an.
    iApply ("Hnext" with "Hpc [$Hnpc] Hcode Hrest [Hpost]").
    iEval (unfold init_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR; [ done | iExact "Hpost" ].
  Qed.

  Lemma femtokernel_init0a_safe : ⊢ init_block_safe femtokernel_init0a_pre init_block0_addr.
  Proof.
    iIntros "Hpc Hnpc Hcode Hrest Hpre".
    iPoseProof femtokernel_init0a2_safe as "Hnext".
    iDestruct (init_code_take (a := init_block0_addr) (b := femtokernel_init0a_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    pose proof (@contract_femtoinit0a_verified Σ sg rG (bv.of_N init_block0_addr)) as Hc.
    (* explicit arguments: unifying ?PRE ?a against the interpreted
       precondition makes Coq compute the assertion *)
    iApply (WP_loop_semTripleBlock (init_iprop_pre femtokernel_init0a_pre) (bv.of_N init_block0_addr)
              (filter_AST femtokernel_init0a_gen) (init_iprop_post femtokernel_init0a_post)
              with "[$Hpc $Hinstrs $Hnpc] Hpre []").
    { iStopProof. etrans; [ | exact Hc ]. by iIntros "_". }
    iIntros (an) "[Hpost Hepi]".
    iEval (unfold exec_instructions_epilogue) in "Hepi".
    iDestruct "Hepi" as "(Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (unfold init_iprop_post; cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hpost)"; subst an.
    iApply ("Hnext" with "Hpc [$Hnpc] Hcode Hrest [Hpost]").
    iEval (unfold init_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR; [ done | iExact "Hpost" ].
  Qed.

  Lemma femtokernel_entry_safe : ⊢ init_block_safe femtokernel_entry_pre entry_addr.
  Proof.
    iIntros "Hpc Hnpc Hcode Hrest Hpre".
    iPoseProof femtokernel_init0a_safe as "Hnext".
    iDestruct (init_code_take (a := entry_addr) (b := femtokernel_entry_gen) with "Hcode")
      as "[Hinstrs Hcode]"; first solve_elem_of.
    pose proof (@contract_femtoentry_verified Σ sg rG (bv.of_N entry_addr)) as Hc.
    (* explicit arguments: unifying ?PRE ?a against the interpreted
       precondition makes Coq compute the assertion *)
    iApply (WP_loop_semTripleBlock (init_iprop_pre femtokernel_entry_pre) (bv.of_N entry_addr)
              (filter_AST femtokernel_entry_gen) (init_iprop_post femtokernel_entry_post)
              with "[$Hpc $Hinstrs $Hnpc] Hpre []").
    { iStopProof. etrans; [ | exact Hc ]. by iIntros "_". }
    iIntros (an) "[Hpost Hepi]".
    iEval (unfold exec_instructions_epilogue) in "Hepi".
    iDestruct "Hepi" as "(Hpc & Hinstrs & Hnpc)".
    iSpecialize ("Hcode" with "Hinstrs").
    iEval (unfold init_iprop_post; cbn - [interp_ptstomem interp_pmp_entries]) in "Hpost".
    iDestruct "Hpost" as "([%Han _] & Hpost)"; subst an.
    iApply ("Hnext" with "Hpc [$Hnpc] Hcode Hrest [Hpost]").
    iEval (unfold init_iprop_pre; cbn - [interp_ptstomem interp_pmp_entries]).
    iSplitR; [ done | iExact "Hpost" ].
  Qed.

  (* The kernel from its first instruction: init, then the adversary with
     the handler behind every trap. *)
  Lemma femtokernel_init_safe :
    ⊢ reg_pointsTo pc (bv.of_N entry_addr) -∗
      bi_exist (λ npc : Val ty_xlenbits, reg_pointsTo nextpc npc) -∗
      init_code -∗ handler_code -∗ init_frame -∗
      bi_exist (λ v : Val ty_xlenbits, reg_pointsTo mtval v) -∗
      interp_pmp_addr_access liveAddrs mmioAddrs smode_pmpentries User -∗
      init_iprop_pre femtokernel_entry_pre (bv.of_N entry_addr) -∗
      WP_loop.
  Proof.
    iIntros "Hpc Hnpc Hcode Hhcode Hframe Hmtval Hacc Hpre".
    iApply (femtokernel_entry_safe with "Hpc Hnpc Hcode [$Hhcode $Hframe $Hmtval $Hacc] Hpre").
  Qed.

End HandlerEnds.
