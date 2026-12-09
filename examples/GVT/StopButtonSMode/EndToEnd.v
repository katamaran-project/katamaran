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
     RiscvPmp.GVT.StopButtonSMode.Kernel
     RiscvPmp.GVT.StopButtonSMode.BlockVerification
     RiscvPmp.GVT.StopButtonSMode.Integrity.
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
Import RiscvPmpIrisAdeqParameters.
Import RiscvPmpSemantics.
Import SmallStepNotations.

(* The end-to-end integrity theorem for the S-mode StopButton femtokernel.
   Structured as the case study's (case_study/RiscvPmp/FemtoKernel/
   Integrity.v, BlockVerification.v): the initial memory and registers are
   two bundled hypotheses, the memory split is a plain entailment, and the
   IO invariant is allocated in the end-to-end proof. Unlike the case study
   there is no phantom execution: GVT uses the unary mem_res and the iostate
   ghost state. *)

(* ------------------------------------------------------------------------ *)
(* Memory contents and points-to chunks                                     *)
(* ------------------------------------------------------------------------ *)

(* From StopButtonUMode.v; nothing here depends on the S-mode kernel, so
   this part can move to a shared file when the U-mode port happens. *)

Definition mem_has_word (μ : Memory) (a : Val ty_word) (w : Val ty_word) : Prop :=
  exists v0 v1 v2 v3, map (memory_ram μ) (bv.seq a 4) = [v0; v1; v2; v3]%list /\ bv.app v0 (bv.app v1 (bv.app v2 (bv.app v3 bv.nil))) = w.

(* byte order correct? *)
Definition mem_has_instr (μ : Memory) (a : Val ty_word) (instr : AST) : Prop :=
  exists w, mem_has_word μ a w /\ pure_decode w = instr.

Fixpoint mem_has_instrs (μ : Memory) (a : Val ty_word) (instrs : list AST) : Prop :=
  match instrs with
  | cons inst instrs => mem_has_instr μ a inst /\ mem_has_instrs μ (bv.add (bv.of_N 4) a) instrs
  | nil => True
  end.

(* Every four bytes form some word. *)
Lemma mem_has_word_any (μ : Memory) (a : Val ty_word) : ∃ w, mem_has_word μ a w.
Proof.
  unfold mem_has_word. change (seq 0 ?x) with [0;1;2;3]%nat.
  cbn - [bv.of_Z bv.unsigned].
  do 5 eexists. split; reflexivity.
Qed.

Section MemoryChunks.
  Context `{sg : sailGS Σ}.


  Lemma intro_ptstomem_word v0 v1 v2 v3 (a : Val ty_word) :
    interp_ptsto (bv.of_Z (0 + bv.unsigned a)) v0 ∗
    interp_ptsto (bv.of_Z (1 + bv.unsigned a)) v1 ∗
    interp_ptsto (bv.of_Z (2 + bv.unsigned a)) v2 ∗
    interp_ptsto (bv.of_Z (3 + bv.unsigned a)) v3 ⊢
      interp_ptstomem (width := 4) a (bv.app v0 (bv.app v1 (bv.app v2 (bv.app v3 bv.nil)))).
  Proof.
    iIntros "(Hmema & Hmema1 & Hmema2 & Hmema3)".
    unfold interp_ptstomem.
    rewrite ?bv.appView_app.
    replace (@bv.of_Z xlenbits (0 + bv.unsigned a)%Z) with a by now rewrite bv.of_Z_unsigned.
    replace (@bv.of_Z xlenbits (1 + bv.unsigned a)%Z) with (bv.add bv.one a) by now rewrite <-bv.of_Z_add, bv.of_Z_unsigned.
    replace (@bv.of_Z xlenbits (2 + bv.unsigned a)%Z) with (bv.add bv.one (bv.add bv.one a)).
    replace (@bv.of_Z xlenbits (3 + bv.unsigned a)%Z) with (bv.add bv.one (bv.add bv.one (bv.add bv.one a))).
    now iFrame.
    rewrite ?bv.add_assoc.
    change (bv.add _ bv.one) with (@bv.of_Z xlenbits 3).
    now rewrite <-bv.of_Z_add, bv.of_Z_unsigned.
    rewrite ?bv.add_assoc.
    now rewrite <-bv.of_Z_add, bv.of_Z_unsigned.
  Qed.

  (* bv.seq of a word, spelled out. *)
  Lemma bv_seq4 {n} (a : bv n) :
    bv.seq a 4 = [bv.of_Z (0 + bv.unsigned a); bv.of_Z (1 + bv.unsigned a);
                  bv.of_Z (2 + bv.unsigned a); bv.of_Z (3 + bv.unsigned a)]%list.
  Proof. reflexivity. Qed.

  Lemma intro_ptstomem_word2 {μ : Memory} {a : Val ty_word} {v : Val ty_word} :
    mem_has_word μ a v ->
    ([∗ list] a' ∈ bv.seq a 4, interp_ptsto a' ((memory_ram μ) a')) ⊢ interp_ptstomem (width := 4) a v.
  Proof.
    iIntros (Hmhw) "Hmem".
    destruct Hmhw as (v0 & v1 & v2 & v3 & Heqμ & Heqv).
    rewrite bv_seq4 in Heqμ |- *. cbn in Heqμ.
    inversion Heqμ; subst.
    rewrite !big_sepL_cons.
    iDestruct "Hmem" as "(Hmema & Hmema1 & Hmema2 & Hmema3 & _)".
    iApply (intro_ptstomem_word with "[$Hmema $Hmema1 $Hmema2 $Hmema3]").
  Qed.

  (* Four bytes of RAM hold some word. *)
  Lemma intro_ptstomem_any {μ : Memory} {a : Addr} :
    ([∗ list] a' ∈ bv.seq a 4, interp_ptsto a' ((memory_ram μ) a')) ⊢
      ∃ v : Val ty_word, interp_ptstomem (width := 4) a v.
  Proof.
    destruct (mem_has_word_any μ a) as [w Hw].
    iIntros "Hmem". iExists w. iApply (intro_ptstomem_word2 Hw with "Hmem").
  Qed.

  Lemma intro_ptsto_instr {μ : Memory} {a : Val ty_word} {instr : AST} :
    (4 + bv.unsigned a < 2 ^ Z.of_nat xlenbits)%Z ->
    mem_has_instr μ a instr ->
    ([∗ list] a' ∈ bv.seq a 4, interp_ptsto a' ((memory_ram μ) a'))
      ⊢ interp_ptsto_instr a instr.
  Proof.
    iIntros (Hrep (v & Hmhw & Heq)) "Hmem".
    iExists v.
    iSplitL; last done.
    now iApply (intro_ptstomem_word2 Hmhw).
  Qed.

  Lemma intro_ptsto_instrs {μ : Memory} {a : Val ty_word} {instrs : list AST} :
    (4 * Z.of_nat (length instrs) + bv.unsigned a < 2 ^ Z.of_nat xlenbits)%Z ->
    mem_has_instrs μ a instrs ->
    ([∗ list] a' ∈ bv.seq a (4 * Z.of_nat (length instrs)), interp_ptsto a' ((memory_ram μ) a'))
      ⊢ ptsto_instrs a instrs.
  Proof.
    assert (word > 0) by now compute.
    iIntros (Hrep Hmeminstrs) "Hmem".
    iInduction instrs as [|instr instrs] "IH" forall (a Hrep Hmeminstrs).
    - done.
    - replace (4 * Z.of_nat (length (instr :: instrs)))%Z
        with (4 + 4 * Z.of_nat (length instrs))%Z in * by (cbn; lia).
      rewrite bv.seq_add ?big_opL_app; [|lia..].
      destruct Hmeminstrs as [Hinstr Hmeminstrs].
      iDestruct "Hmem" as "[Hmema Hmema4]".
      cbv [ptsto_instrs].
      iSplitL "Hmema".
      + iApply (intro_ptsto_instr with "Hmema"); auto; Lia.lia.
      + rewrite (@bv.add_comm _ a bv_instrsize).
        iApply ("IH" with "[%] [% //] [-]"); last done.
        pose proof (bv.unsigned_bounds a). change word with xlenbits in *.
        rewrite -bv.unsigned_add_small; change (bv.unsigned (bv.of_N 4)) with 4%Z; lia.
  Qed.

  Lemma intro_ptstoSthL {μ : Memory} {addrs : list Addr} :
    ([∗ list] a' ∈ addrs, interp_ptsto a' ((memory_ram μ) a')) ⊢ ptstoSthL addrs.
  Proof.
    induction addrs as [|a l]; cbn.
    - now iIntros "_".
    - iIntros "[Hmema Hmem]".
      iSplitL "Hmema".
      + now iExists ((memory_ram μ) a).
      + now iApply IHl.
  Qed.

  (* The heap's live RAM bytes are not MMIO. *)
  Lemma live_interp_ptsto (μ : Memory) :
    ([∗ list] a ∈ liveAddrs, gen_heap.pointsto a (dfrac.DfracOwn 1) (memory_ram μ a)) ⊢
      [∗ list] a ∈ liveAddrs, interp_ptsto a (memory_ram μ a).
  Proof.
    iIntros "H". iApply (big_sepL_mono with "H").
    iIntros (k a Hk) "Ha". unfold interp_ptsto. iFrame. iPureIntro.
    rewrite withinMMIO_one. intros Hm.
    apply list_elem_of_lookup_2 in Hk.
    eapply mmio_ram_False; eassumption.
  Qed.

  (* The same for the MMIO side: the IO register's bytes. *)
  Lemma intro_mmio_word v0 v1 v2 v3 (a : Val ty_word) :
    interp_mmio_ptsto (bv.of_Z (0 + bv.unsigned a)) v0 ∗
    interp_mmio_ptsto (bv.of_Z (1 + bv.unsigned a)) v1 ∗
    interp_mmio_ptsto (bv.of_Z (2 + bv.unsigned a)) v2 ∗
    interp_mmio_ptsto (bv.of_Z (3 + bv.unsigned a)) v3 ⊢
      interp_mmio_ptstommio (width := 4) a (bv.app v0 (bv.app v1 (bv.app v2 (bv.app v3 bv.nil)))).
  Proof.
    iIntros "(Hmema & Hmema1 & Hmema2 & Hmema3)".
    unfold interp_mmio_ptstommio.
    rewrite ?bv.appView_app.
    replace (@bv.of_Z xlenbits (0 + bv.unsigned a)%Z) with a by now rewrite bv.of_Z_unsigned.
    replace (@bv.of_Z xlenbits (1 + bv.unsigned a)%Z) with (bv.add bv.one a) by now rewrite <-bv.of_Z_add, bv.of_Z_unsigned.
    replace (@bv.of_Z xlenbits (2 + bv.unsigned a)%Z) with (bv.add bv.one (bv.add bv.one a)).
    replace (@bv.of_Z xlenbits (3 + bv.unsigned a)%Z) with (bv.add bv.one (bv.add bv.one (bv.add bv.one a))).
    now iFrame.
    rewrite ?bv.add_assoc.
    change (bv.add _ bv.one) with (@bv.of_Z xlenbits 3).
    now rewrite <-bv.of_Z_add, bv.of_Z_unsigned.
    rewrite ?bv.add_assoc.
    now rewrite <-bv.of_Z_add, bv.of_Z_unsigned.
  Qed.

  Lemma intro_mmio_word2 {μ : Memory} {a : Val ty_word} {v : Val ty_word} :
    mem_has_word μ a v ->
    ([∗ list] a' ∈ bv.seq a 4, interp_mmio_ptsto a' ((memory_ram μ) a')) ⊢
      interp_mmio_ptstommio (width := 4) a v.
  Proof.
    iIntros (Hmhw) "Hmem".
    destruct Hmhw as (v0 & v1 & v2 & v3 & Heqμ & Heqv).
    rewrite bv_seq4 in Heqμ |- *. cbn in Heqμ.
    inversion Heqμ; subst.
    rewrite !big_sepL_cons.
    iDestruct "Hmem" as "(Hmema & Hmema1 & Hmema2 & Hmema3 & _)".
    iApply (intro_mmio_word with "[$Hmema $Hmema1 $Hmema2 $Hmema3]").
  Qed.

  Lemma intro_io_register {μ : Memory} {w : Val ty_word} :
    mem_has_word μ ioRegBase w ->
    ([∗ list] a ∈ ioRegAddrs, gen_heap.pointsto a (dfrac.DfracOwn 1) (memory_ram μ a)) ⊢
      interp_mmio_ptstommio (width := 4) ioRegBase w.
  Proof.
    iIntros (Hw) "H".
    iApply (intro_mmio_word2 Hw).
    change (bv.seq ioRegBase 4) with ioRegAddrs.
    iApply (big_sepL_mono with "H").
    iIntros (k a Hk) "Ha". unfold interp_mmio_ptsto. iFrame. iPureIntro.
    apply withinMMIO_one, ioRegAddrs_mmio.
    by eapply list_elem_of_lookup_2.
  Qed.
End MemoryChunks.

(* ------------------------------------------------------------------------ *)
(* The memory layout                                                        *)
(* ------------------------------------------------------------------------ *)

(* The kernel's code blocks in address order (Kernel.v,
   femtokernel_block_layout). Integrity.v's two block lists are
   rearrangements of the same pieces. *)
Definition code_entry : list (N * Block) :=
  [ (entry_addr, femtokernel_entry_gen) ].
Definition code_virtio : list (N * Block) :=
  [ (virtio_init_addr, femtokernel_virtio_v1_gen);
    (virtio_v2_addr, femtokernel_virtio_v2_gen);
    (virtio_v3_addr, femtokernel_virtio_v3_gen);
    (virtio_v4_addr, femtokernel_virtio_v4_gen) ].
Definition code_virq : list (N * Block) :=
  [ (virtio_irq_block0_addr, femtokernel_virq0_gen);
    (virtio_irq_head_addr, femtokernel_virqhead_gen);
    (virtio_irq_body_addr, femtokernel_virqbody_gen);
    (virtio_irq_tail_addr, femtokernel_virqtail_gen);
    (virtio_irq_exit_addr, femtokernel_virqexit_gen);
    (handle_byte_block0_addr, femtokernel_hb0_gen);
    (handle_byte_block1_addr, femtokernel_hb1_gen);
    (handle_byte_other_addr, femtokernel_hbother_gen);
    (handle_byte_is_r_addr, femtokernel_hbisr_gen);
    (handle_byte_is_s_addr, femtokernel_hbiss_gen) ].
Definition code_init0 : list (N * Block) :=
  [ (init_block0_addr, femtokernel_init0a_gen);
    (init0a2_addr, femtokernel_init0a2_gen);
    (init0b_addr, femtokernel_init0b_gen);
    (init0c_addr, femtokernel_init0c_gen);
    (init0d_addr, femtokernel_init0d_gen) ].
Definition code_init1 : list (N * Block) :=
  [ (init_block1_addr, femtokernel_init1a_gen);
    (init1b_addr, femtokernel_init1b_gen);
    (init1c_addr, femtokernel_init1c_gen);
    (init1d_addr, femtokernel_init1d_gen);
    (init1e_addr, femtokernel_init1e_gen) ].
Definition code_handler : list (N * Block) :=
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
    (rr_addr, femtokernel_rr_gen) ].

Definition femtokernel_code_blocks : list (N * Block) :=
  code_entry ++ code_virtio ++ code_virq ++ code_init0 ++ code_init1 ++ code_handler.

Lemma init_blocks_split :
  femtokernel_init_blocks = (code_entry ++ code_init0 ++ code_virtio ++ code_init1)%list.
Proof. reflexivity. Qed.

Lemma handler_blocks_split :
  femtokernel_handler_blocks = (code_handler ++ code_virq)%list.
Proof. reflexivity. Qed.

(* The bytes of a block, and of the whole kernel code. *)
Definition block_bytes (ab : N * Block) : list Addr :=
  bv.seq (@bv.of_N word ab.1) (4 * Z.of_nat (length (filter_AST ab.2))).
Definition code_bytes : list Addr := femtokernel_code_blocks ≫= block_bytes.

(* Live RAM, in address order (model addresses):
     [0x14000, 0x145d0)  kernel code            code_bytes
     [0x145d0, 0x18000)  rest of the code region code_tail (dropped)
     [0x18000, 0x1c000)  adversary ROM          advRomAddrs
     [0x1c000, 0x1c008)  IO register, LED word  MMIO, not live
     [0x1c008, 0x1d000)  unused kernel RAM      kram_low  (dropped)
     [0x1d000, 0x1f004)  virtqueue, rx buffer   MMIO, not live
     [0x1f004, 0x1f008)  rx_used_seen           rx_bytes
     [0x1f008, 0x1ffcc)  stack below the frame  kram_mid  (dropped)
     [0x1ffcc, 0x20000)  spilled ra, frame      frame_bytes
     [0x20000, 0x24000)  adversary RAM          advRamAddrs
   The dropped bytes are kernel memory nobody needs; the PMP gives S no
   access to them. *)
Definition code_tail : list Addr :=
  bv.seq (bv.of_N data_addr) (Z.of_N (adv_addr - data_addr)).
Definition kram_low : list Addr :=
  bv.seq (bv.of_N (kernel_ram_start_addr + 8)) (Z.of_N (virtq_mem_addr - (kernel_ram_start_addr + 8))).
Definition rx_bytes : list Addr :=
  bv.seq (bv.of_N rx_used_seen_addr) 4.
Definition kram_mid : list Addr :=
  bv.seq (bv.of_N (rx_used_seen_addr + 4)) (Z.of_N (frame_ra_addr - (rx_used_seen_addr + 4))).
Definition frame_bytes : list Addr :=
  bv.seq (bv.of_N frame_ra_addr) (Z.of_N (kernel_stack_top_addr - frame_ra_addr)).

(* List equality by computation. Comparing the two normal forms with
   vm_compute + reflexivity is too slow for the 65536 RAM addresses; this
   boolean check returns one bit. *)
Fixpoint list_bv_eqb {n} (l1 l2 : list (bv n)) : bool :=
  match l1, l2 with
  | [], [] => true
  | x :: l1, y :: l2 => bv.eqb x y && list_bv_eqb l1 l2
  | _, _ => false
  end%list.

Lemma list_bv_eqb_sound {n} (l1 l2 : list (bv n)) :
  list_bv_eqb l1 l2 = true -> l1 = l2.
Proof.
  revert l2; induction l1 as [|x l1 IH]; intros [|y l2] H;
    cbn [list_bv_eqb] in H; try discriminate H; [ reflexivity | ].
  apply andb_prop in H as [Hxy Hl].
  revert Hxy; destruct (bv.eqb_spec x y) as [->|]; intros Hxy; [ | discriminate Hxy ].
  f_equal. now apply IH.
Qed.

Lemma liveAddrs_layout :
  liveAddrs = (code_bytes ++ code_tail ++ advRomAddrs ++ kram_low ++ rx_bytes ++
                kram_mid ++ frame_bytes ++ advRamAddrs)%list.
Proof. rewrite liveAddrs_eq. apply list_bv_eqb_sound. vm_compute. reflexivity. Qed.


(* The frame as the init chain hands it to the handler: the spilled-ra
   word, then the twelve words of asn_handler_frame. *)
Definition frame_offsets : list N := [0%N; 4%N; 8%N; 12%N; 16%N; 20%N; 24%N; 28%N; 32%N; 36%N; 40%N; 44%N].

Lemma frame_bytes_split :
  frame_bytes = (bv.seq (bv.of_N frame_ra_addr) 4 ++
                (frame_offsets ≫= λ k, bv.seq (bv.of_N (frame_addr + k)) 4))%list.
Proof. by vm_compute. Qed.

(* The kernel code is in memory. *)
Definition mem_has_femtokernel (μ : Memory) : Prop :=
  List.Forall (λ ab : N * Block, mem_has_instrs μ (bv.of_N ab.1) (filter_AST ab.2))
    femtokernel_code_blocks.

Lemma code_has_block {μ : Memory} {ab : N * Block} :
  mem_has_femtokernel μ -> ab ∈ femtokernel_code_blocks ->
  mem_has_instrs μ (bv.of_N ab.1) (filter_AST ab.2).
Proof.
  intros H Hab. unfold mem_has_femtokernel in H.
  rewrite List.Forall_forall in H. apply H. by apply list_elem_of_In.
Qed.

Lemma code_blocks_fit_b :
  forallb (λ ab : N * Block,
      Z.ltb (4 * Z.of_nat (length (filter_AST ab.2)) + bv.unsigned (@bv.of_N word ab.1))
            (2 ^ Z.of_nat xlenbits))
    femtokernel_code_blocks = true.
Proof. vm_compute. reflexivity. Qed.

Lemma code_blocks_fit {ab : N * Block} :
  ab ∈ femtokernel_code_blocks ->
  (4 * Z.of_nat (length (filter_AST ab.2)) + bv.unsigned (@bv.of_N word ab.1)
     < 2 ^ Z.of_nat xlenbits)%Z.
Proof.
  intros Hab. apply Z.ltb_lt.
  pose proof code_blocks_fit_b as H. rewrite forallb_forall in H.
  apply list_elem_of_In in Hab. exact (H ab Hab).
Qed.

(* ------------------------------------------------------------------------ *)
(* Splitting the memory                                                     *)
(* ------------------------------------------------------------------------ *)

Section SplitMemory.
  Context `{sg : sailGS Σ} {rG : iostateG IOState Σ}.

  Lemma code_intro {μ : Memory} :
    mem_has_femtokernel μ ->
    ([∗ list] a ∈ code_bytes, interp_ptsto a (memory_ram μ a)) ⊢ init_code ∗ handler_code.
  Proof.
    intros Hcode.
    rewrite /code_bytes big_sepL_bind.
    iIntros "H".
    iAssert ([∗ list] ab ∈ femtokernel_code_blocks, ptsto_instrs (bv.of_N ab.1) (filter_AST ab.2))%I
      with "[H]" as "H".
    { iApply (big_sepL_impl with "H"). iIntros "!>" (k ab Hk) "Hab".
      apply list_elem_of_lookup_2 in Hk.
      iApply (intro_ptsto_instrs (code_blocks_fit Hk) (code_has_block Hcode Hk) with "Hab"). }
    rewrite /init_code /handler_code init_blocks_split handler_blocks_split.
    rewrite /femtokernel_code_blocks !big_sepL_app.
    iDestruct "H" as "(He & Hv & Hx & H0 & H1 & Hh)".
    iFrame "He H0 Hv H1 Hh Hx".
  Qed.

  Lemma frame_intro {μ : Memory} :
    ([∗ list] a ∈ frame_bytes, interp_ptsto a (memory_ram μ a)) ⊢ init_frame.
  Proof.
    rewrite frame_bytes_split big_sepL_app big_sepL_bind.
    iIntros "[Hra H]".
    iPoseProof (intro_ptstomem_any with "Hra") as "Hra".
    iAssert ([∗ list] k ∈ frame_offsets,
               ∃ v : Val ty_word, interp_ptstomem (width := 4) (bv.of_N (frame_addr + k)) v)%I
      with "[H]" as "H".
    { iApply (big_sepL_mono with "H"). iIntros (k a _) "Ha".
      iApply (intro_ptstomem_any with "Ha"). }
    unfold init_frame, asn_init_frame, asn_handler_frame, asn_frame_word.
    cbn - [interp_ptstomem].
    iEval (unfold frame_offsets; cbn - [interp_ptstomem]) in "H Hra".
    iDestruct "H" as "(H0 & H4 & H8 & H12 & H16 & H20 & H24 & H28 & H32 & H36 & H40 & H44 & _)".
    iFrame "H0 H4 H8 H12 H16 H20 H24 H28 H32 H36 H40 H44 Hra".
  Qed.

  Lemma femtokernel_splitMemory {μ : Memory} :
    mem_has_femtokernel μ ->
    ([∗ list] a ∈ liveAddrs, gen_heap.pointsto a (dfrac.DfracOwn 1) (memory_ram μ a)) ⊢
      init_code ∗ handler_code ∗ init_frame ∗
      (∃ v : Val ty_word, interp_ptstomem (width := 4) (bv.of_N rx_used_seen_addr) v) ∗
      ptstoSthL advRomAddrs ∗ ptstoSthL advRamAddrs.
  Proof.
    Proof.
      intros Hcode.
      iIntros "H".
      iPoseProof (live_interp_ptsto with "H") as "H".
      rewrite liveAddrs_layout big_sepL_app.
      iDestruct "H" as "[Hcode H]".
      iDestruct (code_intro Hcode with "Hcode") as "[$ $]".
      rewrite !big_sepL_app.
      iDestruct "H" as "(_ & Hrom & _ & Hrx & _ & Hframe & Hram)".
      iSplitL "Hframe"; [ by iApply (frame_intro with "Hframe") | ].
      iSplitL "Hrx"; [ by iApply (intro_ptstomem_any with "Hrx") | ].
      iSplitL "Hrom"; [ iApply (intro_ptstoSthL with "Hrom") | iApply (intro_ptstoSthL with "Hram") ].
    Qed.

  (* The boot assertion of the entry block, from its parts. *)
  Lemma boot_pre :
    (∃ v, reg_pointsTo mtvec v) ∗ (∃ v, reg_pointsTo mcause v) ∗
    reg_pointsTo mideleg Minterrupts_zero ∗ reg_pointsTo medeleg Medeleg_zero ∗
    (∃ v, reg_pointsTo mip v) ∗ (∃ v, reg_pointsTo mie v) ∗
    (∃ v, reg_pointsTo mepc v) ∗ (∃ v, reg_pointsTo mscratch v) ∗
    (∃ v, reg_pointsTo stvec v) ∗ (∃ v, reg_pointsTo sepc v) ∗
    (∃ v, reg_pointsTo scause v) ∗ (∃ v, reg_pointsTo sscratch v) ∗
    reg_pointsTo mstatus {| MPP := User; SPP := User; MPIE := false; SPIE := false; MIE := false; SIE := false |} ∗
    reg_pointsTo cur_privilege Machine ∗
    interp_gprs ∅ ∗
    (∃ v : Val ty_word, interp_ptstomem (width := 4) (bv.of_N rx_used_seen_addr) v) ∗
    interp_pmp_entries (repeat (default_pmpcfg_ent, bv.zero) 16) ∗
    interp_mmio_trace_state_inv ∗ interp_mmio_state_pred bv.zero
    ⊢ init_iprop_pre femtokernel_entry_pre (bv.of_N entry_addr).
  Proof.
    iIntros "(Hmtvec & Hmcause & Hmideleg & Hmedeleg & Hmip & Hmie & Hmepc & Hmscratch & Hstvec & Hsepc & Hscause & Hsscratch & Hmstatus & Hcp & Hgprs & Hrx & Hpmp & #Hinv & Hst)".
    unfold init_iprop_pre, femtokernel_entry_pre, init_pre_at, femtokernel_init_boot.
    cbn - [interp_ptstomem interp_pmp_entries asn_regs_ptsto interp_mmio_trace_state_inv interp_mmio_state_pred].
    rewrite -gprs_equiv.
    by iFrame "∗ #".
  Qed.

  (* The IO invariant, for a given ghost name of the protocol state. *)
  Lemma io_inv_alloc {t : Trace} {s : IOState} {w : Val ty_word} :
    mmio_trace_state_pred t s -> decision_of_word w = io_decision s ->
    tr_frag1 t -∗ st_auth1 s -∗ interp_mmio_ptstommio (width := 4) ioRegBase w ={⊤}=∗
    interp_mmio_trace_state_inv.
  Proof.
    iIntros (Ht Hw) "Htr Hst Hio".
    unfold interp_mmio_trace_state_inv.
    iApply inv.inv_alloc. iNext.
    iExists s, t. iFrame "Htr Hst".
    iSplitR; [ by iPureIntro | ].
    unfold interp_io_register. iExists w. iFrame "Hio".
    iPureIntro. exact Hw.
  Qed.
End SplitMemory.

Section IOState.
  Context `{sg : sailGS Σ} `{!iostate_preG IOState Σ}.

  (* Allocate the protocol state (SGo, nothing pending) and the IO
     invariant. *)
  Lemma io_alloc {t : Trace} {w : Val ty_word} :
    mmio_trace_state_pred t s__init -> decision_of_word w = SGo ->
    tr_frag1 t -∗ interp_mmio_ptstommio (width := 4) ioRegBase w ={⊤}=∗
    ∃ rG : iostateG IOState Σ, interp_mmio_trace_state_inv ∗ interp_mmio_state_pred bv.zero.
  Proof.
    iIntros (Ht Hw) "Htr Hio".
    iMod (state_alloc_names s__init) as (γio) "[Hauth Hfrag]".
    iMod (io_inv_alloc (rG := IOStateG _ _ _ γio) Ht Hw with "Htr Hauth Hio") as "Hinv".
    iModIntro. iExists (IOStateG _ _ _ γio). iFrame "Hinv".
    unfold interp_mmio_state_pred. iExact "Hfrag".
  Qed.
End IOState.

(* ------------------------------------------------------------------------ *)
(* Integrity                                                                *)
(* ------------------------------------------------------------------------ *)

(* What the hardware and the loader guarantee at reset, besides the code:
   the protocol state is idle with decision SGo, and the IO register holds
   that decision. *)
Definition iostate_word_go (μ : Memory) : Prop :=
  ∃ w : Val ty_word, mem_has_word μ ioRegBase w ∧ decision_of_word w = SGo.

(* The initial register values the kernel relies on. *)
Definition femto_init_regs (γ : RegStore) : Prop :=
  read_register γ pc = bv.of_N entry_addr ∧
  read_register γ cur_privilege = Machine ∧
  read_register γ mstatus = {| MPP := User; SPP := User; MPIE := false; SPIE := false; MIE := false; SIE := false |} ∧
  read_register γ mideleg = Minterrupts_zero ∧
  read_register γ medeleg = Medeleg_zero ∧
  List.Forall (λ r : Reg ty_pmpcfg_ent, read_register γ r = default_pmpcfg_ent)
    [pmp0cfg; pmp1cfg; pmp2cfg; pmp3cfg; pmp4cfg; pmp5cfg; pmp6cfg; pmp7cfg;
      pmp8cfg; pmp9cfg; pmp10cfg; pmp11cfg; pmp12cfg; pmp13cfg; pmp14cfg; pmp15cfg] ∧
  List.Forall (λ r : Reg ty_xlenbits, read_register γ r = bv.zero)
    [pmpaddr0; pmpaddr1; pmpaddr2; pmpaddr3; pmpaddr4; pmpaddr5; pmpaddr6; pmpaddr7;
      pmpaddr8; pmpaddr9; pmpaddr10; pmpaddr11; pmpaddr12; pmpaddr13; pmpaddr14; pmpaddr15].

(* Integrity: starting from a memory that holds the kernel, an IO protocol
   history ending in the idle SGo state and the matching IO register, every
   reachable state's trace satisfies the protocol. The code S-mode runs is
   arbitrary. *)
Lemma femtokernel_endToEnd {γ γ' : RegStore} {μ μ' : Memory}
      {δ δ' : CStore [ctx]} {s' : Stm [ctx] ty.unit} :
  mem_has_femtokernel μ ->
  mmio_trace_state_pred (memory_trace μ) s__init ->
  iostate_word_go μ ->
  femto_init_regs γ ->
  ⟨ γ, μ, δ, fun_loop ⟩ --->* ⟨ γ', μ', δ', s' ⟩ ->
  ∃ σ', mmio_trace_state_pred (memory_trace μ') σ'.
Proof.
  intros Hcode Htrace (w & Hw & Hdec) (Hpc & Hcp & Hmst & Hmid & Hmed & Hcfg & Haddr) steps.
  repeat match goal with
         | H : List.Forall _ (_ :: _) |- _ => inversion_clear H
         end.
  cbv beta in *.
  refine (adequacy_gen (Q := fun _ _ _ _ => True%I) _ steps _).
  iIntros (Σ' sG mpG) "(Hmem & Hregs)".
  pose proof (@mc_gsPreGS Σ' mpG) as HpreG.
  (* Memory: live RAM, the IO register, and the trace. *)
  iEval (unfold mem_res; rewrite /memAddrs big_sepL_app) in "Hmem".
  iDestruct "Hmem" as "[[Hlive Hioreg] Htrfrag]".
  iPoseProof (intro_io_register Hw with "Hioreg") as "Hioreg".
  iMod (io_alloc Htrace Hdec with "Htrfrag Hioreg") as (rG) "[#Hinv Hst]".
  iPoseProof (femtokernel_splitMemory Hcode with "Hlive")
    as "(Hcode & Hhcode & Hframe & Hrx & Hrom & Hram)".
  iPoseProof (memAdv_pmpPolicy (rG := rG) with "[$Hinv $Hrom $Hram]") as "Hacc".
  (* Registers *)
  iEval (unfold own_regstore; cbn) in "Hregs".
  iDestruct "Hregs" as "(Hpc & Hnpc & Hmstatus & Hmie & Hmip & Hmideleg & Hmedeleg & Hmtvec & Hmscratch & Hmepc & Hmcause & Hmtval & Hstvec & Hsscratch & Hsepc & Hscause & Hcp & Hx1 & Hx2 & Hx3 & Hx4 & Hx5 & Hx6 & Hx7 & Hx8 & Hx9 & Hx10 & Hx11 & Hx12 & Hx13 & Hx14 & Hx15 & Hx16 & Hx17 & Hx18 & Hx19 & Hx20 & Hx21 & Hx22 & Hx23 & Hx24 & Hx25 & Hx26 & Hx27 & Hx28 & Hx29 & Hx30 & Hx31 & Hc0 & Hc1 & Hc2 & Hc3 & Hc4 & Hc5 & Hc6 & Hc7 & Hc8 & Hc9 & Hc10 & Hc11 & Hc12 & Hc13 & Hc14 & Hc15 & Ha0 & Ha1 & Ha2 & Ha3 & Ha4 & Ha5 & Ha6 & Ha7 & Ha8 & Ha9 & Ha10 & Ha11 & Ha12 & Ha13 & Ha14 & Ha15 & _)".
  repeat match goal with
         | H : read_register γ _ = _ |- _ => rewrite H; clear H
         end.
  iAssert (interp_gprs ∅) with "[Hx1 Hx2 Hx3 Hx4 Hx5 Hx6 Hx7 Hx8 Hx9 Hx10 Hx11 Hx12 Hx13 Hx14 Hx15 Hx16 Hx17 Hx18 Hx19 Hx20 Hx21 Hx22 Hx23 Hx24 Hx25 Hx26 Hx27 Hx28 Hx29 Hx30 Hx31]" as "Hgprs".
  { unfold interp_gprs. reduce_big_sepS_big_sepL. cbn. iFrame. }
  iAssert (interp_pmp_entries (repeat (default_pmpcfg_ent, bv.zero) 16))
    with "[Hc0 Hc1 Hc2 Hc3 Hc4 Hc5 Hc6 Hc7 Hc8 Hc9 Hc10 Hc11 Hc12 Hc13 Hc14 Hc15 Ha0 Ha1 Ha2 Ha3 Ha4 Ha5 Ha6 Ha7 Ha8 Ha9 Ha10 Ha11 Ha12 Ha13 Ha14 Ha15]" as "Hpmp".
  { cbn [interp_pmp_entries repeat]. iFrame. }
  iPoseProof (boot_pre with "[$Hmtvec $Hmcause $Hmideleg $Hmedeleg $Hmip $Hmie $Hmepc $Hmscratch $Hstvec $Hsepc $Hscause $Hsscratch $Hmstatus $Hcp $Hgprs $Hrx $Hpmp $Hinv $Hst]") as "Hpre".
  iModIntro.
  iSplitL.
  - destruct (env.view δ).
    iApply (femtokernel_init_safe (rG := rG) with "Hpc [$Hnpc] Hcode Hhcode Hframe [$Hmtval] Hacc Hpre").
  - iIntros "Hmem".
    iInv "Hinv" as ">(%s & %t & Htrf & _ & %Hpred & _)" "_".
    iDestruct "Hmem" as "(%memmap & _ & _ & Htra)".
    iDestruct (trace.trace_full_frag_eq with "Htra Htrf") as %->.
    iApply fupd_mask_intro; first apply empty_subseteq. iIntros "_".
    iPureIntro. now exists s.
Qed.

Print Assumptions femtokernel_endToEnd.
