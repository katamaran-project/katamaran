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
     RiscvPmp.GVT.StopButtonUMode.Layout.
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

Import RiscvPmpProgram
.

Set Implicit Arguments.
Import ctx.resolution.
Import ctx.notations.
Import env.notations.
Import ListNotations.
Open Scope ctx_scope.

Module inv := invariants.

  Import ctx.resolution.
  Import ctx.notations.
  Import env.notations.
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

  Section FemtoKernel.
    Import bv.notations.
    Import ListNotations.
    Import TermNotations.

    Open Scope hex_Z_scope.

    (* The U-mode StopButton femtokernel: init.S and handler.S built for
       fe310 (SUPPORTS_S_MODE = 0, GPIO_BASE defined), instruction for
       instruction as in `objdump -d init.elf`. Board offsets from
       KERNEL_ROM_START (0x20010000) are given per block.

       FIXED ADDRESSES
       All addresses come from the target (platform/fe310/Target.v) and the
       kernel's layout on it (Layout.v); nothing below uses a literal
       address. *)

    (* The LED (GPIO_OUTPUT), the button input (BUTTON_INTERRUPT) and the IO
       register (iostate) are MMIO: the first two in the device window, the
       register inside RAM (Target.v). *)
    Lemma gpio_output_is_MMIO: withinMMIO (bv.of_N Layout.gpio_output) bytes_per_word.
    Proof. apply decide_withinMMIO_spec; now vm_compute. Qed.

    Lemma button_interrupt_is_MMIO: withinMMIO (bv.of_N Layout.button_interrupt) bytes_per_word.
    Proof. apply decide_withinMMIO_spec; now vm_compute. Qed.

    Lemma iostate_is_MMIO: withinMMIO (bv.of_N Layout.iostate) bytes_per_word.
    Proof. apply decide_withinMMIO_spec; now vm_compute. Qed.

    (* The IO register is the iostate word, the button input is the
       BUTTON_INTERRUPT word. *)
    Goal ioRegBase = bv.of_N Layout.iostate.
    Proof. reflexivity. Qed.
    Goal rxByteBase = bv.of_N Layout.button_interrupt /\ rxByteLen = bytes_per_word.
    Proof. split; reflexivity. Qed.

    (* Aliases for registers *)
    Definition zero : RegIdx := [bv 0].
    Definition ra   : RegIdx := [bv 1].
    Definition sp   : RegIdx := [bv 2].
    Definition t0   : RegIdx := [bv 5].
    Definition t1   : RegIdx := [bv 6].
    Definition t2   : RegIdx := [bv 7].
    Definition a0   : RegIdx := [bv 10].
    Definition a1   : RegIdx := [bv 11].
    Definition a6   : RegIdx := [bv 16].
    Definition a7   : RegIdx := [bv 17].
    Definition t3   : RegIdx := [bv 28].
    Definition t4   : RegIdx := [bv 29].
    Definition t5   : RegIdx := [bv 30].
    Definition t6   : RegIdx := [bv 31].


    (* Because of sign extension in the 12-bit immediate of ADDI/SW/LW, one cannot just take subranges to split immediates. Rather, the following function is used: *)
    (* See e.g.: https://stackoverflow.com/questions/50742420/risc-v-build-32-bit-constants-with-lui-and-addi *)
    Definition imm_split_bv (imm : bv 32) : (bv 12 * bv 20) :=
      let (lo , hi) := bv.appView 12 _ imm in
        if bv.eqb hi (bv.ones 20) then (lo , hi) (* Small negative numbers *)
        else if (bv.msb lo) (* Avoid incorrect sign-extension *)
             then (bv.of_Z (bv.unsigned lo - 4096), (hi + bv.one)%bv)
             else (lo , hi).

    (* Absolute addresses: `lui rd, %hi(v); addi rd, rd, %lo(v)` *)
    Definition hi20 (v : N) : bv 20 := snd (imm_split_bv (bv.of_N v)).
    Definition lo12 (v : N) : bv 12 := fst (imm_split_bv (bv.of_N v)).

    (* PC-relative offsets, computed in Z so that backward targets (loops,
       calls to earlier code) do not truncate to 0 as `bv.of_N (a - b)` does. *)
    Definition rel {n} (target cur : N) : bv n := bv.of_Z (Z.of_N target - Z.of_N cur).
    (* `la rd, sym` = `auipc rd, %pcrel_hi(sym); addi rd, rd, %pcrel_lo(sym)`,
       both relative to the address of the auipc. *)
    Definition pcrel_hi (target auipc_pc : N) : bv 20 := snd (imm_split_bv (rel target auipc_pc)).
    Definition pcrel_lo (target auipc_pc : N) : bv 12 := fst (imm_split_bv (rel target auipc_pc)).

    (* Pseudo-instructions *)
    Local Abbreviation LI rd imm   := (ITYPE imm zero rd RISCV_ADDI).
    Local Abbreviation MV rd rs    := (ITYPE bv.zero rs rd RISCV_ADDI).
    Local Abbreviation CSRW csr rs := (CSR csr rs zero false CSRRW).
    Local Abbreviation CSRR rd csr := (CSR csr zero rd false CSRRS).
    (* wfi is implemented as a no-op, which the spec allows
       (sail-model-deviations.md C2); the placeholder keeps the layout
       identical to the binary. *)
    Local Abbreviation NOP         := (ITYPE bv.zero zero zero RISCV_ADDI).

    (* ASTs with a very limited form of labels, that allow us to refer to the address of the current instruction *)
    (* TODO: have the symbolic executor work with these types of instructions directly? *)
    Inductive ASM :=
      | Instr (a: AnnotInstr)
      | RelInstr (f : N -> AnnotInstr).
    Local Coercion AST_AnnotAST (a : AST) := AnnotAST (a).
    Local Coercion AnnotAST_ASM (a : AnnotInstr) := Instr (a).
    Local Notation "'Λ' x , a" := (RelInstr (fun x => a))
      (at level 200) : list_scope.
    Local Arguments List.cons {_} & _ _. (* Allow projecting individual ASM into AST  - TODO: wrap `cons` in another definition so this bidirectionality does not interfere with lists *)

    (* The following definitions are required for layouting in memory, because otherwise we will count other things than instructions as taking up space *)
    Definition filter_AnnotInstr_AST (l : list AnnotInstr) := base.omap extract_AST l.
    Definition ASM_extract_AST (a : ASM) :=
      extract_AST
      (match a with
      | Instr a => a
      | RelInstr f => f 0%N end).
    Definition filter_ASM_AST (l : list ASM) := base.omap ASM_extract_AST l.

    (* Address resolution *)
    Fixpoint resolve_ASM (la : list ASM) (cur_off : N) : list AnnotInstr :=
      match la with
      | nil => nil
      | cons hd tl =>
          let hd' := (match hd with
          | Instr a => a
          | RelInstr f => f cur_off end) in
          let new_off : N :=
            (* Only instructions should increase the current offset, whereas lemma and debug calls will be filtered out in the end! *)
            (match extract_AST hd' with
            | Some _ => (cur_off + N.of_nat xlenbytes)%N
            | _ => cur_off
            end) in
              cons hd' (resolve_ASM tl new_off)
       end.


    (* ====================================================================== *)
    (*  .text                                                                  *)
    (* ====================================================================== *)

    (* 0x000 : reset vector *)
    Example femtokernel_entry_asm (init_start : N) : list ASM :=
      [
        Λ x, RISCV_JAL (rel init_start x) zero                    (* j femto_init *)
      ].
    Example femtokernel_entry' (start init_start : N) : list AnnotInstr :=
      resolve_ASM (femtokernel_entry_asm init_start) start.

    (* ====================================================================== *)
    (*  .femto_handler (directly follows .text, at 0x004)                      *)
    (* ====================================================================== *)

    (* 0x004 .. 0x040 : switch to M stack, save context, interrupt? *)
    Example femtokernel_handler_asm_block0 (isr_start : N) : list ASM :=
      [
          CSR MScratch sp sp false CSRRW                          (* csrrw sp, mscratch, sp *)
        ; ITYPE [bv 0xfd0] sp sp RISCV_ADDI                       (* sp <- sp - 48 *)
        ; STORE [bv 0x000] ra sp WORD
        ; STORE [bv 0x004] t0 sp WORD
        ; STORE [bv 0x008] t1 sp WORD
        ; STORE [bv 0x00c] t2 sp WORD
        ; STORE [bv 0x010] t3 sp WORD
        ; STORE [bv 0x014] t4 sp WORD
        ; STORE [bv 0x018] t5 sp WORD
        ; STORE [bv 0x01c] t6 sp WORD
        ; STORE [bv 0x020] a0 sp WORD
        ; STORE [bv 0x024] a1 sp WORD
        ; STORE [bv 0x028] a6 sp WORD
        ; STORE [bv 0x02c] a7 sp WORD
        ; CSRR t1 MCause
        ; Λ x, BTYPE (rel isr_start x) zero t1 RISCV_BLT          (* bltz t1, __isr *)
      ].
    Example femtokernel_handler_block0' (start isr_start : N) : list AnnotInstr :=
      resolve_ASM (femtokernel_handler_asm_block0 isr_start) start.

    (* 0x044 .. 0x050 : fault on GPIO_OUTPUT (the LED)? mtval holds the
       faulting address of an access fault (Machine.v, trap_handler). *)
    Example femtokernel_handler_asm_block1 (gpio_output update_mmio_start : N) : list ASM :=
      [
          CSRR t2 MTval                                           (* csrr t2, mtval *)
        ; UTYPE (hi20 gpio_output) t3 RISCV_LUI                   (* li t3, GPIO_OUTPUT *)
        ; ITYPE (lo12 gpio_output) t3 t3 RISCV_ADDI
        ; Λ x, BTYPE (rel update_mmio_start x) t3 t2 RISCV_BEQ    (* beq t2, t3, __update_mmio *)
      ].
    Example femtokernel_handler_block1' (start gpio_output update_mmio_start : N) : list AnnotInstr :=
      resolve_ASM (femtokernel_handler_asm_block1 gpio_output update_mmio_start) start.

    (* 0x054 : any other exception: skip the faulting instruction *)
    Example femtokernel_handler_asm_block2 (skip_done_start : N) : list ASM :=
      [
        Λ x, RISCV_JAL (rel skip_done_start x) zero               (* j __skip_done *)
      ].
    Example femtokernel_handler_block2' (start skip_done_start : N) : list AnnotInstr :=
      resolve_ASM (femtokernel_handler_asm_block2 skip_done_start) start.

    (* __isr, 0x058 .. 0x070 : strip interrupt bit; button pending? *)
    Example femtokernel_isr_asm_block0 (button_interrupt button_start : N) : list ASM :=
      [
          SHIFTIOP bv.one t1 t1 RISCV_SLLI
        ; SHIFTIOP bv.one t1 t1 RISCV_SRLI                        (* t1 <- mcause & ~msb *)
        ; MV t2 t1                                                (* t2 <- interrupt code *)
        ; UTYPE (hi20 button_interrupt) t0 RISCV_LUI
        ; ITYPE (lo12 button_interrupt) t0 t0 RISCV_ADDI          (* BUTTON_INTERRUPT (GPIO high_ip) *)
        ; LOAD bv.zero t0 t1 false WORD                           (* t1 <- pending events *)
        ; Λ x, BTYPE (rel button_start x) zero t1 RISCV_BNE       (* bnez t1, __button *)
      ].
    Example femtokernel_isr_block0' (start button_interrupt button_start : N) : list AnnotInstr :=
      resolve_ASM (femtokernel_isr_asm_block0 button_interrupt button_start) start.

    (* 0x074 : nothing pending *)
    Example femtokernel_isr_asm_block1 (unhandled_start : N) : list ASM :=
      [
        Λ x, RISCV_JAL (rel unhandled_start x) zero               (* j __unhandled *)
      ].
    Example femtokernel_isr_block1' (start unhandled_start : N) : list AnnotInstr :=
      resolve_ASM (femtokernel_isr_asm_block1 unhandled_start) start.

    (* __button, 0x078 .. 0x0c4 : acknowledge the events (write 1 to clear);
       iostate <- (~reset /\ iostate) \/ stop; PLIC claim/complete *)
    Example femtokernel_button_asm (iostate plic_sym rr_start : N) : list ASM :=
      [
          STORE bv.zero t1 t0 WORD                                (* high_ip <- t1: clear *)
        ; UTYPE (hi20 iostate) t0 RISCV_LUI
        ; ITYPE (lo12 iostate) t0 t0 RISCV_ADDI                   (* KERNEL_RAM_IOSTATE *)
        ; LOAD bv.zero t0 t2 false WORD                           (* t2 <- iostate *)
        ; ITYPE bv.one t2 t2 RISCV_ANDI

        ; MV t3 t1
        ; SHIFTIOP [bv 0x3] t3 t3 RISCV_SRLI
        ; ITYPE bv.one t3 t3 RISCV_ANDI                           (* t3 <- reset *)

        ; MV t4 t1
        ; SHIFTIOP [bv 0x4] t4 t4 RISCV_SRLI
        ; ITYPE bv.one t4 t4 RISCV_ANDI                           (* t4 <- stop *)

        ; ITYPE bv.one t3 t3 RISCV_XORI                           (* t3 <- ~reset *)
        ; RTYPE t3 t2 t2 RISCV_AND
        ; RTYPE t4 t2 t2 RISCV_OR
        ; STORE bv.zero t2 t0 WORD                                (* store new iostate *)

        ; UTYPE (hi20 plic_sym) t1 RISCV_LUI
        ; ITYPE (lo12 plic_sym) t1 t1 RISCV_ADDI                  (* PLIC_SYM: claim/complete, M context *)
        ; LOAD bv.zero t1 t2 false WORD                           (* claim *)
        ; STORE bv.zero t2 t1 WORD                                (* complete *)
        ; Λ x, RISCV_JAL (rel rr_start x) zero                    (* j __rr *)
      ].
    Example femtokernel_button' (start iostate plic_sym rr_start : N) : list AnnotInstr :=
      resolve_ASM (femtokernel_button_asm iostate plic_sym rr_start) start.

    (* __update_mmio, 0x0c8 .. 0x0ec : LED write only in SGo; falls through
       into __skip_done *)
    Example femtokernel_update_mmio_asm (iostate gpio_output : N) : list ASM :=
      [
          UTYPE (hi20 iostate) t0 RISCV_LUI
        ; ITYPE (lo12 iostate) t0 t0 RISCV_ADDI
        ; LOAD bv.zero t0 t2 false WORD                           (* t2 <- iostate *)
        ; ITYPE bv.one t2 t2 RISCV_ANDI
        ; ITYPE bv.one t2 t2 RISCV_XORI                           (* invert: SGo = 0, SStop = 1 *)
        ; SHIFTIOP [bv 0x5] t2 t2 RISCV_SLLI                      (* mask bit 5 (LED) *)
        ; RTYPE t2 a0 a0 RISCV_AND                                (* a0 <- a0 /\ t2 *)
        ; UTYPE (hi20 gpio_output) t0 RISCV_LUI
        ; ITYPE (lo12 gpio_output) t0 t0 RISCV_ADDI
        ; STORE bv.zero a0 t0 WORD                                (* GPIO_OUTPUT <- a0 *)
      ].
    Example femtokernel_update_mmio' (start iostate gpio_output : N) : list AnnotInstr :=
      resolve_ASM (femtokernel_update_mmio_asm iostate gpio_output) start.

    (* __skip_done, 0x0f0 .. 0x128 : which mepc may be read. Only an even
       mepc in the U-mode image [ADVERSARY_ROM_START, ADV_ROM_END) or U-mode
       RAM [ADVERSARY_RAM_START, RAM_END) is read; anything else (a fetch
       fault into kernel memory, MMIO or unbacked memory) goes to
       __skip_reflect. One block per branch. *)
    Example femtokernel_skip_done_asm_block0 (reflect_start : N) : list ASM :=
      [
          CSRR t0 MEpc
        ; ITYPE bv.one t0 t1 RISCV_ANDI                           (* t1 <- mepc & 1 *)
        ; Λ x, BTYPE (rel reflect_start x) zero t1 RISCV_BNE      (* odd: reflect *)
      ].
    Example femtokernel_skip_done_block0' (start reflect_start : N) : list AnnotInstr :=
      resolve_ASM (femtokernel_skip_done_asm_block0 reflect_start) start.

    (* t1 <- bound; branch when mepc < bound (bltu) or mepc >= bound (bgeu) *)
    Example femtokernel_skip_done_asm_bound (bound target : N) (op : BOP) : list ASM :=
      [
          UTYPE (hi20 bound) t1 RISCV_LUI
        ; ITYPE (lo12 bound) t1 t1 RISCV_ADDI
        ; Λ x, BTYPE (rel target x) t1 t0 op
      ].
    (* 0x0fc: below the U-mode image: reflect *)
    Example femtokernel_skip_done_block1' (start adv_rom reflect_start : N) : list AnnotInstr :=
      resolve_ASM (femtokernel_skip_done_asm_bound adv_rom reflect_start RISCV_BLTU) start.
    (* 0x108: in the U-mode image: read *)
    Example femtokernel_skip_done_block2' (start adv_rom_end read_start : N) : list AnnotInstr :=
      resolve_ASM (femtokernel_skip_done_asm_bound adv_rom_end read_start RISCV_BLTU) start.
    (* 0x114: unbacked gap or kernel RAM: reflect *)
    Example femtokernel_skip_done_block3' (start adv_ram reflect_start : N) : list AnnotInstr :=
      resolve_ASM (femtokernel_skip_done_asm_bound adv_ram reflect_start RISCV_BLTU) start.
    (* 0x120: beyond RAM: reflect; else fall through into __skip_read *)
    Example femtokernel_skip_done_block4' (start ram_end reflect_start : N) : list AnnotInstr :=
      resolve_ASM (femtokernel_skip_done_asm_bound ram_end reflect_start RISCV_BGEU) start.

    (* __skip_read, 0x12c .. 0x13c : the parcel's low bits give its length *)
    Example femtokernel_skip_read_asm (set_start : N) : list ASM :=
      [
          LOAD bv.zero t0 t1 false HALF                           (* lh t1, 0(t0) *)
        ; ITYPE [bv 0x002] t0 t0 RISCV_ADDI
        ; ITYPE [bv 0x003] t1 t1 RISCV_ANDI
        ; LI t2 [bv 0x003]
        ; Λ x, BTYPE (rel set_start x) t2 t1 RISCV_BNE            (* compressed: +2 *)
      ].
    Example femtokernel_skip_read' (start set_start : N) : list AnnotInstr :=
      resolve_ASM (femtokernel_skip_read_asm set_start) start.

    (* 0x140 : 32-bit instruction: +4 in all *)
    Example femtokernel_skip_read32_asm : list ASM :=
      [
          ITYPE [bv 0x002] t0 t0 RISCV_ADDI
      ].
    Example femtokernel_skip_read32' (start : N) : list AnnotInstr :=
      resolve_ASM femtokernel_skip_read32_asm start.

    (* __skip_set, 0x144 .. 0x148 *)
    Example femtokernel_skip_set_asm (rr_start : N) : list ASM :=
      [
          CSRW MEpc t0
        ; Λ x, RISCV_JAL (rel rr_start x) zero                    (* j __rr *)
      ].
    Example femtokernel_skip_set' (start rr_start : N) : list AnnotInstr :=
      resolve_ASM (femtokernel_skip_set_asm rr_start) start.

    (* __skip_reflect, 0x14c : no S-mode to hand the trap to *)
    Example femtokernel_skip_reflect_asm (unhandled_start : N) : list ASM :=
      [
          Λ x, RISCV_JAL (rel unhandled_start x) zero             (* j __unhandled *)
      ].
    Example femtokernel_skip_reflect' (start unhandled_start : N) : list AnnotInstr :=
      resolve_ASM (femtokernel_skip_reflect_asm unhandled_start) start.

    (* __unhandled, 0x150 .. 0x154 : halt *)
    Example femtokernel_unhandled_asm (unhandled_start : N) : list ASM :=
      [
          NOP                                                     (* wfi *)
        ; Λ x, RISCV_JAL (rel unhandled_start x) zero
      ].
    Example femtokernel_unhandled' (start : N) : list AnnotInstr :=
      resolve_ASM (femtokernel_unhandled_asm start) start.

    (* __rr, 0x158 .. 0x190 : restore context and return *)
    Example femtokernel_rr_asm : list ASM :=
      [
          LOAD [bv 0x000] sp ra false WORD
        ; LOAD [bv 0x004] sp t0 false WORD
        ; LOAD [bv 0x008] sp t1 false WORD
        ; LOAD [bv 0x00c] sp t2 false WORD
        ; LOAD [bv 0x010] sp t3 false WORD
        ; LOAD [bv 0x014] sp t4 false WORD
        ; LOAD [bv 0x018] sp t5 false WORD
        ; LOAD [bv 0x01c] sp t6 false WORD
        ; LOAD [bv 0x020] sp a0 false WORD
        ; LOAD [bv 0x024] sp a1 false WORD
        ; LOAD [bv 0x028] sp a6 false WORD
        ; LOAD [bv 0x02c] sp a7 false WORD
        ; ITYPE [bv 0x030] sp sp RISCV_ADDI
        ; CSR MScratch sp sp false CSRRW                          (* swap back *)
        ; MRET
      ].
    Example femtokernel_rr' (start : N) : list AnnotInstr :=
      resolve_ASM femtokernel_rr_asm start.

    (* ---------------------------------------------------------------------- *)
    (* femto_init, 0x194 .. 0x2ac (in .femto_handler, after __rr)            *)
    (* ---------------------------------------------------------------------- *)

    (* Trap vector, iostate, M-mode stack, PMP, GPIO pins, PLIC, interrupt
       enables, drop to U-mode. One straight-line block. *)
    Example femtokernel_init_asm
      (handler_start iostate kernel_stack_top adv_start : N) : list ASM :=
      [
          Λ x, UTYPE (pcrel_hi handler_start x) t0 RISCV_AUIPC    (* la t0, femto_handler *)
        ; Λ x, ITYPE (pcrel_lo handler_start (x - 4)) t0 t0 RISCV_ADDI
        ; CSRW MTvec t0

        ; UTYPE (hi20 iostate) t0 RISCV_LUI                       (* KERNEL_RAM_IOSTATE *)
        ; ITYPE (lo12 iostate) t0 t0 RISCV_ADDI
        ; STORE bv.zero zero t0 WORD                              (* iostate <- 0 (SGo) *)

        ; CSRR a0 MHartid                                         (* csrr a0, mhartid *)

        ; Λ x, UTYPE (pcrel_hi kernel_stack_top x) sp RISCV_AUIPC (* la sp, __kernel_stack_top *)
        ; Λ x, ITYPE (pcrel_lo kernel_stack_top (x - 4)) sp sp RISCV_ADDI
        ; CSRW MScratch sp

        (* PMP, allow-list for U-mode (see Layout.v for the regions). `li t0,
           REGIONn` is a lone lui where the binary has one, which needs the
           low 12 bits of that region to be zero (checked below). *)
        ; UTYPE (hi20 Layout.region0) t0 RISCV_LUI
        ; ITYPE (lo12 Layout.region0) t0 t0 RISCV_ADDI            (* REGION0_ADDR: UART0_BASE *)
        ; CSRW MPMPADDR0 t0
        ; UTYPE (hi20 Layout.region1) t0 RISCV_LUI                (* REGION1_ADDR: UART0_END *)
        ; CSRW MPMPADDR1 t0
        ; UTYPE (hi20 Layout.region2) t0 RISCV_LUI                (* REGION2_ADDR: ADV_START *)
        ; CSRW MPMPADDR2 t0
        ; UTYPE (hi20 Layout.region3) t0 RISCV_LUI                (* REGION3_ADDR: ADV_END *)
        ; CSRW MPMPADDR3 t0
        ; UTYPE [bv 0x0d001] t0 RISCV_LUI
        ; ITYPE [bv 0xb00] t0 t0 RISCV_ADDI                       (* PMPCFG0 = 0x0d000b00: 1 RW-, 3 R-X *)
        ; CSRW MPMP0CFG t0
        ; UTYPE (hi20 Layout.region4) t0 RISCV_LUI
        ; ITYPE (lo12 Layout.region4) t0 t0 RISCV_ADDI            (* REGION4_ADDR: ADVERSARY_RAM_START *)
        ; CSRW MPMPADDR4 t0
        ; UTYPE (hi20 Layout.region5) t0 RISCV_LUI                (* REGION5_ADDR: RAM_END *)
        ; CSRW MPMPADDR5 t0
        ; UTYPE [bv 0x00001] t0 RISCV_LUI
        ; ITYPE [bv 0xf00] t0 t0 RISCV_ADDI                       (* PMPCFG1 = 0x00000f00: 5 RWX *)
        ; CSRW MPMP1CFG t0

        (* GPIO pins: 3, 4, 5 are GPIO, not IOF; 5 (LED) a plain output,
           off; 3, 4 (reset, stop) inputs with high-level interrupts *)
        ; UTYPE (hi20 Target.gpio_base) t0 RISCV_LUI              (* li t0, GPIO_BASE *)
        ; LI t2 [bv 0xfc7]                                        (* ~0x38 *)
        ; LOAD [bv 0x038] t0 t1 false WORD                        (* iof_en *)
        ; RTYPE t2 t1 t1 RISCV_AND
        ; STORE [bv 0x038] t1 t0 WORD
        ; LI t2 [bv 0xfdf]                                        (* ~0x20 *)
        ; LOAD [bv 0x040] t0 t1 false WORD                        (* out_xor *)
        ; RTYPE t2 t1 t1 RISCV_AND
        ; STORE [bv 0x040] t1 t0 WORD
        ; LOAD [bv 0x00c] t0 t1 false WORD                        (* output_val *)
        ; RTYPE t2 t1 t1 RISCV_AND
        ; STORE [bv 0x00c] t1 t0 WORD
        ; LOAD [bv 0x008] t0 t1 false WORD                        (* output_en *)
        ; ITYPE [bv 0x020] t1 t1 RISCV_ORI
        ; STORE [bv 0x008] t1 t0 WORD
        ; LOAD [bv 0x004] t0 t1 false WORD                        (* input_en *)
        ; ITYPE [bv 0x018] t1 t1 RISCV_ORI
        ; STORE [bv 0x004] t1 t0 WORD
        ; LOAD [bv 0x028] t0 t1 false WORD                        (* high_ie *)
        ; ITYPE [bv 0x018] t1 t1 RISCV_ORI
        ; STORE [bv 0x028] t1 t0 WORD

        (* PLIC: enable sources 11, 12 for context 0; priority above the
           threshold *)
        ; UTYPE (hi20 Target.plic_base) t0 RISCV_LUI              (* PLIC_BASE *)
        ; UTYPE (hi20 (Target.plic_enable0 - Target.plic_base)) t1 RISCV_LUI (* PLIC_ENABLE0 *)
        ; RTYPE t1 t0 t0 RISCV_ADD
        ; UTYPE [bv 0x00002] t2 RISCV_LUI
        ; ITYPE [bv 0x800] t2 t2 RISCV_ADDI                       (* (1 << 11) | (1 << 12) = 0x1800 *)
        ; STORE bv.zero t2 t0 WORD
        ; UTYPE (hi20 Target.plic_threshold0) t0 RISCV_LUI        (* PLIC_BASE + PLIC_THRESHOLD0 *)
        ; LOAD bv.zero t0 t1 false WORD                           (* t1 <- threshold *)
        ; ITYPE bv.one t1 t1 RISCV_ADDI
        ; UTYPE (hi20 Target.plic_base) t0 RISCV_LUI              (* PLIC_BASE + PLIC_PRIORITY *)
        ; STORE [bv 0x02c] t1 t0 WORD                             (* priority[11] *)
        ; STORE [bv 0x030] t1 t0 WORD                             (* priority[12] *)

        (* mie: MEIE only *)
        ; UTYPE [bv 0x00001] t0 RISCV_LUI
        ; ITYPE [bv 0x800] t0 t0 RISCV_ADDI                       (* MIE_INIT_U = 0x800 *)
        ; CSRW Mie t0

        (* mstatus = MPIE | MIE, MPP = U *)
        ; LI t0 [bv 0x088]
        ; CSRW MStatus t0

        ; UTYPE (hi20 adv_start) t0 RISCV_LUI                     (* la t0, ADV_START *)
        ; CSRW MEpc t0
        ; MRET
      ].
    Example femtokernel_init' (start handler_start iostate kernel_stack_top adv_start : N) : list AnnotInstr :=
      resolve_ASM (femtokernel_init_asm handler_start iostate kernel_stack_top adv_start) start.

    (* ====================================================================== *)
    (*  Layout                                                                 *)
    (* ====================================================================== *)

    Definition Label       : Set := string.
    Definition Block       : Set := list AnnotInstr.

    Definition entry              : Label := "entry".
    Definition handler_block0     : Label := "handler_block0".
    Definition handler_block1     : Label := "handler_block1".
    Definition handler_block2     : Label := "handler_block2".
    Definition isr_block0         : Label := "isr_block0".
    Definition isr_block1         : Label := "isr_block1".
    Definition button_block       : Label := "button".
    Definition update_mmio        : Label := "update_mmio".
    Definition skip_done_block0   : Label := "skip_done_block0".
    Definition skip_done_block1   : Label := "skip_done_block1".
    Definition skip_done_block2   : Label := "skip_done_block2".
    Definition skip_done_block3   : Label := "skip_done_block3".
    Definition skip_done_block4   : Label := "skip_done_block4".
    Definition skip_read          : Label := "skip_read".
    Definition skip_read32        : Label := "skip_read32".
    Definition skip_set           : Label := "skip_set".
    Definition skip_reflect       : Label := "skip_reflect".
    Definition unhandled          : Label := "unhandled".
    Definition rr                 : Label := "rr".
    Definition init_block         : Label := "init".

    (* In binary order; the sizes do not depend on the arguments. *)
    Definition femtokernel_block_layout : list (Label * Block) :=
      [ (entry             , femtokernel_entry' 0 0)                     (* 0x000 *)
      ; (handler_block0    , femtokernel_handler_block0' 0 0)            (* 0x004 *)
      ; (handler_block1    , femtokernel_handler_block1' 0 0 0)          (* 0x044 *)
      ; (handler_block2    , femtokernel_handler_block2' 0 0)            (* 0x054 *)
      ; (isr_block0        , femtokernel_isr_block0' 0 0 0)              (* 0x058 *)
      ; (isr_block1        , femtokernel_isr_block1' 0 0)                (* 0x074 *)
      ; (button_block      , femtokernel_button' 0 0 0 0)                (* 0x078 *)
      ; (update_mmio       , femtokernel_update_mmio' 0 0 0)             (* 0x0c8 *)
      ; (skip_done_block0  , femtokernel_skip_done_block0' 0 0)          (* 0x0f0 *)
      ; (skip_done_block1  , femtokernel_skip_done_block1' 0 0 0)        (* 0x0fc *)
      ; (skip_done_block2  , femtokernel_skip_done_block2' 0 0 0)        (* 0x108 *)
      ; (skip_done_block3  , femtokernel_skip_done_block3' 0 0 0)        (* 0x114 *)
      ; (skip_done_block4  , femtokernel_skip_done_block4' 0 0 0)        (* 0x120 *)
      ; (skip_read         , femtokernel_skip_read' 0 0)                 (* 0x12c *)
      ; (skip_read32       , femtokernel_skip_read32' 0)                 (* 0x140 *)
      ; (skip_set          , femtokernel_skip_set' 0 0)                  (* 0x144 *)
      ; (skip_reflect      , femtokernel_skip_reflect' 0 0)              (* 0x14c *)
      ; (unhandled         , femtokernel_unhandled' 0)                   (* 0x150 *)
      ; (rr                , femtokernel_rr' 0)                          (* 0x158 *)
      ; (init_block        , femtokernel_init' 0 0 0 0 0)                (* 0x194 *)
      ]%list.                                                            (* end: 0x2b0 *)

    Definition map_with_label {A B} (f : A -> B) (l : list (Label * A)) : list (Label * B) :=
      map (λ '(l, b), (l, f b)) l.

    Definition find_label {A} (label : Label) (l : list (Label * A)) (default : A) : A :=
      match find (λ '(l', _), String.eqb label l') l with
      | None   => default
      | Some e => snd e
      end.

    Definition block_size : list AST -> N :=
      N.of_nat ∘ Nat.mul bytes_per_instr  ∘ List.length.

    (* addrs_for_blocks returns a list of the same length as the given list of
       blocks, but with the address each block is located at, plus the end
       address under the label "_". *)
    Definition addrs_for_blocks (bs : list (Label * list AST)) (init_addr : N) : list (Label * N) :=
      let f (acc : list (Label * N) * N) (b : Label * list AST) : list (Label * N) * N :=
        let '(label, b) := b in
        let '(addrs, curr) := acc in
        (cons (label , curr) addrs, (curr + block_size b)%N) in
      let '(addrs, end_addr) := foldl f ([]%list, init_addr) bs in
      reverse (cons ("_", end_addr) addrs).

    (* The kernel is loaded at KERNEL_ROM_START. *)
    Definition init_addr : N := Eval compute in Layout.code_start.

    Definition femtokernel_block_addrs : list (Label * N) :=
      addrs_for_blocks (map_with_label filter_AnnotInstr_AST femtokernel_block_layout) init_addr.

    (* Note that we need to use "Eval compute in ..." for all addresses.
       In proofs below, we often use cbn/simpl/..., which will hang if we
       don't compute here. *)
    Definition code_end_addr : N :=
      Eval compute in snd (List.last femtokernel_block_addrs ("_", 0%N)).

    (* Kernel data, devices and the U-mode application: linker symbols,
       placed on the target by Layout.v. *)
    Definition iostate_addr          : N := Eval compute in Layout.iostate.          (* KERNEL_RAM_IOSTATE *)
    Definition kernel_stack_top_addr : N := Eval compute in Layout.kernel_stack_top. (* __kernel_stack_top *)
    Definition adv_addr              : N := Eval compute in Layout.adv_start.        (* ADV_START *)
    Definition adv_end_addr          : N := Eval compute in Layout.adv_end.          (* ADV_ROM_END *)
    Definition adv_ram_addr          : N := Eval compute in Layout.adversary_ram_start. (* ADVERSARY_RAM_START *)
    Definition ram_end_addr          : N := Eval compute in Layout.ram_end.          (* RAM_END *)
    Definition gpio_output_addr      : N := Eval compute in Layout.gpio_output.      (* GPIO_OUTPUT *)
    Definition button_interrupt_addr : N := Eval compute in Layout.button_interrupt. (* BUTTON_INTERRUPT *)
    Definition plic_sym_addr         : N := Eval compute in Layout.plic_sym.         (* PLIC_SYM *)

    Definition entry_addr            : N := Eval compute in find_label entry            femtokernel_block_addrs 0%N.
    Definition handler_block0_addr   : N := Eval compute in find_label handler_block0   femtokernel_block_addrs 0%N.
    Definition handler_block1_addr   : N := Eval compute in find_label handler_block1   femtokernel_block_addrs 0%N.
    Definition handler_block2_addr   : N := Eval compute in find_label handler_block2   femtokernel_block_addrs 0%N.
    Definition isr_block0_addr       : N := Eval compute in find_label isr_block0       femtokernel_block_addrs 0%N.
    Definition isr_block1_addr       : N := Eval compute in find_label isr_block1       femtokernel_block_addrs 0%N.
    Definition button_addr           : N := Eval compute in find_label button_block     femtokernel_block_addrs 0%N.
    Definition update_mmio_addr      : N := Eval compute in find_label update_mmio      femtokernel_block_addrs 0%N.
    Definition skip_done_block0_addr : N := Eval compute in find_label skip_done_block0 femtokernel_block_addrs 0%N.
    Definition skip_done_block1_addr : N := Eval compute in find_label skip_done_block1 femtokernel_block_addrs 0%N.
    Definition skip_done_block2_addr : N := Eval compute in find_label skip_done_block2 femtokernel_block_addrs 0%N.
    Definition skip_done_block3_addr : N := Eval compute in find_label skip_done_block3 femtokernel_block_addrs 0%N.
    Definition skip_done_block4_addr : N := Eval compute in find_label skip_done_block4 femtokernel_block_addrs 0%N.
    Definition skip_read_addr        : N := Eval compute in find_label skip_read        femtokernel_block_addrs 0%N.
    Definition skip_read32_addr      : N := Eval compute in find_label skip_read32      femtokernel_block_addrs 0%N.
    Definition skip_set_addr         : N := Eval compute in find_label skip_set         femtokernel_block_addrs 0%N.
    Definition skip_reflect_addr     : N := Eval compute in find_label skip_reflect     femtokernel_block_addrs 0%N.
    Definition unhandled_addr        : N := Eval compute in find_label unhandled        femtokernel_block_addrs 0%N.
    Definition rr_addr               : N := Eval compute in find_label rr               femtokernel_block_addrs 0%N.
    Definition init_block_addr       : N := Eval compute in find_label init_block       femtokernel_block_addrs 0%N.

    (* The blocks with their real arguments. *)
    Definition femtokernel_entry          := femtokernel_entry' entry_addr init_block_addr.
    Definition femtokernel_handler_block0 := femtokernel_handler_block0' handler_block0_addr isr_block0_addr.
    Definition femtokernel_handler_block1 := femtokernel_handler_block1' handler_block1_addr gpio_output_addr update_mmio_addr.
    Definition femtokernel_handler_block2 := femtokernel_handler_block2' handler_block2_addr skip_done_block0_addr.
    Definition femtokernel_isr_block0     := femtokernel_isr_block0' isr_block0_addr button_interrupt_addr button_addr.
    Definition femtokernel_isr_block1     := femtokernel_isr_block1' isr_block1_addr unhandled_addr.
    Definition femtokernel_button         := femtokernel_button' button_addr iostate_addr plic_sym_addr rr_addr.
    Definition femtokernel_update_mmio    := femtokernel_update_mmio' update_mmio_addr iostate_addr gpio_output_addr.
    Definition femtokernel_skip_done_block0 := femtokernel_skip_done_block0' skip_done_block0_addr skip_reflect_addr.
    Definition femtokernel_skip_done_block1 := femtokernel_skip_done_block1' skip_done_block1_addr adv_addr skip_reflect_addr.
    Definition femtokernel_skip_done_block2 := femtokernel_skip_done_block2' skip_done_block2_addr adv_end_addr skip_read_addr.
    Definition femtokernel_skip_done_block3 := femtokernel_skip_done_block3' skip_done_block3_addr adv_ram_addr skip_reflect_addr.
    Definition femtokernel_skip_done_block4 := femtokernel_skip_done_block4' skip_done_block4_addr ram_end_addr skip_reflect_addr.
    Definition femtokernel_skip_read      := femtokernel_skip_read' skip_read_addr skip_set_addr.
    Definition femtokernel_skip_read32    := femtokernel_skip_read32' skip_read32_addr.
    Definition femtokernel_skip_set       := femtokernel_skip_set' skip_set_addr rr_addr.
    Definition femtokernel_skip_reflect   := femtokernel_skip_reflect' skip_reflect_addr unhandled_addr.
    Definition femtokernel_unhandled      := femtokernel_unhandled' unhandled_addr.
    Definition femtokernel_rr             := femtokernel_rr' rr_addr.
    Definition femtokernel_init           :=
      femtokernel_init' init_block_addr handler_block0_addr iostate_addr kernel_stack_top_addr adv_addr.

    (* Sanity check against the binary: offsets relative to its load address
       KERNEL_ROM_START, here init_addr. *)
    Goal (handler_block0_addr - init_addr = 0x004 /\ handler_block1_addr - init_addr = 0x044
          /\ handler_block2_addr - init_addr = 0x054
          /\ isr_block0_addr - init_addr = 0x058 /\ isr_block1_addr - init_addr = 0x074
          /\ button_addr - init_addr = 0x078 /\ update_mmio_addr - init_addr = 0x0c8
          /\ skip_done_block0_addr - init_addr = 0x0f0 /\ skip_done_block1_addr - init_addr = 0x0fc
          /\ skip_done_block2_addr - init_addr = 0x108 /\ skip_done_block3_addr - init_addr = 0x114
          /\ skip_done_block4_addr - init_addr = 0x120
          /\ skip_read_addr - init_addr = 0x12c /\ skip_read32_addr - init_addr = 0x140
          /\ skip_set_addr - init_addr = 0x144 /\ skip_reflect_addr - init_addr = 0x14c
          /\ unhandled_addr - init_addr = 0x150 /\ rr_addr - init_addr = 0x158
          /\ init_block_addr - init_addr = 0x194 /\ code_end_addr - init_addr = 0x2b0)%N.
    Proof. repeat split; now vm_compute. Qed.

    (* __skip_done's bounds ascend, and adversary RAM runs to the end of the
       model's memory. *)
    Goal (adv_addr < adv_end_addr /\ adv_end_addr <= adv_ram_addr
          /\ adv_ram_addr < ram_end_addr /\ ram_end_addr = maxAddr)%N.
    Proof. repeat split; now vm_compute. Qed.

    (* The kernel's code ends before the U-mode image starts. *)
    Goal (code_end_addr <= adv_addr)%N.
    Proof. now vm_compute. Qed.

    (* Addresses the binary loads with a lone `lui`: their low 12 bits must
       be zero, otherwise the model would load a different value than the
       symbol. If one of these fails, the layout violates an alignment
       assumption of the code (or the code needs an `addi`). *)
    Goal lo12 Target.gpio_base = bv.zero
         /\ lo12 Target.plic_base = bv.zero
         /\ lo12 (Target.plic_enable0 - Target.plic_base) = bv.zero
         /\ lo12 Target.plic_threshold0 = bv.zero
         /\ lo12 adv_addr = bv.zero
         /\ lo12 Layout.region1 = bv.zero /\ lo12 Layout.region2 = bv.zero
         /\ lo12 Layout.region3 = bv.zero /\ lo12 Layout.region5 = bv.zero.
    Proof. repeat split; now vm_compute. Qed.

    (* Where the binary has lui + addi, the model does too (a zero %lo would
       still be correct, but these two have non-zero low bits on the board). *)
    Goal lo12 Layout.region0 <> bv.zero /\ lo12 Layout.region4 <> bv.zero.
    Proof. split; intros H; vm_compute in H; discriminate H. Qed.

  End FemtoKernel.
