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
     NArith.NArith
     Lists.List
     Strings.String.
From Katamaran Require Import
     RiscvPmp.GVT.Target.

Import ListNotations.

(* The "linker script" of the U-mode StopButton femtokernel (init.S built for
   fe310): where its code, its data and the U-mode application live on the
   target, and the PMP regions that follow from that. Kernel.v and the proofs
   only use these symbols. Built with GVT_PLATFORM=fe310.

   The values in the comments are those of the fe310 build (CMakeLists.txt,
   platform_regs.inc, init.S, `objdump -d init.elf`). *)

Module Layout.
  Local Open Scope N_scope.

  (* ---------------------------------------------------------------------- *)
  (* Flash and RAM                                                          *)
  (* ---------------------------------------------------------------------- *)
  Definition code_start          : N := Target.kernel_rom_start.   (* KERNEL_ROM_START     0x20010000 *)
  Definition adv_start           : N := Target.adv_rom_start.      (* ADVERSARY_ROM_START  0x20020000 *)
  Definition adv_end             : N := Target.adv_rom_end.        (* ADV_ROM_END          0x20030000 *)
  Definition kernel_ram_start    : N := Target.kernel_ram_start.   (* KERNEL_RAM_START     0x80000000 *)
  Definition adversary_ram_start : N := Target.adv_ram_start.      (* ADVERSARY_RAM_START  0x80001000 *)
  Definition ram_end             : N := Target.ram_end.            (* RAM_END              0x80004000 *)

  (* Kernel data, at the board offsets from KERNEL_RAM_START. iostate is the
     IO register (MMIO inside RAM, see Target.v). *)
  Definition iostate          : N := Target.io_register.           (* KERNEL_RAM_IOSTATE   0x80000000 *)
  Definition kernel_stack_top : N := Target.kernel_stack_top.      (* __kernel_stack_top   0x80001000 *)

  (* ---------------------------------------------------------------------- *)
  (* Devices                                                                *)
  (* ---------------------------------------------------------------------- *)
  Definition gpio_output      : N := Target.gpio_output_val.       (* GPIO_OUTPUT          0x1001200c *)
  Definition button_interrupt : N := Target.gpio_high_ip.          (* BUTTON_INTERRUPT     0x1001202c *)
  Definition plic_sym         : N := Target.plic_claim0.           (* PLIC_SYM             0x0c200004 *)
  Definition uart0_base       : N := Target.uart0_base.            (* UART0_BASE           0x10013000 *)
  Definition uart0_end        : N := Target.uart0_end.             (* UART0_END            0x10014000 *)

  (* ---------------------------------------------------------------------- *)
  (* PMP regions, as in init.S: pmpaddr values (address >> 2), all TOR or   *)
  (* OFF. Allow-list for U-mode; no match means no access below M-mode.     *)
  (*   0 UART0_BASE                         OFF  lower bound of 1           *)
  (*   1 [UART0_BASE, UART0_END)            RW-  UART0                      *)
  (*   2 ADV_START                          OFF  lower bound of 3           *)
  (*   3 [ADV_START, ADV_END)               R-X  U-mode image               *)
  (*   4 ADVERSARY_RAM_START                OFF  lower bound of 5           *)
  (*   5 [ADVERSARY_RAM_START, RAM_END)     RWX  U-mode RAM                 *)
  (* Everything else, in particular the kernel's code, iostate, the M-mode  *)
  (* stack, the GPIO block (LED and button) and the PLIC, is out of U-mode's *)
  (* reach.                                                                 *)
  (* ---------------------------------------------------------------------- *)
  Definition pmpaddr (a : N) : N := a / 4.

  Definition region0 : N := pmpaddr uart0_base.                    (* 0x04004c00 *)
  Definition region1 : N := pmpaddr uart0_end.                     (* 0x04005000 *)
  Definition region2 : N := pmpaddr adv_start.                     (* 0x08008000 *)
  Definition region3 : N := pmpaddr adv_end.                       (* 0x0800c000 *)
  Definition region4 : N := pmpaddr adversary_ram_start.           (* 0x20000400 *)
  Definition region5 : N := pmpaddr ram_end.                       (* 0x20001000 *)

  Definition regions : list N := [region0; region1; region2; region3; region4; region5].

  (* ---------------------------------------------------------------------- *)
  (* Obligations                                                            *)
  (* ---------------------------------------------------------------------- *)

  (* TOR needs ascending bounds (the .if/.error checks in init.S). *)
  Goal region0 < region1 /\ region1 <= region2 /\ region2 < region3 /\ region3 <= region4
       /\ region4 < region5.
  Proof. repeat split; now vm_compute. Qed.

  (* The region bounds are word aligned, so `>> 2` loses nothing. *)
  Goal map (fun r => 4 * r) regions =
       [uart0_base; uart0_end; adv_start; adv_end; adversary_ram_start; ram_end].
  Proof. now vm_compute. Qed.

  (* The layout fits the target: the kernel's code lies below the U-mode
     image, which ends before kernel RAM; iostate and the stack lie in
     kernel RAM, below U-mode RAM. *)
  Goal code_start < adv_start /\ adv_start < adv_end /\ adv_end <= kernel_ram_start
       /\ kernel_ram_start = iostate /\ iostate + 8 <= kernel_stack_top
       /\ kernel_stack_top <= adversary_ram_start /\ adversary_ram_start < ram_end
       /\ uart0_end <= Target.mmio_end.
  Proof. repeat split; now vm_compute. Qed.

  (* ---------------------------------------------------------------------- *)
  (* The board, and where each kernel object sits relative to the PMP       *)
  (* ---------------------------------------------------------------------- *)

  (* The addresses of the fe310 build (CMakeLists.txt, PLATFORM fe310;
     platform_regs.inc; init.S; `objdump -d init.elf`). Only used to check
     the model's map against them, never in a proof about the kernel. *)
  Module Board.
    Definition kernel_rom_start    : N := 0x20010000.  (* KERNEL_ROM_START *)
    Definition adv_start           : N := 0x20020000.  (* ADVERSARY_ROM_START *)
    Definition adv_end             : N := 0x20030000.  (* + ADVERSARY_ROM_LENGTH 0x10000 *)
    Definition kernel_ram_start    : N := 0x80000000.  (* KERNEL_RAM_START *)
    Definition adversary_ram_start : N := 0x80001000.  (* ADVERSARY_RAM_START *)
    Definition ram_end             : N := 0x80004000.  (* + ADVERSARY_RAM_LENGTH 0x3000 *)

    Definition plic_base          : N := 0x0c000000.
    Definition plic_enable0       : N := 0x0c002000.
    Definition plic_threshold0    : N := 0x0c200000.
    Definition plic_claim0        : N := 0x0c200004.
    Definition plic_end           : N := 0x10000000.
    Definition gpio_base          : N := 0x10012000.
    Definition uart0_base         : N := 0x10013000.
    Definition uart0_end          : N := 0x10014000.

    Definition iostate          : N := 0x80000000.  (* KERNEL_RAM_IOSTATE *)
    Definition kernel_stack_top : N := 0x80001000.  (* __kernel_stack_top *)

    (* The upper bounds of PMP entries 0..5 in bytes, as init.S computes
       them (REGIONn_ADDR << 2). *)
    Definition region_bounds : list N :=
      [uart0_base; uart0_end; adv_start; adv_end; adversary_ram_start; ram_end].

    (* The pmpaddr values in the binary (the lui/addi pairs of femto_init). *)
    Goal map (fun b => b / 4) region_bounds =
         [0x04004c00; 0x04005000; 0x08008000; 0x0800c000; 0x20000400; 0x20001000].
    Proof. now vm_compute. Qed.
  End Board.

  Definition region_bounds : list N := map (fun r => 4 * r) regions.

  (* The TOR interval an address falls into: the first entry whose upper
     bound lies above it (the bounds ascend, see above). length bounds means
     "above every entry". *)
  Fixpoint region_of (a : N) (bounds : list N) : nat :=
    match bounds with
    | []      => 0%nat
    | b :: bs => if a <? b then 0%nat else S (region_of a bs)
    end.

  (* Every object the kernel relies on, on the board and in the model, as
     half-open byte ranges [lo, hi). The kernel's code occupies its whole
     KERNEL_ROM region on the board (0x10000 bytes); in the model, the range
     up to adv_start. *)
  Definition placements : list (string * (N * N) * (N * N)) :=
    [("kernel code"%string,  (Board.kernel_rom_start, Board.adv_start),        (code_start, adv_start));
     ("U-mode image"%string, (Board.adv_start, Board.adv_end),                 (adv_start, adv_end));
     ("kernel RAM"%string,   (Board.kernel_ram_start, Board.adversary_ram_start), (kernel_ram_start, adversary_ram_start));
     ("iostate"%string,      (Board.iostate, Board.iostate + 4),                (iostate, iostate + 4));
     ("kernel stack"%string, (Board.kernel_stack_top - 48, Board.kernel_stack_top), (kernel_stack_top - 48, kernel_stack_top));
     ("U-mode RAM"%string,   (Board.adversary_ram_start, Board.ram_end),        (adversary_ram_start, ram_end));
     ("PLIC"%string,         (Board.plic_base, Board.plic_end),                 (Target.plic_base, Target.plic_end));
     ("GPIO"%string,         (Board.gpio_base, Board.gpio_base + 0x1000),       (Target.gpio_base, Target.gpio_end));
     ("UART0"%string,        (Board.uart0_base, Board.uart0_end),               (uart0_base, uart0_end))].

  (* An object is placed faithfully if, on both sides, it lies within a
     single PMP interval, and that interval has the same index on the board
     and in the model. With the same pmpcfg values (Kernel.v copies them
     from the binary), U-mode gets the same access to it on both sides. *)
  Definition placed_faithfully (p : string * (N * N) * (N * N)) : bool :=
    let '(_, (blo, bhi), (mlo, mhi)) := p in
    let rb := region_of blo Board.region_bounds in
    let rm := region_of mlo region_bounds in
    Nat.eqb rb (region_of (bhi - 1) Board.region_bounds)
    && Nat.eqb rm (region_of (mhi - 1) region_bounds)
    && Nat.eqb rb rm.

  Goal forallb placed_faithfully placements = true.
  Proof. now vm_compute. Qed.

  (* Inside kernel RAM, the kernel's objects sit at their board offsets. *)
  Goal map (fun a => a - kernel_ram_start) [iostate; kernel_stack_top]
       = map (fun a => a - Board.kernel_ram_start) [Board.iostate; Board.kernel_stack_top].
  Proof. now vm_compute. Qed.

  (* Inside the GPIO block, registers sit at their board offsets
     (platform_regs.inc); the kernel addresses them as GPIO_BASE + offset. *)
  Goal map (fun a => a - Target.gpio_base)
         [Target.gpio_input_en; Target.gpio_output_en; Target.gpio_output_val;
          Target.gpio_high_ie; Target.gpio_high_ip;
          Target.gpio_iof_en; Target.gpio_out_xor]
       = [0x04; 0x08; 0x0c; 0x28; 0x2c; 0x38; 0x40].
  Proof. now vm_compute. Qed.

  (* Inside the PLIC, priority and enable sit at their board offsets; the
     threshold/claim pair is moved closer (board PLIC_THRESHOLD0 = +0x200000,
     model +0x3000), which the kernel never sees: it loads the threshold's
     address with one lui and the claim address with lui/addi from the
     symbol. Claim follows threshold by one word on both sides. *)
  Goal Target.plic_priority Target.plic_irq_gpio3 - Target.plic_base = 0x2c
       /\ Target.plic_priority Target.plic_irq_gpio4 - Target.plic_base = 0x30
       /\ Target.plic_enable0 - Target.plic_base = Board.plic_enable0 - Board.plic_base
       /\ Target.plic_claim0 - Target.plic_threshold0 = Board.plic_claim0 - Board.plic_threshold0.
  Proof. repeat split; now vm_compute. Qed.
End Layout.
