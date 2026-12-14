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
     NArith.NArith.
From Katamaran Require Import
     RiscvPmp.GVT.Platform.

(* The target platform SiFive FE310-G002 (SparkFun RED-V RedBoard; platform
   fe310 of the GVT build; the U-mode femtokernel). Selected with
   GVT_PLATFORM=fe310; the build copies this file to examples/GVT/Target.v.

   As for virt, the map is compressed: devices, flash and RAM keep their
   board order, registers keep their offsets inside a device, and the board
   address of each symbol is given in its comment. Flash is modelled as RAM
   (writable: that gives untrusted code more power than the board does, never
   less), placed directly below RAM, so that the model's RAM is one
   contiguous range. The gap between the adversary image and RAM is not
   backed on the board; the model leaves it out.

   Alignment. The kernel (init.S built for fe310) loads some of these values
   with a single `lui`: the PLIC base and threshold, the GPIO base, and the
   PMP bounds that are 16 KiB aligned on the board (pmpaddr = address >> 2).
   Others take `lui` + `addi` because their low 12 bits are not zero (the
   PMP bounds UART0_BASE >> 2 and ADVERSARY_RAM_START >> 2). The values
   below keep each of these shapes; Layout.v checks them. *)

Module Target <: PLATFORM.
  Local Open Scope N_scope.

  (* ---------------------------------------------------------------------- *)
  (* MMIO window: one contiguous range that holds all devices.              *)
  (* ---------------------------------------------------------------------- *)
  Definition mmio_start : N := 0x0.

  (* 0x00000000 .. 0x0c000000: debug, mask ROM, OTP, CLINT, ITIM (nothing the
     kernel uses; no access for U-mode) *)

  (* PLIC, 0x0c000000 .. 0x10000000. Only context 0 (M) is used. *)
  Definition plic_base       : N := 0x1000.                (* 0x0c000000 *)
  (* priority of source [irq]: plic_base + 4 * irq *)
  Definition plic_priority (irq : N) : N := plic_base + 4 * irq.
  Definition plic_enable0    : N := plic_base + 0x2000.    (* 0x0c002000 *)
  Definition plic_threshold0 : N := plic_base + 0x3000.    (* 0x0c200000 *)
  Definition plic_claim0     : N := plic_threshold0 + 4.   (* 0x0c200004 *)
  Definition plic_end        : N := plic_base + 0x4000.    (* 0x10000000 *)
  (* The GPIO pins 3 and 4 (reset, stop) at the PLIC: sources 8 + pin *)
  Definition plic_irq_gpio3  : N := 11.
  Definition plic_irq_gpio4  : N := 12.

  (* GPIO, 0x10012000 .. 0x10013000; register offsets as on the board *)
  Definition gpio_base       : N := 0x5000.                (* 0x10012000 *)
  Definition gpio_input_en   : N := gpio_base + 0x04.
  Definition gpio_output_en  : N := gpio_base + 0x08.
  Definition gpio_output_val : N := gpio_base + 0x0c.      (* GPIO_OUTPUT: the LED *)
  Definition gpio_pue        : N := gpio_base + 0x10.
  Definition gpio_ds         : N := gpio_base + 0x14.
  Definition gpio_high_ie    : N := gpio_base + 0x28.
  Definition gpio_high_ip    : N := gpio_base + 0x2c.      (* BUTTON_INTERRUPT *)
  Definition gpio_iof_en     : N := gpio_base + 0x38.
  Definition gpio_iof_sel    : N := gpio_base + 0x3c.
  Definition gpio_out_xor    : N := gpio_base + 0x40.
  Definition gpio_end        : N := gpio_base + 0x1000.

  (* UART0, 0x10013000 .. 0x10014000: the device U-mode may use *)
  Definition uart0_base      : N := 0x7000.                (* 0x10013000 *)
  Definition uart0_end       : N := uart0_base + 0x1000.   (* 0x10014000 *)

  (* The rest of the window models no device; Base.v puts the shutdown word
     in its last word, outside every range U-mode may access. *)
  Definition mmio_size : N := 0xc000.
  Definition mmio_end  : N := mmio_start + mmio_size.

  (* ---------------------------------------------------------------------- *)
  (* Flash and RAM, as one range                                            *)
  (* ---------------------------------------------------------------------- *)
  Definition ram_start : N := mmio_end.

  (* Flash, 0x20000000 .. *)
  Definition kernel_rom_start : N := ram_start.             (* KERNEL_ROM_START    0x20010000 *)
  Definition adv_rom_start    : N := kernel_rom_start + 0x4000. (* ADVERSARY_ROM_START 0x20020000 *)
  Definition adv_rom_end      : N := adv_rom_start + 0x4000. (* ADV_ROM_END        0x20030000 *)

  (* RAM, 0x80000000 .. 0x80004000 (16 KiB, at full size) *)
  Definition kernel_ram_start : N := adv_rom_end.           (* KERNEL_RAM_START    0x80000000 *)
  Definition io_register      : N := kernel_ram_start.      (* KERNEL_RAM_IOSTATE  0x80000000 *)
  Definition kernel_stack_top : N := kernel_ram_start + 0x1000. (* __kernel_stack_top 0x80001000 *)
  Definition adv_ram_start    : N := kernel_stack_top.      (* ADVERSARY_RAM_START 0x80001000 *)
  Definition ram_end          : N := adv_ram_start + 0x3000. (* RAM_END            0x80004000 *)
  Definition ram_size         : N := ram_end - ram_start.

  (* MMIO inside RAM: only the IO register, the kernel's iostate word (see
     the virt Target.v for what that means). The LED and the button are
     device registers in the window above. *)
  Definition ram_mmio_register : N := io_register.
  Definition ram_mmio_windows : list (N * N) := nil.

  (* The IO protocol (Sig.v).
     - The LED is pin 5. Every register that can drive it counts: the output
       value, output enable, pull-up, drive strength (+0x08 .. +0x18) and the
       IOF selection and output inversion (+0x38 .. +0x44). Each is one word
       for all 32 pins.
     - The button events are the pending bits of the GPIO high-level
       interrupt (high_ip, write 1 to clear): bit 3 is a reset, bit 4 a stop,
       as the kernel's __button reads them. A word read of high_ip is the
       input event. *)
  Definition led_ranges : list (N * N) :=
    cons (gpio_output_en, 0x10) (cons (gpio_iof_en, 0xc) nil).
  Definition button_range : N * N := (gpio_high_ip, 4).
  Definition button_seen (x : N) : bool * bool := (N.testbit x 3, N.testbit x 4).

  (* The map is ordered as on the board and nothing overlaps. *)
  Goal mmio_start <= plic_base /\ plic_claim0 + 4 <= plic_end /\ plic_end <= gpio_base
       /\ gpio_out_xor + 4 <= gpio_end /\ gpio_end <= uart0_base
       /\ uart0_end + 4 <= mmio_end /\ mmio_end <= ram_start
       /\ kernel_rom_start < adv_rom_start /\ adv_rom_start < adv_rom_end
       /\ adv_rom_end <= kernel_ram_start /\ io_register + 8 <= kernel_stack_top
       /\ kernel_stack_top <= adv_ram_start /\ adv_ram_start < ram_end.
  Proof. repeat split; now vm_compute. Qed.
End Target.
