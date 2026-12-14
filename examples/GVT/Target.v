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

(* The target platform QEMU virt (platform qemu-virt of the GVT build; the
   S-mode femtokernel). Selected with GVT_PLATFORM=virt, the default; the
   build copies this file to examples/GVT/Target.v.

   The memory map of the machine the GVT examples run on.

   The ISA layer (Base.v and everything built on it) only refers to the
   symbols below, never to concrete addresses. Kernel code and proofs do the
   same, so the verification does not depend on where things are, only on the
   order and alignment constraints stated alongside. Choosing the physical
   values instead would not change any proof, only make them slower: the
   model enumerates its address space.

   The map follows QEMU's riscv32 `virt` board: all devices sit below RAM, in
   the same order as on the board, but compressed. The physical address of
   each symbol is given in its comment.

   Alignment. The kernel loads some addresses with a single `lui`, either
   directly (low 12 bits zero: 4 KiB aligned) or as a pmpaddr value, i.e.
   shifted right by two (16 KiB aligned). Layouts built on this map state
   those obligations next to the code that needs them. *)

Module Target <: PLATFORM.
  Local Open Scope N_scope.

  (* ---------------------------------------------------------------------- *)
  (* MMIO window: one contiguous range that holds all devices.              *)
  (* ---------------------------------------------------------------------- *)
  Definition mmio_start : N := 0x0.

  (* 0x00000000 .. 0x02000000: test finisher, RTC, ... (nothing the kernel
     uses; accessible to S-mode) *)

  (* CLINT, 0x02000000 .. 0x02010000 *)
  Definition clint_base      : N := 0x4000.                (* 0x02000000 *)
  Definition clint_size      : N := 0x4000.                (* 0x00010000 *)
  Definition clint_end       : N := clint_base + clint_size.
  Definition clint_mtimecmp0 : N := clint_base + 0x1000.   (* 0x02004000 *)

  (* PLIC, 0x0c000000 .. *)
  Definition plic_base       : N := 0x8000.                (* 0x0c000000 *)
  (* priority of source [irq]: plic_base + 4 * irq *)
  Definition plic_priority (irq : N) : N := plic_base + 4 * irq.
  Definition plic_enable0    : N := plic_base + 0x2000.    (* 0x0c002000, context 0 (M) *)
  Definition plic_enable1    : N := plic_enable0 + 0x80.   (* 0x0c002080, context 1 (S) *)
  Definition plic_threshold0 : N := 0xc000.                (* 0x0c200000, context 0 (M) *)
  Definition plic_claim0     : N := plic_threshold0 + 4.   (* 0x0c200004 *)
  Definition plic_threshold1 : N := plic_threshold0 + 0x1000. (* 0x0c201000, context 1 (S) *)

  (* 0x0c201000 .. 0x10001000: PLIC context 1, UART (accessible to S-mode) *)

  (* virtio-mmio slots, 0x10001000 .. 0x10009000. Only the slot of the button
     device is modelled. *)
  Definition virtio_slots_start : N := 0xe000.             (* 0x10001000 *)
  Definition virtio_base        : N := 0xe000.             (* 0x10008000 *)
  (* IRQ of the button device at the PLIC *)
  Definition virtio_irq         : N := 8.

  (* The rest of the window models no device; Base.v puts the shutdown word
     in its last word. *)
  Definition mmio_size : N := 0x14000.
  Definition mmio_end  : N := mmio_start + mmio_size.

  (* ---------------------------------------------------------------------- *)
  (* RAM, 0x80000000 .. 0x88000000                                          *)
  (* ---------------------------------------------------------------------- *)
  Definition ram_start : N := mmio_end.                    (* 0x80000000 *)
  Definition ram_size  : N := 2^16.
  Definition ram_end   : N := ram_start + ram_size.        (* 0x88000000 *)

  (* Kernel RAM. Its first 16 KiB hold the kernel's objects at their board
     offsets from KERNEL_RAM_START; the model's RAM is smaller than the
     board's, so only the stack top moves (Layout.v). Some of these objects
     are MMIO in the model, see below, so their addresses live here rather
     than in Layout.v. *)
  Definition kernel_ram_start : N := ram_start + 0x8000.   (* KERNEL_RAM_START   0x80030000 *)
  Definition io_register      : N := kernel_ram_start.     (* KERNEL_RAM_IOSTATE 0x80030000 *)
  Definition io_led           : N := kernel_ram_start + 0x4.    (* KERNEL_RAM_LED_SIM 0x80030004 *)
  Definition vq_mem           : N := kernel_ram_start + 0x1000. (* virtq_mem 0x80031000: two pages, used ring at +0x1000 *)
  Definition vq_rx_buf        : N := kernel_ram_start + 0x3000. (* rx_buf    0x80033000 *)

  (* MMIO inside RAM. Base.v counts these addresses as MMIO and takes them
     out of the live RAM addresses, so a RAM access can only reach them by
     owning their bytes, which nobody does: accesses go through the MMIO path
     and are recorded as IO events. Everything here must fit below
     2^xlenbits (Base.v checks that) and is meant to lie inside RAM.

     - The IO register: the kernel's iostate word. On the board it is plain
       kernel RAM, and in the model it still behaves like RAM (a read returns
       what was last written), but its word accesses are also recorded, so
       the kernel's decision is visible in the trace (the IO protocol in
       Sig.v is about it). One word long.
     - Device windows, backed by the abstract device of Base.v (reads may
       return anything):
       * the LED word, the device the IO protocol is about; on the board a
         PMP-guarded word of kernel RAM, written only by the kernel;
       * the memory shared with the button device: the virtqueue and its
         receive buffer. The kernel hands their addresses to the virtio
         device, which then writes the used ring and the button byte there
         itself, not through CPU stores. The model has no such device-side
         writes, so it treats this memory as part of the device. *)
  Definition ram_mmio_register : N := io_register.
  Definition io_led_range : N * N := (io_led, 4).
  Definition ram_mmio_windows : list (N * N) :=
    cons io_led_range (cons (vq_mem, (vq_rx_buf + 4) - vq_mem) nil).

  (* The IO protocol (Sig.v). The LED is the LED word. The button events
     arrive as bytes in the receive buffer: a one-byte read of its first
     byte is the input event, decoded as the kernel does
     (virtio_btn_handle_byte): 'r' is a reset, 's' a stop, anything else
     both. *)
  Definition led_ranges : list (N * N) := cons io_led_range nil.
  Definition button_range : N * N := (vq_rx_buf, 1).
  Definition byte_reset : N := 114.   (* 'r' *)
  Definition byte_stop  : N := 115.   (* 's' *)
  Definition button_seen (x : N) : bool * bool :=
    if N.eqb x byte_reset then (true, false)
    else if N.eqb x byte_stop then (false, true)
    else (true, true).

  (* The map is ordered as on the board and nothing overlaps. *)
  Goal mmio_start <= clint_base /\ clint_end <= plic_base
       /\ plic_enable1 <= plic_threshold0 /\ plic_threshold1 <= virtio_slots_start
       /\ virtio_slots_start <= virtio_base /\ virtio_base + 0x1000 <= mmio_end
       /\ mmio_end <= ram_start
       /\ ram_start <= kernel_ram_start /\ io_register + 4 <= io_led
       /\ io_led + 4 <= vq_mem /\ vq_mem + 0x2000 <= vq_rx_buf
       /\ vq_rx_buf + 4 <= ram_end.
  Proof. repeat split; now vm_compute. Qed.
End Target.
