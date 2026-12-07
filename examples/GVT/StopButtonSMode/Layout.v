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

(* The "linker script" of the S-mode StopButton femtokernel: where its code,
   its data and the S-mode payload live on the target, and the PMP regions
   that follow from that. Kernel.v and the proofs only use these symbols.

   The values in the comments are those of the QEMU build (linker script and
   init.S). *)

Module Layout.
  Local Open Scope N_scope.

  (* ---------------------------------------------------------------------- *)
  (* RAM                                                                    *)
  (* ---------------------------------------------------------------------- *)
  Definition code_start          : N := Target.ram_start.            (* KERNEL_ROM_START     0x80000000 *)
  Definition adv_start           : N := Target.ram_start + 0x4000.   (* ADVERSARY_ROM_START  0x80010000 *)
  Definition kernel_ram_start    : N := Target.kernel_ram_start.     (* KERNEL_RAM_START     0x80030000 *)
  Definition kernel_ram_private  : N := Target.kernel_ram_start + 0x8. (* KERNEL_RAM_PRIVATE   0x80030008 *)
  Definition adversary_ram_start : N := Target.ram_start + 0xc000.   (* ADVERSARY_RAM_START  0x80040000 *)
  Definition ram_end             : N := Target.ram_end.              (* RAM_END              0x88000000 *)

  (* Kernel data, at the board offsets from KERNEL_RAM_START. *)
  Definition rx_used_seen     : N := kernel_ram_start + 0x3004.      (* rx_used_seen         0x80033004 *)
  Definition kernel_stack_top : N := adversary_ram_start.            (* __kernel_stack_top   0x80040000 *)

  (* ---------------------------------------------------------------------- *)
  (* Kernel RAM that is MMIO in the model (see Target.v): the IO register,  *)
  (* the LED word and the virtqueue memory shared with the button device.  *)
  (* ---------------------------------------------------------------------- *)
  Definition iostate   : N := Target.io_register.                    (* KERNEL_RAM_IOSTATE   0x80030000 *)
  Definition led_sim   : N := Target.io_led.                         (* KERNEL_RAM_LED_SIM   0x80030004 *)
  Definition virtq_mem : N := Target.vq_mem.                         (* virtq_mem            0x80031000 *)
  Definition rx_buf    : N := Target.vq_rx_buf.                      (* rx_buf               0x80033000 *)

  (* ---------------------------------------------------------------------- *)
  (* PMP regions, as in init.S: pmpaddr values (address >> 2), all TOR.     *)
  (* Deny-list for S-mode: among 0..9 even entries RWX, odd R-X; 7, 10    *)
  (* and 13 deny all access, 11 and 14 are RWX, 12 is R-X.                 *)
  (*   0 [0,                   CLINT)               RWX                     *)
  (*   1 [CLINT,               CLINT end)           R-X  mtimecmp, msip     *)
  (*   2 [..,                  PLIC prio[button])   RWX                     *)
  (*   3 [PLIC prio[button],   +4)                  R-X                     *)
  (*   4 [..,                  PLIC enable0)        RWX                     *)
  (*   5 [PLIC enable0,        PLIC enable1)        R-X  M context          *)
  (*   6 [..,                  PLIC threshold0)     RWX                     *)
  (*   7 [PLIC threshold0,     PLIC threshold1)     ---  M context (claim)  *)
  (*   8 [..,                  virtio slots)        RWX  PLIC S context     *)
  (*   9 [virtio slots,        code_start)          R-X  virtio, device     *)
  (*                                                     memory             *)
  (*  10 [code_start,          adv_start)           ---  kernel code        *)
  (*  11 [adv_start,           kernel_ram_start)    RWX  S-mode image       *)
  (*  12 [kernel_ram_start,    kernel_ram_private)  R-X  iostate, LED word, *)
  (*                                                     nothing else       *)
  (*  13 [kernel_ram_private,  adversary_ram_start) ---  virtqueue memory, *)
  (*                                                     kernel data, stack *)
  (*  14 [adversary_ram_start, ram_end)             RWX  S-mode RAM         *)
  (* S-mode can neither read nor execute the kernel's code: its bytes stay  *)
  (* the kernel's alone, which is what the adversary's memory in the       *)
  (* integrity theorem needs (no live byte the kernel owns is S-accessible). *)
  (* Kernel RAM is split so S-mode can still read the decision and the LED *)
  (* (legacy applications do), but not the virtqueue memory the button     *)
  (* device writes: the IO protocol about button presses needs the kernel  *)
  (* to be the only reader of rx_buf.                                      *)
  (* ---------------------------------------------------------------------- *)
  Definition pmpaddr (a : N) : N := a / 4.

  Definition region0  : N := pmpaddr Target.clint_base.                            (* 0x00800000 *)
  Definition region1  : N := pmpaddr Target.clint_end.                             (* 0x00804000 *)
  Definition region2  : N := pmpaddr (Target.plic_priority Target.virtio_irq).     (* 0x03000008 *)
  Definition region3  : N := pmpaddr (Target.plic_priority (Target.virtio_irq + 1)). (* 0x03000009 *)
  Definition region4  : N := pmpaddr Target.plic_enable0.                          (* 0x03000800 *)
  Definition region5  : N := pmpaddr Target.plic_enable1.                          (* 0x03000820 *)
  Definition region6  : N := pmpaddr Target.plic_threshold0.                       (* 0x03080000 *)
  Definition region7  : N := pmpaddr Target.plic_threshold1.                       (* 0x03080400 *)
  Definition region8  : N := pmpaddr Target.virtio_slots_start.                    (* 0x04000400 *)
  Definition region9  : N := pmpaddr code_start.                                   (* 0x20000000 *)
  Definition region10 : N := pmpaddr adv_start.                                    (* 0x20004000 *)
  Definition region11 : N := pmpaddr kernel_ram_start.                             (* 0x2000c000 *)
  Definition region12 : N := pmpaddr kernel_ram_private.                           (* 0x2000c002 *)
  Definition region13 : N := pmpaddr adversary_ram_start.                          (* 0x20010000 *)
  Definition region14 : N := pmpaddr ram_end.                                      (* 0x22000000 *)

  Definition regions : list N :=
    [region0; region1; region2; region3; region4; region5; region6;
     region7; region8; region9; region10; region11; region12; region13; region14].

  (* ---------------------------------------------------------------------- *)
  (* Obligations                                                            *)
  (* ---------------------------------------------------------------------- *)

  (* TOR needs ascending bounds (the .if/.error checks in init.S). *)
  Goal region0 <= region1 /\ region1 <= region2 /\ region2 <= region3 /\ region3 <= region4
       /\ region4 <= region5 /\ region5 <= region6 /\ region6 <= region7 /\ region7 <= region8
       /\ region8 <= region9 /\ region9 <= region10 /\ region10 <= region11 /\ region11 <= region12
       /\ region12 <= region13 /\ region13 <= region14.
  Proof. repeat split; now vm_compute. Qed.

  (* The region bounds are word aligned, so `>> 2` loses nothing. *)
  Goal map (fun r => 4 * r) regions =
       [Target.clint_base; Target.clint_end;
        Target.plic_priority Target.virtio_irq; Target.plic_priority (Target.virtio_irq + 1);
        Target.plic_enable0; Target.plic_enable1;
        Target.plic_threshold0; Target.plic_threshold1;
        Target.virtio_slots_start; code_start; adv_start; kernel_ram_start; kernel_ram_private;
        adversary_ram_start; ram_end].
  Proof. now vm_compute. Qed.

  (* The layout fits the target, in the order the PMP regions rely on. *)
  Goal Target.virtio_slots_start < code_start /\ code_start < adv_start /\ adv_start < kernel_ram_start
       /\ kernel_ram_start < kernel_ram_private /\ kernel_ram_private < adversary_ram_start
       /\ adversary_ram_start < ram_end
       /\ led_sim + 4 <= kernel_ram_private /\ kernel_ram_private <= virtq_mem
       /\ rx_buf + 4 <= rx_used_seen /\ rx_used_seen + 4 <= kernel_stack_top
       /\ Target.virtio_slots_start <= Target.virtio_base.
  Proof. repeat split; now vm_compute. Qed.

  (* Entry 12 is exactly the two MMIO windows: no S-accessible PMP entry
     mixes MMIO and RAM. An access passes the PMP only if it lies inside one
     entry, so every S access is either all MMIO or all RAM; the universal
     memory contracts rely on this (the RAM path needs every byte to be
     RAM). Widening entry 12 breaks this goal. *)
  Goal kernel_ram_start = Target.io_register /\ kernel_ram_private = Target.io_led + 4
       /\ Target.io_led = Target.io_register + 4.
  Proof. repeat split; now vm_compute. Qed.

  (* ---------------------------------------------------------------------- *)
  (* The board, and where each kernel object sits relative to the PMP       *)
  (* ---------------------------------------------------------------------- *)

  (* The addresses of the QEMU virt build (CMakeLists.txt, PLATFORM
     qemu-virt; init.S; `nm -n init.elf`). Only used to check the model's
     map against them, never in a proof about the kernel. *)
  Module Board.
    Definition kernel_rom_start    : N := 0x80000000.  (* KERNEL_ROM_START *)
    Definition adv_start           : N := 0x80010000.  (* ADVERSARY_ROM_START *)
    Definition kernel_ram_start    : N := 0x80030000.  (* KERNEL_RAM_START *)
    Definition kernel_ram_private  : N := 0x80030008.  (* KERNEL_RAM_PRIVATE *)
    Definition adversary_ram_start : N := 0x80040000.  (* ADVERSARY_RAM_START *)
    Definition ram_end             : N := 0x88000000.  (* + ADVERSARY_RAM_LENGTH 0x7FC0000 *)

    Definition clint_base         : N := 0x02000000.
    Definition clint_end          : N := 0x02010000.  (* + CLINT_SIZE *)
    Definition clint_mtimecmp0    : N := 0x02004000.
    Definition plic_base          : N := 0x0c000000.
    Definition plic_enable0       : N := 0x0c002000.
    Definition plic_enable1       : N := 0x0c002080.
    Definition plic_threshold0    : N := 0x0c200000.
    Definition plic_claim0        : N := 0x0c200004.
    Definition plic_threshold1    : N := 0x0c201000.
    Definition virtio_slots_start : N := 0x10001000.
    Definition virtio_base        : N := 0x10008000.
    Definition virtio_irq         : N := 8.

    Definition iostate          : N := 0x80030000.  (* KERNEL_RAM_IOSTATE *)
    Definition led_sim          : N := 0x80030004.  (* KERNEL_RAM_LED_SIM *)
    Definition virtq_mem        : N := 0x80031000.
    Definition rx_buf           : N := 0x80033000.
    Definition rx_used_seen     : N := 0x80033004.
    Definition kernel_stack_bot : N := 0x8003f800.  (* __kernel_stack_bottom *)
    Definition kernel_stack_top : N := 0x80040000.  (* __kernel_stack_top *)

    (* The upper bounds of PMP entries 0..14 in bytes, as init.S computes
       them (REGIONn_ADDR << 2). *)
    Definition region_bounds : list N :=
      [clint_base; clint_end;
       plic_base + 4 * virtio_irq; plic_base + 4 * (virtio_irq + 1);
       plic_enable0; plic_enable1; plic_threshold0; plic_threshold1;
       virtio_slots_start; kernel_rom_start; adv_start; kernel_ram_start; kernel_ram_private;
       adversary_ram_start; ram_end].

    (* The REGIONn_ADDR values of the ELF (nm -n init.elf). *)
    Goal map (fun b => b / 4) region_bounds =
         [0x00800000; 0x00804000; 0x03000008; 0x03000009; 0x03000800; 0x03000820;
          0x03080000; 0x03080400; 0x04000400; 0x20000000; 0x20004000; 0x2000c000;
          0x2000c002; 0x20010000; 0x22000000].
    Proof. now vm_compute. Qed.
  End Board.

  Definition region_bounds : list N := map (fun r => 4 * r) regions.

  (* The TOR entry an address falls into: the first entry whose upper bound
     lies above it (the bounds ascend, see above). length bounds means
     "above every entry". *)
  Fixpoint region_of (a : N) (bounds : list N) : nat :=
    match bounds with
    | []      => 0%nat
    | b :: bs => if a <? b then 0%nat else S (region_of a bs)
    end.

  (* Every object the kernel relies on, on the board and in the model, as
     half-open byte ranges [lo, hi). *)
  Definition placements : list (string * (N * N) * (N * N)) :=
    [("kernel code"%string,      (Board.kernel_rom_start, Board.adv_start),            (code_start, adv_start));
     ("S-mode image"%string,     (Board.adv_start, Board.kernel_ram_start),            (adv_start, kernel_ram_start));
     ("kernel RAM, S-readable"%string, (Board.kernel_ram_start, Board.kernel_ram_private), (kernel_ram_start, kernel_ram_private));
     ("kernel RAM, private"%string, (Board.kernel_ram_private, Board.adversary_ram_start), (kernel_ram_private, adversary_ram_start));
     ("iostate"%string,          (Board.iostate, Board.iostate + 4),                   (iostate, iostate + 4));
     ("LED_SIM"%string,          (Board.led_sim, Board.led_sim + 4),                   (led_sim, led_sim + 4));
     ("virtq_mem"%string,        (Board.virtq_mem, Board.virtq_mem + 0x2000),          (virtq_mem, virtq_mem + 0x2000));
     ("rx_buf"%string,           (Board.rx_buf, Board.rx_buf + 4),                     (rx_buf, rx_buf + 4));
     ("rx_used_seen"%string,     (Board.rx_used_seen, Board.rx_used_seen + 4),         (rx_used_seen, rx_used_seen + 4));
     ("kernel stack"%string,     (Board.kernel_stack_bot, Board.kernel_stack_top),     (kernel_stack_top - 52, kernel_stack_top));
     ("S-mode RAM"%string,       (Board.adversary_ram_start, Board.ram_end),           (adversary_ram_start, ram_end));
     ("mtimecmp0"%string,        (Board.clint_mtimecmp0, Board.clint_mtimecmp0 + 8),   (Target.clint_mtimecmp0, Target.clint_mtimecmp0 + 8));
     ("PLIC priority[8]"%string, (Board.plic_base + 32, Board.plic_base + 36),         (Target.plic_priority Target.virtio_irq, Target.plic_priority Target.virtio_irq + 4));
     ("PLIC enable0"%string,     (Board.plic_enable0, Board.plic_enable0 + 4),         (Target.plic_enable0, Target.plic_enable0 + 4));
     ("PLIC claim0"%string,      (Board.plic_threshold0, Board.plic_claim0 + 4),       (Target.plic_threshold0, Target.plic_claim0 + 4));
     ("button virtio"%string,    (Board.virtio_base, Board.virtio_base + 0x100),       (Target.virtio_base, Target.virtio_base + 0x100))].

  (* An object is placed faithfully if, on both sides, it lies within a
     single PMP entry, and that entry has the same index on the board and in
     the model. With the same pmpcfg values (Kernel.v copies them from the
     binary), that means S-mode gets the same access to it on both sides. *)
  Definition placed_faithfully (p : string * (N * N) * (N * N)) : bool :=
    let '(_, (blo, bhi), (mlo, mhi)) := p in
    let rb := region_of blo Board.region_bounds in
    let rm := region_of mlo region_bounds in
    Nat.eqb rb (region_of (bhi - 1) Board.region_bounds)
    && Nat.eqb rm (region_of (mhi - 1) region_bounds)
    && Nat.eqb rb rm.

  (* Inside kernel RAM, the kernel's objects sit at their board offsets. *)
  Goal map (fun a => a - kernel_ram_start) [iostate; led_sim; virtq_mem; rx_buf; rx_used_seen]
       = map (fun a => a - Board.kernel_ram_start)
             [Board.iostate; Board.led_sim; Board.virtq_mem; Board.rx_buf; Board.rx_used_seen].
  Proof. now vm_compute. Qed.

  (* Every object is placed faithfully. *)
  Goal forallb placed_faithfully placements = true.
  Proof. now vm_compute. Qed.
End Layout.
