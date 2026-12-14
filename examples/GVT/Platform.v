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

(* The interface between a target platform and the ISA layer.

   Each platform has its own Target.v (examples/GVT/platform/<name>/), and
   the build copies the selected one to examples/GVT/Target.v (Makefile,
   GVT_PLATFORM). Base.v and Sig.v may use only what is declared here; the
   other symbols of a Target are for the kernel of that platform (its
   Layout.v and Kernel.v). Addresses are model addresses, see Target.v. *)
Module Type PLATFORM.
  (* The device window: one contiguous range below RAM that holds all
     devices. Base.v puts the shutdown word in its last word. *)
  Parameter mmio_start mmio_size : N.

  (* RAM: one contiguous range (on a board with flash, flash and RAM
     together, compressed). *)
  Parameter ram_start ram_size : N.

  (* The IO register: one word inside RAM whose word accesses go to RAM and
     are recorded as IO events (Base.v). The kernel's decision. *)
  Parameter ram_mmio_register : N.

  (* Further MMIO windows inside RAM, backed by the abstract device. *)
  Parameter ram_mmio_windows : list (N * N).

  (* Everything whose writes can drive the LED: the IO protocol allows a
     non-zero write there only while the decision is SGo (Sig.v). *)
  Parameter led_ranges : list (N * N).

  (* Where the button events are read: a read of exactly this range is an
     input event of the IO protocol, and button_seen decodes the value read
     into (reset, stop). *)
  Parameter button_range : N * N.
  Parameter button_seen : N -> bool * bool.
End PLATFORM.
