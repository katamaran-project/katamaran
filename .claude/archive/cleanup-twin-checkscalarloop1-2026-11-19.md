# BearSSLCheckScalarLoop1 deleted by PLAN-cleanup Phase 4 (2026-11-19, Emiel's decision)

Emiel (2026-11-19): `BearSSLCheckScalarLoop1` IS a twin of `Example/CheckScalar/CheckScalarParamLoop1`: the same source loop (`lbu; addi 1; or; bne`) with a different register allocation (A0/A1/A2/A3 vs A5/A4/A2/A6). Deleted as in step 0 (decision 10) instead of migrated to `gen_prog_contract`. End theorems removed from the trusted surface: `check_scalar_loop1_noninterferent_param` (was in gate.sh AXIOM_CLEAN_THMS) and `check_scalar_loop1_noninterferent` (fixed address, not listed). It was the last user of `gen_contract_rel_bytes`.

Each file verbatim as of commit `c839f185` (also recoverable from git history).

## case_study/RiscvPmp/CFGVer/Example/BearSSLCheckScalarLoop1.v (lines 1-136, all)

```coq
(******************************************************************************)
(* Copyright (c) 2020 Steven Keuchel, Dominique Devriese, Sander Huyghebaert  *)
(* All rights reserved.                                                       *)
(*                                                                            *)
(* Redistribution and use in source and binary forms, with or without         *)
(* modification, are permitted provided that the following conditions are     *)
(* met:                                                                       *)
(*                                                                            *)
(* 1. Redistributions of source code must retain the above copyright notice,  *)
(*    this list of conditions and this disclaimer.                            *)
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

(* ========================================================================= *)
(* Example/BearSSLCheckScalarLoop1.v — BearSSL P-256 `check_scalar` loop 1.   *)
(*                                                                           *)
(* Promoted from the ZZByteLoop1* throwaway probes (PLAN-byte-memory.md §6   *)
(* step 2 / PLAN-check-scalar-full.md §3) once the byte-granular Iris wiring *)
(* (gen_contract_noninterferent_rel_bytes, EndToEnd.v) landed.  The first    *)
(* byte-granular (lbu) example in the repo -- klen fixed at the real P-256   *)
(* value 32, not left parametric in the trip count.                         *)
(*                                                                           *)
(* The instruction list and reg/byte spec definitions below are             *)
(* STATEMENT-RELEVANT: the noninterference theorem in                        *)
(* BearSSLCheckScalarLoop1Result.v references them by name.  The contract    *)
(* and valid_* VC proof are not.                                            *)
(* ========================================================================= *)

From Katamaran Require Import RiscvPmp.CFGVer.Example.Prelude.

(* ------------------------------------------------------------------------ *)
(* ORIGINAL C — BearSSL src/ec/ec_p256_m62.c:1610 (commit 79c060e), loop 1:  *)
(*                                                                           *)
(*     z = 0;                                                                *)
(*     for (u = 0; u < klen; u++) { z |= k[u]; }                             *)
(*                                                                           *)
(* Not term-walled (z occurs once per iteration) and byte-loads via `lbu`,   *)
(* so it isolates the byte-memory plumbing from loop 2's mask accumulator.   *)
(*                                                                           *)
(* REAL clang 18.1.3 --target=riscv32 -march=rv32i -mabi=ilp32 -O2 output    *)
(* for `uint32_t loop1(const unsigned char *k, size_t klen)`:                *)
(*                                                                           *)
(*     li      a2, 0                                                         *)
(*     beqz    a1, .LBB0_3                                                   *)
(*     add     a1, a0, a1                                                    *)
(* .LBB0_2:                                                                  *)
(*     lbu     a3, 0(a0)      <-- the loop body verified below               *)
(*     addi    a0, a0, 1                                                     *)
(*     or      a2, a2, a3                                                    *)
(*     bne     a0, a1, .LBB0_2                                               *)
(* .LBB0_3:                                                                  *)
(*     mv      a0, a2                                                        *)
(*     ret                                                                   *)
(*                                                                           *)
(* Verified here is the LOOP (.LBB0_2), with the prologue's effects moved    *)
(* into the precondition: A0 = &k[0], A1 = &k[32] (the end pointer clang     *)
(* computes as a0+klen), A2 = 0.  The loop-exit test is a POINTER COMPARE on *)
(* two base-relative addresses, not a counter-vs-zero test -- clang's own    *)
(* choice, and exactly the driver (B) pointer-compare cost PLAN-check-       *)
(* scalar-full.md's Phase 1 (try_bvadd_cancel, since 2026-11-09 subsumed by *)
(* the linear decider lin_decide, PLAN-bv-arith-solver O6) closed.           *)
(* ------------------------------------------------------------------------ *)

(* -12 in 13-bit two's complement: the BNE sits at byte offset 12 and jumps
   back to offset 0 (branch immediates are relative to the branch's own
   address).  Same constant as Countdown.v's back_12_offset. *)
Definition loop1_back_offset : bv 13 := bv.of_N 8180.

Definition loop1_instrs : list AST :=
  [ LBU A3 A0 (bv.of_N 0)                   (* lbu  a3, 0(a0) *)
  ; ITYPE (bv.of_Z 1) A0 A0 RISCV_ADDI      (* addi a0, a0, 1 *)
  ; RTYPE A3 A2 A2 RISCV_OR                 (* or   a2, a2, a3 *)
  ; BNE A0 A1 loop1_back_offset             (* bne  a0, a1, .LBB0_2 *)
  ].

(* The 4 instructions occupy p+0..p+15, so k[] starts at p+16 -- contiguous
   right after the code, as every other example's data is.

   A0 = &k[0] = p+16 and A1 = &k[32] = p+48 are ADDRESSES: public, and
   base-relative, hence PVBaseOff (the _rel family).  A2 is the accumulator,
   pinned to 0 on entry; it becomes secret as soon as the first byte is OR'd
   in.  A3 receives the loaded byte, so it is private. *)
Definition loop1_reg_specs_rel : list reg_spec_rel :=
  [ (A0, Known (PVBaseOff 16))
  ; (A1, Known (PVBaseOff 48))
  ; (A2, Known (PVConst (bv.of_N 0)))
  ; (A3, Secret)
  ].

(* 8 byte-expanded word entries at offsets 16, 20, ..., 44 -- covering k[0..31]
   (the real P-256 klen).  The declaration unit stays a WORD (stride 4) even
   though the chunks handed to the executor are bytes -- that is what keeps
   the trusted layer (Noninterference.v's mem_spec) untouched. *)
Definition loop1_byte_specs_rel : list mem_spec_rel :=
  [ (16%N, Secret); (20%N, Secret)
  ; (24%N, Secret); (28%N, Secret)
  ; (32%N, Secret); (36%N, Secret)
  ; (40%N, Secret); (44%N, Secret)
  ].

(* Base bound 48: the last declared byte (k[31]) sits at offset 47, so the
   width-1 access bound needs unsigned p + 48 <= lenAddr.  Fuel 136 = 4*32+8
   (one demonic step per instruction per of the 32 trips, plus slack for the
   fall-through exit step) -- matches ZZByteLoop1Common.v's formula at n=32. *)
Definition loop1_cfg_contract_param : @CFGVerifierContract ["p" :: ty_xlenbits] :=
  gen_contract_rel_bytes loop1_reg_specs_rel [] loop1_byte_specs_rel
    loop1_instrs 48 136.

(* TRUSTED-SURFACE ANCHOR (AnnotInstr migration, PLAN-annotinstr.md).
   The end theorem states noninterferent_strong over `loop1_instrs` while the
   EndToEnd bridges now conclude over `strip instrs`.  This is what makes
   those the SAME statement, and it MUST close by `reflexivity` -- if it
   ever needs more, the migration has changed what is being proved and
   must stop.  An auditor checks one thing: that `strip` is a plain
   projection. *)
Lemma strip_id_loop1_instrs : strip loop1_instrs = loop1_instrs.
Proof. reflexivity. Qed.

Lemma valid_loop1_cfg_contract_param :
  cfg_vc loop1_cfg_contract_param (cfg_instrs loop1_cfg_contract_param).
Proof. solve_param_vc. Qed.
```

## case_study/RiscvPmp/CFGVer/Example/BearSSLCheckScalarLoop1Result.v (lines 1-91, all)

```coq
(******************************************************************************)
(* Copyright (c) 2020 Steven Keuchel, Dominique Devriese, Sander Huyghebaert  *)
(* All rights reserved.                                                       *)
(*                                                                            *)
(* Redistribution and use in source and binary forms, with or without         *)
(* modification, are permitted provided that the following conditions are     *)
(* met:                                                                       *)
(*                                                                            *)
(* 1. Redistributions of source code must retain the above copyright notice,  *)
(*    this list of conditions and this disclaimer.                            *)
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

(* ========================================================================= *)
(* Example/BearSSLCheckScalarLoop1Result.v — end-to-end noninterference for   *)
(* BearSSL P-256 `check_scalar` loop 1 (klen = 32, byte-granular memory).     *)
(*                                                                           *)
(* TRUSTED STATEMENT SURFACE — see Results.v for the rationale               *)
(* behind the Example/<Prog>Result.v split.  Deliberately separate from      *)
(* Example/BearSSLCheckScalarLoop1.v so the Adequacy->EndToEnd chain builds  *)
(* in parallel with the examples rather than ahead of all of them.          *)
(* ========================================================================= *)

From Katamaran Require Import
     RiscvPmp.CFGVer.Example.Prelude
     RiscvPmp.CFGVer.EndToEnd
     RiscvPmp.CFGVer.Example.BearSSLCheckScalarLoop1.

(* The first byte-granular (lbu) example proved end-to-end in the repo,
   universal in the base address, from the single symbolic-base VC
   valid_loop1_cfg_contract_param via the byte-granular base-relative bridge
   gen_contract_noninterferent_rel_bytes_simple.  Bound 48 = last declared
   byte's offset (47) + 1, rounded up to the base bound the contract states. *)
(* code: init_addr .. init_addr+15 (4 instructions); k follows. *)
Definition check_scalar_loop1_data : list region :=
  [ Bytes 32 Secret ].    (* k[0..31] at init_addr+16 *)
Definition check_scalar_loop1_regs (ia : N) : list reg_spec :=
  [ (A0, Known (bv.of_N (ia + 16)));            (* &k[0]  *)
    (A1, Known (bv.of_N (ia + 48)));            (* &k[32] *)
    (A2, Known (bv.of_N 0));                    (* accumulator *)
    (A3, Secret) ].
Lemma check_scalar_loop1_noninterferent_param (init_addr : N) :
  fits (init_addr + 4 * N.of_nat (length loop1_instrs)) check_scalar_loop1_data ->
  noninterferent_strong init_addr loop1_instrs
    (init_addr + 4 * N.of_nat (length loop1_instrs))
    (check_scalar_loop1_regs init_addr)
    (compile (init_addr + 4 * N.of_nat (length loop1_instrs)) check_scalar_loop1_data).
Proof.
  intros Hfit.
  apply (ni_of_cells (regs' := map (concretize_reg init_addr) loop1_reg_specs_rel)
                     (cs := map (concretize_mem init_addr) loop1_byte_specs_rel)).
  - apply compile_clear; lia.
  - apply compile_in_range; [lia | assumption].
  - reflexivity.
  - apply perm_of_eq. cbn. simpl. solve_cells_eq.
  - unfold fits, layout_size in Hfit. simpl in Hfit.
    eapply (gen_contract_noninterferent_rel_bytes_simple (bound := 48)).
    + apply Prelude.nodup_fixed; reflexivity.
    + intros [|[|[|[|[|[|[|[|i]]]]]]]] spec H; cbn in H;
        try (inversion H; subst; cbn; lia); try discriminate.
    + simpl. lia.
    + simpl. lia.
    + solve_valid valid_loop1_cfg_contract_param.
Qed.

(* SANITY CHECK (PLAN-spec-layer D20): the universal theorem at the
   default load address init_addr = 0 -- its premise is satisfiable there. *)
Lemma check_scalar_loop1_noninterferent :
  noninterferent_strong init_addr loop1_instrs
    (init_addr + 4 * N.of_nat (length loop1_instrs))
    (check_scalar_loop1_regs init_addr)
    (compile (init_addr + 4 * N.of_nat (length loop1_instrs)) check_scalar_loop1_data).
Proof.
  apply check_scalar_loop1_noninterferent_param.
  unfold fits; vm_compute; reflexivity.
Qed.
```
