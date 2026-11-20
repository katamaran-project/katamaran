# Older contract-generator family removed by PLAN-cleanup Phase 4 step 4 (2026-11-19)

OLDER family: `gen_contract` / `gen_contract_u` / `gen_contract_param` / `gen_contract_rel_classed` / `gen_contract_rel_bytes` (GenContract.v) and the bridges `gen_contract_noninterferent_*`, the memory intro lemmas, `gen_implpre_mem*` and `cfg_instrs_endToEnd_with_memory` (EndToEnd.v). Every example now uses `gen_prog_contract` (GenSegment.v) and `gen_prog_noninterferent` (GenProg.v). Found by `tools/reach.py EndToEnd.v GenContract.v TablesRel.v SpecLists.v Adequacy.v` at `a7c4701b`.

GenContract.v was DELETED; its five still-used declarations (`gen_reg_asn`, `gen_pre`, `param_val`, `reg_spec_rel`, `mem_spec_rel`) moved to GenSegment.v section 1. The whole file is below for completeness. Source ranges are at commit `a7c4701b` (also recoverable from git history).

## case_study/RiscvPmp/CFGVer/GenContract.v (lines 1-838, all)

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


(* ========================================================================= *)
(* GenContract.v — the contract GENERATOR.                                   *)
(*                                                                           *)
(* Builds CFGVerifierContracts from reg_spec / mem_cell lists           *)
(* (gen_contract), their constant-value parametric-base variant              *)
(* (gen_contract_param), and the base-RELATIVE variant (gen_contract_rel     *)
(* over param_val / reg_spec_rel / mem_spec_rel), plus the concretize maps   *)
(* that send _rel specs to ordinary specs at a concrete base.  Pure          *)
(* assertion-level machinery: nothing here is part of the trusted            *)
(* end-to-end statements.                                                    *)
(* ========================================================================= *)

From Coq Require Import
     ZArith.ZArith
     Lists.List
     micromega.Lia
     Strings.String.
From Katamaran Require Import
     Notations
     Bitvector
     Semantics
     RiscvPmp.CFGVer.Spec
     RiscvPmp.Machine
     RiscvPmp.Sig.
From stdpp Require Import gmap.
From Katamaran Require Import
     RiscvPmp.CFGVer.Verifier
     RiscvPmp.CFGVer.Noninterference
     RiscvPmp.CFGVer.SpecLists
     RiscvPmp.CFGVer.Tables
     RiscvPmp.CFGVer.Contracts.

From iris.proofmode Require string_ident tactics.

Import RiscvPmpProgram.

Set Implicit Arguments.
Import ctx.resolution.
Import ctx.notations.
Import bv.notations.
Import env.notations.
Import ListNotations.

Import RiscvPmpCFGVerifExecutor.
Import Assembly.
Import RiscvPmp.Sig.
Import iris.proofmode.tactics.
Import asn.notations.

    (* ------------------------------------------------------------------ *)
    (* Contract generator                                                   *)
    (*                                                                      *)
    (* reg_spec (Noninterference.v): (register, val_spec)                 *)
    (*   Known v → register holds concrete value v                         *)
    (*   Public  → register holds an existential, secLeak'd (SyncVal)      *)
    (*   Secret  → register holds an existential                           *)
    (*                                                                      *)
    (* mem_cell (Noninterference.v): (address, val_spec) -- one word of a  *)
    (*   mem_layout's cells, same three cases as a register.               *)
    (* ------------------------------------------------------------------ *)

    Definition gen_reg_asn {Σ} (s : reg_spec) : Assertion Σ :=
      let '(r, sp) := s in
      match sp with
      | Known v => r ↦ᵣ term_val ty_xlenbits v
      | Public  => asn.exist "v" ty_xlenbits (r ↦ᵣ term_var "v" ∗ secLeakvar "v")
      | Secret  => asn.exist "v" ty_xlenbits (r ↦ᵣ term_var "v")
      end.

    Definition gen_pre {Σ} (specs : list reg_spec) : Assertion Σ :=
      List.fold_right (fun s acc => gen_reg_asn s ∗ acc) ⊤ specs.

    Definition gen_mem_asn {Σ} (s : mem_cell) : Assertion Σ :=
      let '(a, sp) := s in
      match sp with
      | Known v => term_val ty_xlenbits (bv.of_N a) ↦ₘ term_val ty_xlenbits v
      | Public  =>
        asn.exist "mv" ty_xlenbits
          (term_val ty_xlenbits (bv.of_N a) ↦ₘ term_var "mv" ∗ secLeakvar "mv")
      | Secret  =>
        asn.exist "mv" ty_xlenbits (term_val ty_xlenbits (bv.of_N a) ↦ₘ term_var "mv")
      end.

    Definition gen_mem_pre {Σ} (specs : list mem_cell) : Assertion Σ :=
      List.fold_right (fun s acc => gen_mem_asn s ∗ acc) ⊤ specs.

    (* ------------------------------------------------------------------ *)
    (* BYTE-GRANULAR data cells (PLAN-byte-memory.md).                     *)
    (*                                                                      *)
    (* A `lbu`/`sb` program consumes `ptstomem 1` chunks, but the width is  *)
    (* part of the predicate INDEX (Sig.v:365), so a resident `ptstomem 4`  *)
    (* chunk cannot discharge a consume of `ptstomem 1` -- the symbolic     *)
    (* chunk matcher has no split rule.  The builders below hand out FOUR   *)
    (* one-byte chunks per spec entry instead of one word chunk.            *)
    (*                                                                      *)
    (* The DECLARATION UNIT STAYS A WORD: a byte-expanded entry still       *)
    (* describes the 4 bytes at a word-aligned address, so stride stays 4   *)
    (* and the trusted statement layer (mem_cell, gen_init_mem,        *)
    (* gen_public_addrs, declare_*, HDataAddrs) is untouched.  Only the     *)
    (* chunk count changes (1 -> 4 per entry).                              *)
    (*                                                                      *)
    (* BYTE ORDER is little-endian, lowest address first, and all three of  *)
    (* these must agree:                                                    *)
    (*   get_word         (Noninterference.v:139) = app b(a) (app b(a+1) ...) *)
    (*   interp_ptstomem  (IrisInstance.v:206)    peels bv.appView byte _,   *)
    (*                                            putting the LOW part at addr *)
    (*   word_byte j      (below)                 = vector_subrange (8*j) 8   *)
    (* and `bv.app xs ys` places `xs` in the LOW bits (Bitvector.v:443,535), *)
    (* while `vector_subrange s l = drop s (take (s+l) _)` (Bitvector.v:1001) *)
    (* -- so j = 0 is the byte at the LOWEST address.  Get this wrong and the *)
    (* Iris wiring in EndToEnd.v will not close.                             *)
    (* ------------------------------------------------------------------ *)

    (* Byte j of a 32-bit VALUE, j = 0 being the byte at the lowest address.
       The four offsets are spelled out as LITERALS rather than computed as
       8*j: vector_subrange's size side-condition is an IsTrue whose Hint
       Extern only fires once the boolean is convertible to `true`
       (Prelude.v:296), which a symbolic j never is. *)
    Definition word_byte (j : nat) (v : Val ty_xlenbits) : Val (ty_bytes 1) :=
      match j with
      | 0   => bv.vector_subrange 0 8 v
      | 1   => bv.vector_subrange 8 8 v
      | 2   => bv.vector_subrange 16 8 v
      | _   => bv.vector_subrange 24 8 v
      end.

    (* BYTE-ORDER REGRESSION ANCHOR.  These pin the convention down by
       computation, because a silent flip here would not surface until the
       Iris wiring in EndToEnd.v (PLAN-byte-memory.md §5.3) failed to close,
       far from the cause.  0xAABBCCDD: byte 0 is the LOW byte 0xDD, and it is
       the one at the LOWEST address -- because get_word
       (Noninterference.v:139) puts `ram a` FIRST in the bv.app nest and
       bv.app's first argument is the low half (Bitvector.v:443,535). *)
    Goal word_byte 0 (bv.of_N 0xAABBCCDD) = bv.of_N 0xDD. vm_compute. reflexivity. Qed.
    Goal word_byte 1 (bv.of_N 0xAABBCCDD) = bv.of_N 0xCC. vm_compute. reflexivity. Qed.
    Goal word_byte 2 (bv.of_N 0xAABBCCDD) = bv.of_N 0xBB. vm_compute. reflexivity. Qed.
    Goal word_byte 3 (bv.of_N 0xAABBCCDD) = bv.of_N 0xAA. vm_compute. reflexivity. Qed.
    (* ... and that they reassemble in ADDRESS order under bv.app, i.e. in
       exactly the shape get_word produces. *)
    Goal bv.app (@bv.of_N 8 0xDD) (bv.app (@bv.of_N 8 0xCC)
           (bv.app (@bv.of_N 8 0xBB) (bv.app (@bv.of_N 8 0xAA) bv.nil)))
         = @bv.of_N 32 0xAABBCCDD.
    Proof. vm_compute. reflexivity. Qed.

    (* Byte j of a 32-bit TERM, same convention and same literal-offset
       reason.  Used for PVBaseOff, where the word is symbolic (p + k) and
       cannot be split at definition time. *)
    Definition term_word_byte {Σ} (j : nat) (t : Term Σ ty_xlenbits)
        : Term Σ (ty_bytes 1) :=
      match j with
      | 0   => term_unop (uop.vector_subrange 0 8) t
      | 1   => term_unop (uop.vector_subrange 8 8) t
      | 2   => term_unop (uop.vector_subrange 16 8) t
      | _   => term_unop (uop.vector_subrange 24 8) t
      end.

    (* The four one-byte chunks of a word, given a function from byte offset to
       the chunk's ADDRESS TERM and the four byte terms.
       Written with chunk_user directly rather than a notation: the
       width-parameterised `↦ₘ[ bytes ]` is Local to Spec.v:229, and the
       ambient `↦ₘ` (Contracts.v:461) is hardcoded to bytes_per_word -- using
       it here would silently reintroduce a word-width chunk.

       `addr_of` is a FUNCTION rather than a base term plus an added offset so
       each caller can emit the address in the executor's CANONICAL form:
       `term_val <literal>` at a concrete base, `p + <literal>` at a symbolic
       one.  Building `(p + k) + j` instead would leave a nested bvadd that
       the load's computed address (`p + (k+j)` after peval folding) need not
       match, and only the j = 0 chunk -- where the offset folds away -- would
       ever be consumable. *)
    Definition byte_chunks {Σ} (addr_of : N -> Term Σ ty_xlenbits)
        (b0 b1 b2 b3 : Term Σ (ty_bytes 1)) : Assertion Σ :=
      asn.chunk (chunk_user (@ptstomem 1) [addr_of 0%N; b0]) ∗
      asn.chunk (chunk_user (@ptstomem 1) [addr_of 1%N; b1]) ∗
      asn.chunk (chunk_user (@ptstomem 1) [addr_of 2%N; b2]) ∗
      asn.chunk (chunk_user (@ptstomem 1) [addr_of 3%N; b3]).

    (* Concrete-base byte address: a single literal, folded at definition time. *)
    Definition byte_addr_val {Σ} (a : Val ty_xlenbits) (j : N)
        : Term Σ ty_xlenbits :=
      term_val ty_xlenbits (bv.add a (bv.of_N j)).

    (* Byte-expanded reading of ONE mem_cell (concrete-base family). *)
    Definition gen_mem_asn_bytes {Σ} (s : mem_cell) : Assertion Σ :=
      let '(n, sp) := s in
      let a : Val ty_xlenbits := bv.of_N n in
      match sp with
      | Known v =>
          (* pinned: split the literal word into four literal bytes *)
          byte_chunks (byte_addr_val a)
            (term_val (ty_bytes 1) (word_byte 0 v))
            (term_val (ty_bytes 1) (word_byte 1 v))
            (term_val (ty_bytes 1) (word_byte 2 v))
            (term_val (ty_bytes 1) (word_byte 3 v))
      | Public | Secret =>
          (* existential: ONE word variable, each chunk a byte projection of it.
             Equally general (word <-> its four bytes is a bijection) but it
             costs ONE logic variable per entry instead of four.  MEASURED: at
             N = 32, four-independent-byte-variables costs +43% vm_compute and
             +56% Qed, and turns a VC doubling-slope of 1.02 into 1.39 --
             |Σ| feeds the Sub/Valuation transported at every world extension,
             so variable count is a first-order cost, not a rounding error.
             An earlier version of this used four bare byte variables on the
             theory that bare variables are the smallest terms the executor can
             carry; that optimises chunk-value size while inflating Σ, and Σ is
             what gets transported.  See PLAN-byte-memory.md §10.
             Bonus: `secLeakvar` on the WORD is exactly what the Iris side
             offers for a public entry (interp_mem_with_public_memory hands out
             a SyncVal word), removing §7's public-existential caveat. *)
          asn.exist "mw" ty_xlenbits
            (byte_chunks (byte_addr_val a)
               (term_word_byte 0 (term_var "mw"))
               (term_word_byte 1 (term_var "mw"))
               (term_word_byte 2 (term_var "mw"))
               (term_word_byte 3 (term_var "mw"))
             ∗ (match sp with Public => secLeakvar "mw" | _ => ⊤ end))
      end.

    Definition gen_mem_pre_bytes {Σ} (specs : list mem_cell) : Assertion Σ :=
      List.fold_right (fun s acc => gen_mem_asn_bytes s ∗ acc) ⊤ specs.

    (* THE EXIT IS THE FALL-THROUGH, `base + 4·|instrs|`, for every generator
       in this file (PLAN-exit-targets.md, decision D7).  There used to be an
       `extra_exit_offs : list N` for exits elsewhere and an `ec` exit
       condition; both are gone, because a contract has exactly one exit and
       every whole program exits by falling off its end (jump_if_zero got a
       join-point NOP for exactly this, D4).  A program that must exit
       elsewhere is a SEGMENT: use gen_seg_contract, which takes its target. *)
    Definition gen_contract
        (init_addr : N)
        (reg_specs : list reg_spec)
        (mem_specs : list mem_cell)
        (instrs : list AST)
        (fl : nat)
        : CFGVerifierContract :=
      @MkCFGVerifierContract [ctx]
        (term_val ty_xlenbits (bv.of_N init_addr))
        (exit_of_off (term_val ty_xlenbits (bv.of_N init_addr))
           (4 * N.of_nat (length instrs)))
        (asn_init_pc (bv.of_N init_addr) ∗ gen_pre reg_specs ∗ gen_mem_pre mem_specs)
        instrs fl asn_no_post.

    (* ================================================================ *)
    (* PARAMETRIC-BASE SUPPORT — READING GUIDE (Examples.v side).        *)
    (*                                                                    *)
    (* Goal: prove noninterference for a program loaded at an ARBITRARY   *)
    (* base address, from ONE symbolic-base VC (proved once), rather than *)
    (* re-running vm_compute per concrete base.                           *)
    (*                                                                    *)
    (* Two facts make it work:                                            *)
    (*  - The symbolic VC (Valid_CFG_VC, ~line 350) runs the TERM-TABLE   *)
    (*    executor (Verifier.scfg_verification_condition) over       *)
    (*    `table_of_list p 0 i`, so the base placement term `p` may be a  *)
    (*    genuine VARIABLE.  The base must be `term_var "p"`, NOT          *)
    (*    `term_val (bv.of_N n)`: the latter makes vm_compute DIVERGE      *)
    (*    (bv.of_N of a symbolic N at width 32 does not reduce).           *)
    (*  - The end-to-end/memory side is tied to the term table by         *)
    (*    FAITHFULNESS at the concrete valuation ι = [p ↦ of_N init_addr]. *)
    (*                                                                    *)
    (* Read in this order:                                                *)
    (*   • exit_of_off / asn_pc_eq (above, ~176/619) — build the exit     *)
    (*     term `p ⊕ 4·len` and the entry-pc assertion `pc = p`.          *)
    (*   • itable_faith_of_list / exit_faith_of_off (~230/265) —          *)
    (*     discharge the Verifier.v faithfulness guards at ι.             *)
    (*   • gen_contract_param (just below) — parametric contract for       *)
    (*     CONSTANT-valued specs (base bound added to the precondition).  *)
    (*   • param_val / reg_spec_rel / mem_spec_rel + gen_*_asn_rel        *)
    (*     (Stage 2 section below) — base-RELATIVE specs (PVBaseOff k = p+k),*)
    (*     needed for cmovznz4's data pointers p+116/132/148.             *)
    (*   • gen_contract_rel — the contract built from _rel specs.          *)
    (*   • concretize_reg/_mem + gen_pre_rel_concretize /                 *)
    (*     gen_mem_pre_rel_concretize (outside the section, ~line 3333) — *)
    (*     THE KEY TRICK: interpreting the symbolic _rel precondition at   *)
    (*     ι equals interpreting gen_pre/gen_mem_pre of the specs          *)
    (*     concretized at init_addr, so we REUSE gen_implpre unchanged     *)
    (*     instead of re-proving a 130-line Iris induction.               *)
    (*   • gen_contract_noninterferent_rel — the base-relative bridge.     *)
    (*   • cmovznz4_noninterferent_param — the headline; the base-0 and    *)
    (*     base-256 concrete lemmas are corollaries of it.                *)
    (* NOTE (axiom hygiene): the concretize lemmas avoid                  *)
    (* functional_extensionality (an axiom here) — see their proofs.      *)
    (* ================================================================ *)

    (* gen_contract_param is defined further down, after the base-relative
       builders it now delegates to (PLAN-unify-generators.md stage 1). *)

    (* ------------------------------------------------------------------ *)
    (* Stage 2: base-RELATIVE parametric-value specs.  Unlike reg_spec /   *)
    (* mem_cell (constant Val), the register init value and memory     *)
    (* address here may depend on the symbolic base p (PVBaseOff k = p+k).  *)
    (* This is what cmovznz4 needs — data pointers p+116/132/148 and data   *)
    (* words at p+116..p+160 — and cannot be expressed with gen_contract_   *)
    (* param's constant term_val values (of_N (init_addr+k) would also make *)
    (* vm_compute diverge).  A concretize map (below, outside the section)  *)
    (* sends these to ordinary reg_spec/mem_cell at ι=[p↦of_N ia], so  *)
    (* the noninterference bridge reuses gen_implpre / gen_implpre_mem.     *)
    (* The KNOWN value of a base-relative spec (PLAN-spec-layer D10): a
       val_spec over param_val, so Secret/Public are the existential cases
       and Known carries one of these. *)
    Inductive param_val : Type :=
    | PVConst (v : Val ty_xlenbits)    (* base-independent constant *)
    | PVBaseOff (k : N).               (* base p + k *)

    Definition reg_spec_rel : Type := gpr * val_spec param_val.
    Definition mem_spec_rel : Type := N * val_spec param_val.   (* address = p + k *)

    (* A constant-value register spec is exactly the base-INDEPENDENT special
       case of a base-relative one: an absent value is the existential class, a
       present one a base-independent constant.  Nothing maps to PVBaseOff, which
       is the whole point -- reg_spec cannot express a base-dependent value.
       This is what lets gen_contract_param delegate to gen_contract_rel_classed
       (PLAN-unify-generators.md stage 1); it is a bijection onto the
       PVBaseOff-free subset, inverted by concretize_reg at any base
       (concretize_reg_to_rel below). *)
    Definition reg_spec_to_rel (s : reg_spec) : reg_spec_rel :=
      let '(r, sp) := s in (r, val_spec_map PVConst sp).

    Definition gen_reg_asn_rel (s : reg_spec_rel)
        : Assertion (["p"∷ty_xlenbits] ▻ "a"∷ty_xlenbits) :=
      let '(r, sp) := s in
      match sp with
      | Public => asn.exist "v" ty_xlenbits (r ↦ᵣ term_var "v" ∗ secLeakvar "v")
      | Secret => asn.exist "v" ty_xlenbits (r ↦ᵣ term_var "v")
      | Known (PVConst v) => r ↦ᵣ term_val ty_xlenbits v
      | Known (PVBaseOff k) =>
          r ↦ᵣ term_binop bop.bvadd (term_var "p") (term_val ty_xlenbits (bv.of_N k))
      end.

    Definition gen_pre_rel (specs : list reg_spec_rel)
        : Assertion (["p"∷ty_xlenbits] ▻ "a"∷ty_xlenbits) :=
      List.fold_right (fun s acc => gen_reg_asn_rel s ∗ acc) ⊤ specs.

    Definition gen_mem_asn_rel (s : mem_spec_rel)
        : Assertion (["p"∷ty_xlenbits] ▻ "a"∷ty_xlenbits) :=
      let '(k, sp) := s in
      let addr := term_binop bop.bvadd (term_var "p") (term_val ty_xlenbits (bv.of_N k)) in
      match sp with
      | Public =>
          asn.exist "mv" ty_xlenbits
            (term_binop bop.bvadd (term_var "p") (term_val ty_xlenbits (bv.of_N k)) ↦ₘ term_var "mv" ∗ secLeakvar "mv")
      | Secret =>
          asn.exist "mv" ty_xlenbits
            (term_binop bop.bvadd (term_var "p") (term_val ty_xlenbits (bv.of_N k)) ↦ₘ term_var "mv")
      | Known (PVConst v) => addr ↦ₘ term_val ty_xlenbits v
      | Known (PVBaseOff k2) =>
          addr ↦ₘ term_binop bop.bvadd (term_var "p") (term_val ty_xlenbits (bv.of_N k2))
      end.

    Definition gen_mem_pre_rel (specs : list mem_spec_rel)
        : Assertion (["p"∷ty_xlenbits] ▻ "a"∷ty_xlenbits) :=
      List.fold_right (fun s acc => gen_mem_asn_rel s ∗ acc) ⊤ specs.

    (* ------------------------------------------------------------------ *)
    (* ONE EXISTENTIAL PER PUBLICNESS CLASS (2026-08-18).                   *)
    (*                                                                      *)
    (* gen_mem_pre_rel emits one `asn.exist` per Secret/Public entry, so |Sigma|  *)
    (* grows with the declared cell count.  That is the dominant cost       *)
    (* driver: measured QUADRATIC in |Sigma| and ~30-46x more expensive per *)
    (* unit than a chunk, against a chunk axis that is exactly linear       *)
    (* (diagnostics/check-scalar-combined-cost-drivers.md §6.6,             *)
    (* key-schedule-loop2-cost-drivers.md final sections).                  *)
    (*                                                                      *)
    (* This builder emits ONE existential per publicness class instead: an  *)
    (* N-cell class becomes a single `bv (xlenbits * N)` variable whose      *)
    (* cells are successive `bvtake`/`bvdrop` slices.  EQUIVALENT, not       *)
    (* weaker -- N independent words are in bijection with one N-word       *)
    (* vector -- so unlike PVConst-pinning it costs nothing in generality.  *)
    (* Measured 3.49x at N=32 on key_schedule_loop's shape, within 0.16% of *)
    (* the (weaker) shared-variable arm.                                    *)
    (*                                                                      *)
    (* Same trick gen_mem_asn_bytes already uses for the four bytes of one  *)
    (* word (PLAN-byte-memory.md §10 driver (C)), one level up.             *)
    (*                                                                      *)
    (* WHY THE WIDTH IS COMPUTED FROM THE LIST: uop.vector_subrange carries *)
    (* an implicit `IsTrue (s + l <=? n)` that Prelude.v:297's Hint Extern   *)
    (* discharges only for LITERAL offsets, so a fold over a runtime list    *)
    (* cannot use it.  uop.bvtake/bvdrop have NO side condition -- they are *)
    (* typed on `m + n` -- and `mem_class_width (cons s r)` is              *)
    (* DEFINITIONALLY `xlenbits + mem_class_width r`, so the slices          *)
    (* typecheck with zero proof obligations.                               *)
    (* ------------------------------------------------------------------ *)
    (* Generic in the KEY type so ONE cells builder -- and hence ONE ImplPre
       induction -- serves both the base-relative family (keys are offsets `k`,
       addresses `p + k`) and the concrete family (keys are literal addresses).
       Indexing the width by the KEY LIST rather than by a list of address
       TERMS is deliberate: `length (map f specs) = length specs` is only
       propositional, so a term-list index does not typecheck against a width
       computed from the spec list. *)
    Fixpoint mem_class_width {K} (ks : list K) : nat :=
      match ks with
      | nil      => 0
      | cons _ r => xlenbits + mem_class_width r
      end.

    (* Cells of ONE class, peeling xlenbits bits off the class variable per
       entry.  `addr_of` is a function for the same reason byte_chunks takes
       one: the caller's Σ differs inside the asn.exist binder. *)
    Fixpoint gen_mem_cells_class {Σ} {K} (ks : list K)
        (addr_of : K -> Term Σ ty_xlenbits)
        (mw : Term Σ (ty.bvec (mem_class_width ks))) : Assertion Σ :=
      match ks return Term Σ (ty.bvec (mem_class_width ks)) -> Assertion Σ with
      | nil      => fun _ => ⊤
      | cons k r => fun mw =>
          (addr_of k ↦ₘ term_unop (uop.bvtake xlenbits) mw)
          ∗ gen_mem_cells_class r addr_of (term_unop (uop.bvdrop xlenbits) mw)
      end mw.

    (* Classification, on both spec forms.  concretize_mem keeps Secret and
       Public as they are (val_spec_map), so these two agree under it --
       which is what lets the classed concretize lemma commute the filters
       with the map. *)
    Definition mem_spec_is_exist (s : mem_spec_rel) : bool :=
      let '(_, sp) := s in match sp with Known _ => false | _ => true end.
    Definition mem_spec_is_pub (s : mem_spec_rel) : bool :=
      let '(_, sp) := s in match sp with Public => true | _ => false end.
    (* The mem_cell classifiers are for the ImplPre bridge, which has to
       partition the CONCRETE resource list by the same classes; nothing in the
       symbolic precondition uses them. *)
    Definition mem_full_is_exist (s : mem_cell) : bool :=
      let '(_, sp) := s in match sp with Known _ => false | _ => true end.
    Definition mem_full_is_pub (s : mem_cell) : bool :=
      let '(_, sp) := s in match sp with Public => true | _ => false end.

    Definition mem_rel_keys (specs : list mem_spec_rel) : list N :=
      List.map (fun s => let '(k, _) := s in k) specs.

    (* Empty classes emit NOTHING -- an `asn.exist` of width 0 would cost a
       logic variable for no cells, which is exactly what this builder exists
       to avoid.  The classes are separate definitions rather than one
       parameterized by a name because `secLeakvar` needs a literal. *)
    (* Stated at the KEYS level, with a thin specs-level wrapper below.  This
       split is not cosmetic: the ImplPre bridge must `destruct` the key list to
       handle the empty class, and `destruct (mem_rel_keys specs)` fails with
       "Conclusion depends on the bodies of ..." because the existential's type
       mentions `mem_class_width (mem_rel_keys specs)`.  With the keys as a
       plain variable the destruct is trivial. *)
    Definition gen_mem_pub_class_ks (ks : list N)
        : Assertion (["p"∷ty_xlenbits] ▻ "a"∷ty_xlenbits) :=
      match ks with
      | nil => ⊤
      | _   =>
          asn.exist "mwpub" (ty.bvec (mem_class_width ks))
            (gen_mem_cells_class ks
               (fun k => term_binop bop.bvadd (term_var "p")
                           (term_val ty_xlenbits (bv.of_N k)))
               (term_var "mwpub")
             ∗ secLeakvar "mwpub")
      end.

    Definition gen_mem_priv_class_ks (ks : list N)
        : Assertion (["p"∷ty_xlenbits] ▻ "a"∷ty_xlenbits) :=
      match ks with
      | nil => ⊤
      | _   =>
          asn.exist "mwpriv" (ty.bvec (mem_class_width ks))
            (gen_mem_cells_class ks
               (fun k => term_binop bop.bvadd (term_var "p")
                           (term_val ty_xlenbits (bv.of_N k)))
               (term_var "mwpriv"))
      end.

    Definition gen_mem_pub_class_rel (specs : list mem_spec_rel)
        : Assertion (["p"∷ty_xlenbits] ▻ "a"∷ty_xlenbits) :=
      gen_mem_pub_class_ks (mem_rel_keys specs).

    Definition gen_mem_priv_class_rel (specs : list mem_spec_rel)
        : Assertion (["p"∷ty_xlenbits] ▻ "a"∷ty_xlenbits) :=
      gen_mem_priv_class_ks (mem_rel_keys specs).

    (* PVConst / PVBaseOff entries mint no variable already, so they keep
       gen_mem_asn_rel's treatment verbatim and only Secret/Public entries are
       grouped.  NOTE the resulting HEAP ORDER differs from gen_mem_pre_rel's
       (pinned entries first, then public, then private) -- sound, since ∗ is
       commutative, but it can move consume-scan positions and hence residual
       shapes, which matters when migrating an existing example. *)
    Definition gen_mem_pre_rel_classed (specs : list mem_spec_rel)
        : Assertion (["p"∷ty_xlenbits] ▻ "a"∷ty_xlenbits) :=
      gen_mem_pre_rel (List.filter (fun s => negb (mem_spec_is_exist s)) specs)
      ∗ gen_mem_pub_class_rel
          (List.filter (fun s => andb (mem_spec_is_exist s) (mem_spec_is_pub s)) specs)
      ∗ gen_mem_priv_class_rel
          (List.filter (fun s => andb (mem_spec_is_exist s) (negb (mem_spec_is_pub s))) specs).

    (* NO concrete (mem_cell) counterpart is defined, deliberately.  The
       obvious architecture -- mirror gen_mem_pre_rel_concretize, i.e. rewrite
       the rel assertion into a concrete classed one and then bridge -- does
       NOT typecheck: the two sides' existential widths are
       `mem_class_width (mem_rel_keys L)` and
       `mem_class_width (mem_full_keys (map (concretize_mem ia) L))`, which are
       equal only PROPOSITIONALLY (both are xlenbits * length L, but `length
       (map f L) = length L` is not definitional), so stating the bridge as an
       assertion equality would need a dependent transport across a type index
       -- the width-index trap in core-executor-internals §6.
       The ImplPre bridge therefore attacks `gen_mem_pre_rel_classed` DIRECTLY,
       keeping one width index throughout and handling the `p + of_N k` vs
       literal-address mismatch inside the induction with bv.of_N_add. *)

    (* Base-relative byte address, in the canonical `p + <literal>` form: the
       offset k+j is folded into ONE literal rather than left as (p+k)+j.
       `pterm` is passed in rather than written as term_var "p" here because the
       caller's Σ differs between the outer level and the inside of the four
       asn.exist binders below. *)
    Definition byte_addr_rel {Σ} (pterm : Term Σ ty_xlenbits) (k : N) (j : N)
        : Term Σ ty_xlenbits :=
      term_binop bop.bvadd pterm (term_val ty_xlenbits (bv.of_N (k + j))).

    (* Byte-expanded reading of ONE mem_spec_rel (base-relative family).
       Same contract as gen_mem_asn_rel -- address p+k, declaration unit a
       word -- but hands out four ptstomem 1 chunks at p+k .. p+k+3.
       See the byte-order note at gen_mem_asn_bytes above. *)
    Definition gen_mem_asn_rel_bytes (s : mem_spec_rel)
        : Assertion (["p"∷ty_xlenbits] ▻ "a"∷ty_xlenbits) :=
      let '(k, sp) := s in
      match sp with
      | Known (PVConst v) =>
          byte_chunks (byte_addr_rel (term_var "p") k)
            (term_val (ty_bytes 1) (word_byte 0 v))
            (term_val (ty_bytes 1) (word_byte 1 v))
            (term_val (ty_bytes 1) (word_byte 2 v))
            (term_val (ty_bytes 1) (word_byte 3 v))
      | Known (PVBaseOff k2) =>
          (* UNTESTED path: the stored word is the symbolic address p+k2, so
             its bytes stay symbolic subranges.  check_scalar does not need
             this (its arrays are Secret/Public/PVConst); kept only for uniformity.
             A wrong reading here can never be unsound -- it can only make the
             VC or the ImplPre unprovable. *)
          let w := term_binop bop.bvadd (term_var "p") (term_val ty_xlenbits (bv.of_N k2)) in
          byte_chunks (byte_addr_rel (term_var "p") k)
            (term_word_byte 0 w) (term_word_byte 1 w)
            (term_word_byte 2 w) (term_word_byte 3 w)
      | Public | Secret =>
          (* ONE word variable per entry, not four byte ones — see the measured
             justification at gen_mem_asn_bytes above. *)
          asn.exist "mw" ty_xlenbits
            (byte_chunks (byte_addr_rel (term_var "p") k)
               (term_word_byte 0 (term_var "mw"))
               (term_word_byte 1 (term_var "mw"))
               (term_word_byte 2 (term_var "mw"))
               (term_word_byte 3 (term_var "mw"))
             ∗ (match sp with Public => secLeakvar "mw" | _ => ⊤ end))
      end.

    Definition gen_mem_pre_rel_bytes (specs : list mem_spec_rel)
        : Assertion (["p"∷ty_xlenbits] ▻ "a"∷ty_xlenbits) :=
      List.fold_right (fun s acc => gen_mem_asn_rel_bytes s ∗ acc) ⊤ specs.

    (* ================================================================== *)
    (* BYTE-GRANULAR CLASSED BLOCK (PLAN-unify-generators.md stage 2).      *)
    (*                                                                     *)
    (* The byte twin of gen_mem_cells_class: ONE grouped variable per        *)
    (* publicness class -- so |Sigma| stops growing with the declared cell   *)
    (* count, which is the dominant VC cost driver -- but each cell's word   *)
    (* is additionally sliced into its four bytes, giving four ptstomem 1    *)
    (* chunks at k..k+3 instead of one ptstomem 4 at k.                      *)
    (*                                                                     *)
    (* This is NOT new slicing machinery: it stacks the two slicings that    *)
    (* already exist.  bvtake/bvdrop peel a cell word off the group exactly  *)
    (* as gen_mem_cells_class does, then term_word_byte peels the bytes off  *)
    (* that cell exactly as gen_mem_asn_rel_bytes does.  So the chunk        *)
    (* inventory is identical to gen_mem_pre_rel_bytes' and only the         *)
    (* variable count changes -- 1 per class instead of 1 per entry.         *)
    (*                                                                     *)
    (* Byte order is term_word_byte's: j = 0 is the byte at the LOWEST       *)
    (* address.  The regression anchors at word_byte pin that convention by  *)
    (* computation; getting it wrong surfaces only much later, as an Iris    *)
    (* wiring failure in EndToEnd.v.                                        *)
    (* ================================================================== *)
    Fixpoint gen_mem_cells_class_bytes {Σ} {K} (ks : list K)
        (addr_of : K -> N -> Term Σ ty_xlenbits)
        (mw : Term Σ (ty.bvec (mem_class_width ks))) : Assertion Σ :=
      match ks return Term Σ (ty.bvec (mem_class_width ks)) -> Assertion Σ with
      | nil      => fun _ => ⊤
      | cons k r => fun mw =>
          byte_chunks (addr_of k)
            (term_word_byte 0 (term_unop (uop.bvtake xlenbits) mw))
            (term_word_byte 1 (term_unop (uop.bvtake xlenbits) mw))
            (term_word_byte 2 (term_unop (uop.bvtake xlenbits) mw))
            (term_word_byte 3 (term_unop (uop.bvtake xlenbits) mw))
          ∗ gen_mem_cells_class_bytes r addr_of
              (term_unop (uop.bvdrop xlenbits) mw)
      end mw.

    (* Distinct binder names from the word classes' "mwpub"/"mwpriv": a contract
       may carry BOTH a word block and a byte block, and distinguishable names
       keep a VC dump readable.  Empty classes emit nothing, for the same reason
       as in the word case -- a width-0 asn.exist would cost a logic variable for
       no cells, which is the whole point of classing. *)
    Definition gen_mem_pub_class_ks_bytes (ks : list N)
        : Assertion (["p"∷ty_xlenbits] ▻ "a"∷ty_xlenbits) :=
      match ks with
      | nil => ⊤
      | _   =>
          asn.exist "mwpubb" (ty.bvec (mem_class_width ks))
            (gen_mem_cells_class_bytes ks
               (fun k j => byte_addr_rel (term_var "p") k j)
               (term_var "mwpubb")
             ∗ secLeakvar "mwpubb")
      end.

    Definition gen_mem_priv_class_ks_bytes (ks : list N)
        : Assertion (["p"∷ty_xlenbits] ▻ "a"∷ty_xlenbits) :=
      match ks with
      | nil => ⊤
      | _   =>
          asn.exist "mwprivb" (ty.bvec (mem_class_width ks))
            (gen_mem_cells_class_bytes ks
               (fun k j => byte_addr_rel (term_var "p") k j)
               (term_var "mwprivb"))
      end.

    (* Same three-way partition as gen_mem_pre_rel_classed, and the same heap
       ORDER consequence: pinned first, then public, then private, rather than
       spec order.  Sound (∗ commutes) but it can move consume-scan positions,
       so a migrating example's VC residual shape can in principle change. *)
    Definition gen_mem_pre_rel_bytes_classed (specs : list mem_spec_rel)
        : Assertion (["p"∷ty_xlenbits] ▻ "a"∷ty_xlenbits) :=
      gen_mem_pre_rel_bytes
        (List.filter (fun s => negb (mem_spec_is_exist s)) specs)
      ∗ gen_mem_pub_class_ks_bytes
          (mem_rel_keys
             (List.filter (fun s => andb (mem_spec_is_exist s) (mem_spec_is_pub s)) specs))
      ∗ gen_mem_priv_class_ks_bytes
          (mem_rel_keys
             (List.filter (fun s => andb (mem_spec_is_exist s) (negb (mem_spec_is_pub s))) specs)).

    (* ================================================================== *)
    (* THE UNIFIED BUILDER (PLAN-unify-generators.md stage 3).             *)
    (*                                                                     *)
    (* One contract builder over the base-relative param_val vocabulary,   *)
    (* classing by default, with granularity carried by WHICH LIST an entry *)
    (* is in.  There is deliberately no `gran` field on the entries: a      *)
    (* class's grouped existential width must be computable from a list you *)
    (* are inducting on DIRECTLY, and a filtered-and-projected list is      *)
    (* exactly the configuration that only typechecks with a dependent      *)
    (* transport across a type index (core-executor-internals §6, the       *)
    (* width-index trap this project has hit three times).  Two homogeneous *)
    (* lists keep each width a function of one list, the way                *)
    (* mem_class_width (mem_rel_keys L) already is.                         *)
    (*                                                                     *)
    (* Move to per-entry granularity only if a real example needs the two   *)
    (* granularities INTERLEAVED at one address range.  None does, and the  *)
    (* trusted-side concatenation (mem_specs ++ byte_mem_specs) already     *)
    (* assumes they are contiguous blocks.                                 *)
    (*                                                                     *)
    (* Data thus partitions into at most SIX classes -- {word,bytes} x      *)
    (* {pinned,public,private} -- each emitting one grouped existential,    *)
    (* empty classes emitting nothing (gen_mem_pub_class_ks nil = Top).     *)
    (* Verified 2026-08-18 across every live example: no data block MIXES   *)
    (* publicness, and no call site has both lists non-empty, so this       *)
    (* partitioning is the IDENTITY on all current code -- the heap-order   *)
    (* hazard (consume is order-sensitive) has no live instance.  It becomes *)
    (* real the first time one block genuinely mixes pinned/public/private. *)
    Definition gen_contract_u
        (reg_specs : list reg_spec_rel)
        (word_data : list mem_spec_rel)   (* word-granular class *)
        (byte_data : list mem_spec_rel)   (* byte-granular class *)
        (instrs : list AST)
        (bound : N)
        (fl : nat)
        : @CFGVerifierContract ["p" :: ty_xlenbits] :=
      @MkCFGVerifierContract ["p" :: ty_xlenbits]
        (term_var "p")
        (exit_of_off (term_var "p") (4 * N.of_nat (length instrs)))
        ( asn_pc_eq (term_var "p")
          ∗ asn.formula (formula_relop bop.le
               (term_binop bop.plus (term_unop uop.unsigned (term_var "p"))
                  (term_val ty.int (Z.of_N bound)))
               (term_val ty.int (Z.of_N lenAddr)))
          ∗ gen_pre_rel reg_specs
          ∗ gen_mem_pre_rel_classed word_data
          ∗ gen_mem_pre_rel_bytes_classed byte_data )
        instrs fl asn_no_post.

    (* gen_contract_rel with the data block grouped into ONE existential per
       publicness class (see gen_mem_pre_rel_classed above).  Same statement
       strength as gen_contract_rel -- the two preconditions are equivalent,
       not merely comparable -- but |Sigma| no longer grows with the declared
       cell count, which is the dominant cost driver.  Byte-identical to
       gen_contract_rel except for the final conjunct. *)
    Definition gen_contract_rel_classed
        (reg_specs : list reg_spec_rel)
        (mem_specs : list mem_spec_rel)
        (instrs : list AST)
        (bound : N)
        (fl : nat)
        : @CFGVerifierContract ["p" :: ty_xlenbits] :=
      (* Delegates to gen_contract_u since 2026-08-18 (stage 3).  The only
         difference this makes to the precondition is a trailing
         `gen_mem_pre_rel_bytes []` (= Top) conjunct; verified absorbed by the
         standard `vm_compute; solve_vc; solve_symbase_fetch` line on Countdown's
         real blocks before wiring (Example/ZZUProbe3.v). *)
      gen_contract_u reg_specs mem_specs []
        instrs bound fl.

    (* Parameterized-base contract for a REGISTER-ONLY program
       (PLAN-symbolic-base.md Phase 4.2).  The base is a genuine term VARIABLE
       term_var "p" (Σ = ["p"∷ty_xlenbits]), NOT term_val (bv.of_N init_addr) --
       the latter makes the VC's vm_compute diverge on bv.of_N of a symbolic N at
       width 32.  The contract does not mention init_addr at all, so the
       VC is proved ONCE, uniformly in init_addr, and reused for every concrete
       base via the ι = ["p" ↦ SyncVal (bv.of_N init_addr)] instantiation in
       gen_contract_noninterferent_param.

       DELEGATES to gen_contract_rel_classed since 2026-08-18
       (PLAN-unify-generators.md stage 1), which is sound because a constant-value
       reg_spec is the base-independent special case of a reg_spec_rel
       (reg_spec_to_rel) and because bound = 4*|instrs| is what this builder always
       hardcoded.  Three consequences worth knowing:

       - There is NO mem_specs parameter any more.  It was a
         list mem_cell -- ABSOLUTE addresses -- which cannot be translated to
         the base-relative mem_spec_rel the classed block needs without knowing the
         base.  Every one of its 15 call sites passed [], so nothing was lost; a
         register-only program is the only shape this builder ever served.  For
         data memory use gen_contract_rel_classed directly.
       - The data slot is therefore gen_mem_pre_rel_classed [], which is
         Top * Top * Top rather than gen_mem_pre []'s single Top.  Not
         syntactically equal, so delegation is NOT free by inspection; it was
         validated by probe (Example/ZZUnifyProbe.v) and then by all 9 example VCs
         closing with unmodified tactic lines.
       - The bridge gen_contract_noninterferent_param consumes that shape and so
         changed with it; see its ImplPre. *)
    Definition gen_contract_param
        (reg_specs : list reg_spec)
        (instrs : list AST)
        (fl : nat)
        : @CFGVerifierContract ["p" :: ty_xlenbits] :=
      gen_contract_u
        (List.map reg_spec_to_rel reg_specs) [] []
        instrs
        (4 * N.of_nat (length instrs))%N
        fl.

    (* gen_contract_rel with an ADDITIONAL, byte-expanded data list
       (PLAN-byte-memory.md §5.2).  Byte expansion is opt-in PER SPEC ENTRY so
       the 4x chunk multiplier is paid only where a `lbu`/`sb` actually needs
       it: `mem_specs` entries get one ptstomem 4 chunk as before,
       `byte_mem_specs` entries get four ptstomem 1 chunks.

       On the trusted side the two lists are simply CONCATENATED
       (mem_specs ++ byte_mem_specs) -- same type, stride still 4 -- so
       HDataAddrs's contiguous layout is unchanged.  Keep mem_specs first and
       both blocks contiguous.

       gen_contract_rel itself is deliberately left byte-identical rather than
       refactored to delegate here: nine vm_compute VC proofs reduce through
       it, so the duplication is cheaper than the perturbation. *)
    Definition gen_contract_rel_bytes
        (reg_specs : list reg_spec_rel)
        (mem_specs : list mem_spec_rel)
        (byte_mem_specs : list mem_spec_rel)
        (instrs : list AST)
        (bound : N)
        (fl : nat)
        : @CFGVerifierContract ["p" :: ty_xlenbits] :=
      (* Delegates to gen_contract_u since 2026-08-18 (stage 3) -- a pure rename,
         the argument order already matches.  ONE semantic change: the word block
         is now CLASSED (gen_mem_pre_rel_classed) rather than one existential per
         entry (gen_mem_pre_rel).  That is equivalent-but-cheaper, and no caller
         is affected either way because EVERY call site of this builder -- the
         committed BearSSLCheckScalarLoop1 and all 28 rigs -- passes [] for the
         word list, so the slot was always Top.  Verified on Loop1's real byte
         block before wiring (Example/ZZUProbe3.v). *)
      gen_contract_u reg_specs mem_specs byte_mem_specs
        instrs bound fl.

  (* ================================================================== *)
  (* Stage 2: base-RELATIVE noninterference bridge (gen_contract_rel).    *)
  (* Sends the base-relative param specs to ordinary reg_spec /           *)
  (* mem_cell at the concrete base ia via concretize_*, so the       *)
  (* interpretation of the symbolic precondition (gen_pre_rel /           *)
  (* gen_mem_pre_rel) matches gen_pre / gen_mem_pre of the concretized     *)
  (* specs (concretize lemmas below) — letting us REUSE gen_implpre /      *)
  (* gen_implpre_mem unchanged.                                            *)
  (* ================================================================== *)

  (* The value a param_val denotes at base ia. *)
  Definition pv_at (ia : N) (pv : param_val) : Val ty_xlenbits :=
    match pv with
    | PVConst v    => v
    | PVBaseOff k  => bv.of_N (ia + k)
    end.

  Definition concretize_reg (ia : N) (s : reg_spec_rel) : reg_spec :=
    let '(r, sp) := s in (r, val_spec_map (pv_at ia) sp).

  Definition concretize_mem (ia : N) (s : mem_spec_rel) : mem_cell :=
    let '(k, sp) := s in ((ia + k)%N, val_spec_map (pv_at ia) sp).

  (* reg_spec_to_rel lands in the PVBaseOff-free subset of param_val, and there
     concretize_reg inverts it AT EVERY BASE -- note `ia` does not occur on the
     right, precisely because no constant-value reg_spec can be base-dependent.
     This is what lets gen_contract_noninterferent_param recover gen_pre over the
     ORIGINAL reg_specs after routing through gen_pre_rel_concretize, and so reuse
     gen_implpre unchanged rather than re-proving a ~130-line Iris induction
     (PLAN-unify-generators.md stage 1). *)
  Lemma concretize_reg_to_rel (ia : N) (s : reg_spec) :
    concretize_reg ia (reg_spec_to_rel s) = s.
  Proof. destruct s as [r sp]; destruct sp; reflexivity. Qed.

  Lemma map_concretize_reg_to_rel (ia : N) (specs : list reg_spec) :
    List.map (concretize_reg ia) (List.map reg_spec_to_rel specs) = specs.
  Proof.
    induction specs as [|s rest IH]; [reflexivity|].
    cbn [List.map].
    rewrite concretize_reg_to_rel.
    rewrite IH.
    reflexivity.
  Qed.
```

## case_study/RiscvPmp/CFGVer/EndToEnd.v (lines 407-1295)

```coq
  (* ------------------------------------------------------------------ *)
  (* gen_implpre_mem: once-and-for-all ImplPre for memory               *)
  (* Analogous to gen_implpre for registers.                            *)
  (* ------------------------------------------------------------------ *)

  Lemma declare_init_mem_tail (c : mem_cell) rest μ :
    declare_init_memory μ (gen_init_mem (c :: rest)) →
    declare_init_memory μ (gen_init_mem rest).
  Proof.
    unfold declare_init_memory, gen_init_mem. destruct c as [n sp].
    cbn [base.omap list_omap].
    destruct sp; cbn; [tauto | tauto | rewrite Forall_cons; tauto].
  Qed.

  (* Per-entry helper: converts Iris ownership of one entry in
     interp_mem_with_public_memory into its symbolic gen_mem_asn
     interpretation.  HInitMem1/2 supply the value of a Known cell. *)
  Lemma gen_mem_asn_of_ptstomem `{sailGS2 Σ}
      (s : mem_cell) (μ1 μ2 : Memory)
      {Σ0} (ι : Valuation (Σ0 ▻ "a"∷ty_xlenbits))
      (HInitMem1 : ∀ v, s.2 = Known v → get_word μ1 (cell_addr s) = v)
      (HInitMem2 : ∀ v, s.2 = Known v → get_word μ2 (cell_addr s) = v) :
    (if cell_pub s
     then interp_ptstomem (width := 4) (SyncVal (cell_addr s)) (SyncVal (get_word μ1 (cell_addr s)))
     else interp_ptstomem (width := 4) (SyncVal (cell_addr s))
            (NonSyncVal (get_word μ1 (cell_addr s)) (get_word μ2 (cell_addr s))))
    ⊢ asn.interpret (gen_mem_asn s) ι.
  Proof.
    destruct s as [n sp]. unfold gen_mem_asn, cell_pub.
    cbn [fst snd] in *. unfold cell_addr in *. cbn [fst] in *.
    destruct sp as [| |v]; cbn.
    - cbn [ty.valToRelVal]. iIntros "H".
      iExists (NonSyncVal (get_word μ1 (bv.of_N n)) (get_word μ2 (bv.of_N n))). iExact "H".
    - cbn [ty.valToRelVal]. iIntros "H".
      iExists (SyncVal (get_word μ1 (bv.of_N n))). iFrame. done.
    - have Hv1 := HInitMem1 v eq_refl. have Hv2 := HInitMem2 v eq_refl.
      rewrite Hv1 Hv2. rewrite ptstomem_sync_is_nonsync.
      cbn [ty.valToRelVal]. iIntros "H". iExact "H".
  Qed.

  (* ------------------------------------------------------------------ *)
  (* Byte-granular counterpart of gen_mem_asn_of_ptstomem
     (PLAN-byte-memory.md §5.3 / PLAN-check-scalar-full.md §3): the
     byte-expanded contract (gen_mem_asn_bytes) asks for four ptstomem 1
     chunks per data-memory entry, but Iris only ever hands out the
     WORD-granular interp_mem_with_public_memory.  Bridge by peeling
     get_word's own four-byte bv.app nest with ptstomem_bv_app and
     re-deriving each byte's value from vector_subrange via
     vector_subrange_app_shift / vector_subrange_0_app (Bitvector.v)
     rather than reassociating bv.app under an eq_rect. *)

  Lemma bv_one_eq_of_N {n} : @bv.one n = bv.of_N 1.
  Proof. destruct n; vm_compute; reflexivity. Qed.

  Lemma bv_zero_eq_of_N {n} : @bv.zero n = bv.of_N 0.
  Proof. destruct n; vm_compute; reflexivity. Qed.

  (* SyncVal is a definition now (relval-pair), so cbn [ty.liftUnOp] no
     longer reduces a lift applied to it: rewrite instead. *)
  Lemma liftUnOp_SyncVal {σ1 σ2} (f : Val σ1 -> Val σ2) (a : Val σ1) :
    ty.liftUnOp f (SyncVal a) = SyncVal (f a).
  Proof. reflexivity. Qed.

  (* get_word's own nested bv.app, restated as a RelVal identity so
     ptstomem_bv_app applies directly -- holds by REFLEXIVITY in both the
     SyncVal and NonSyncVal case, since liftBinOpRV's (SyncVal,SyncVal)
     and catch-all branches both unfold to the same nested bv.app that
     get_word's own definition builds. *)
  Lemma get_word_sync_app μ a :
    SyncVal (get_word μ a) =
    ty.liftBinOp (σ1 := ty.bvec byte) (σ2 := ty.bvec (3*byte)) (σ3 := ty.bvec word) bv.app
      (SyncVal (memory_ram μ a))
     (ty.liftBinOp (σ1 := ty.bvec byte) (σ2 := ty.bvec (2*byte)) (σ3 := ty.bvec (3*byte)) bv.app
       (SyncVal (memory_ram μ (bv.add bv.one a)))
       (ty.liftBinOp (σ1 := ty.bvec byte) (σ2 := ty.bvec byte) (σ3 := ty.bvec (2*byte)) bv.app
         (SyncVal (memory_ram μ (bv.add (bv.of_N 2) a)))
         (ty.liftBinOp (σ1 := ty.bvec byte) (σ2 := ty.bvec 0) (σ3 := ty.bvec byte) bv.app
           (SyncVal (memory_ram μ (bv.add (bv.of_N 3) a))) (SyncVal bv.nil)))).
  Proof. unfold get_word. reflexivity. Qed.

  Lemma get_word_nonsync_app μ1 μ2 a :
    NonSyncVal (get_word μ1 a) (get_word μ2 a) =
    ty.liftBinOp (σ1 := ty.bvec byte) (σ2 := ty.bvec (3*byte)) (σ3 := ty.bvec word) bv.app
      (NonSyncVal (memory_ram μ1 a) (memory_ram μ2 a))
     (ty.liftBinOp (σ1 := ty.bvec byte) (σ2 := ty.bvec (2*byte)) (σ3 := ty.bvec (3*byte)) bv.app
       (NonSyncVal (memory_ram μ1 (bv.add bv.one a)) (memory_ram μ2 (bv.add bv.one a)))
       (ty.liftBinOp (σ1 := ty.bvec byte) (σ2 := ty.bvec byte) (σ3 := ty.bvec (2*byte)) bv.app
         (NonSyncVal (memory_ram μ1 (bv.add (bv.of_N 2) a)) (memory_ram μ2 (bv.add (bv.of_N 2) a)))
         (ty.liftBinOp (σ1 := ty.bvec byte) (σ2 := ty.bvec 0) (σ3 := ty.bvec byte) bv.app
           (NonSyncVal (memory_ram μ1 (bv.add (bv.of_N 3) a)) (memory_ram μ2 (bv.add (bv.of_N 3) a)))
           (SyncVal bv.nil)))).
  Proof. unfold get_word. reflexivity. Qed.

  (* app with an empty tail is the identity, at the RelVal level. *)
  Lemma relval_app_nil (b : RelVal (ty.bvec byte)) :
    ty.liftBinOp (σ1 := ty.bvec byte) (σ2 := ty.bvec 0) (σ3 := ty.bvec byte) bv.app b (SyncVal bv.nil) = b.
  Proof. destruct b as [l r]; cbn; rewrite ?bv.app_nil_r; reflexivity. Qed.

  (* A single byte is (up to the trivial width-0 True remainder)
     the same ownership as a width-1 ptstomem. *)
  Lemma interp_ptsto_ptstomem1 `{sailGS2 Σ} (addr : RVAddr) (b : RelVal (ty.bvec byte)) :
    interp_ptsto addr b ⊢ interp_ptstomem (width := 1) addr b.
  Proof.
    rewrite <- (relval_app_nil b) at 2.
    rewrite ptstomem_bv_app.
    iIntros "$". done.
  Qed.

  (* Byte j of get_word, at get_word's own canonical address form
     (of_N j + a, matching get_word's own definition) and at the
     commuted form (a + of_N j, matching byte_addr_val/byte_addr_rel's
     canonical output). *)
  Lemma get_word_byte0 μ a : bv.vector_subrange 0 8 (get_word μ a) = memory_ram μ (bv.add (bv.of_N 0) a).
  Proof.
    unfold get_word. rewrite <- bv_zero_eq_of_N. rewrite bv.add_zero_l.
    apply (@bv.vector_subrange_0_app 8 24).
  Qed.

  Lemma get_word_byte1 μ a : bv.vector_subrange 8 8 (get_word μ a) = memory_ram μ (bv.add (bv.of_N 1) a).
  Proof.
    unfold get_word. rewrite bv_one_eq_of_N.
    rewrite (@bv.vector_subrange_app_shift 8 24 0 8).
    apply (@bv.vector_subrange_0_app 8 16).
  Qed.

  Lemma get_word_byte2 μ a : bv.vector_subrange 16 8 (get_word μ a) = memory_ram μ (bv.add (bv.of_N 2) a).
  Proof.
    unfold get_word. rewrite bv_one_eq_of_N.
    rewrite (@bv.vector_subrange_app_shift 8 24 8 8).
    rewrite (@bv.vector_subrange_app_shift 8 16 0 8).
    apply (@bv.vector_subrange_0_app 8 8).
  Qed.

  Lemma get_word_byte3 μ a : bv.vector_subrange 24 8 (get_word μ a) = memory_ram μ (bv.add (bv.of_N 3) a).
  Proof.
    unfold get_word. rewrite bv_one_eq_of_N.
    rewrite (@bv.vector_subrange_app_shift 8 24 16 8).
    rewrite (@bv.vector_subrange_app_shift 8 16 8 8).
    rewrite (@bv.vector_subrange_app_shift 8 8 0 8).
    apply (@bv.vector_subrange_0_app 8 0).
  Qed.

  Lemma get_word_byte0' μ a : bv.vector_subrange 0 8 (get_word μ a) = memory_ram μ a.
  Proof. rewrite get_word_byte0. rewrite <- bv_zero_eq_of_N. rewrite bv.add_zero_l. reflexivity. Qed.

  Lemma get_word_byte1c μ a : bv.vector_subrange 8 8 (get_word μ a) = memory_ram μ (bv.add a (bv.of_N 1)).
  Proof. rewrite bv.add_comm. apply get_word_byte1. Qed.

  Lemma get_word_byte3c μ a : bv.vector_subrange 24 8 (get_word μ a) = memory_ram μ (bv.add a (bv.of_N 3)).
  Proof. rewrite bv.add_comm. apply get_word_byte3. Qed.

  (* Width-generic analog of ptstomem_sync_is_nonsync (Adequacy.v:638,
     there only stated at width 4): a NonSyncVal of the SAME value on both
     sides is the same ownership as a SyncVal, at any width. *)
  Lemma ptstomem_sync_is_nonsync_gen `{sailGS2 Σ} {width} (a : Val ty_word) (w : Val (ty.bvec (width*byte))) :
    interp_ptstomem (width := width) (SyncVal a) (NonSyncVal w w) ⊣⊢
    interp_ptstomem (width := width) (SyncVal a) (SyncVal w).
  Proof. unfold interp_ptstomem. auto. Qed.

  (* The byte-granular per-entry bridge itself. Mirrors
     gen_mem_asn_of_ptstomem above but targets gen_mem_asn_bytes
     (GenContract.v), whose PVExist branch is now a WORD existential
     ("mw") with byte projections -- so the address arithmetic here (not
     needed for gen_mem_asn_of_ptstomem, whose entries stay word-shaped)
     is the one genuinely new piece. *)
  Lemma gen_mem_asn_of_ptstomem_bytes `{sailGS2 Σ}
      (s : mem_cell) (μ1 μ2 : Memory)
      {Σ0} (ι : Valuation Σ0)
      (HInitMem1 : ∀ v, s.2 = Known v → get_word μ1 (cell_addr s) = v)
      (HInitMem2 : ∀ v, s.2 = Known v → get_word μ2 (cell_addr s) = v) :
    (if cell_pub s
     then interp_ptstomem (width := 4) (SyncVal (cell_addr s)) (SyncVal (get_word μ1 (cell_addr s)))
     else interp_ptstomem (width := 4) (SyncVal (cell_addr s))
            (NonSyncVal (get_word μ1 (cell_addr s)) (get_word μ2 (cell_addr s))))
    ⊢ asn.interpret (gen_mem_asn_bytes s) ι.
  Proof.
    destruct s as [n sp]. unfold gen_mem_asn_bytes, cell_pub.
    cbn [fst snd] in *. unfold cell_addr in *. cbn [fst] in *.
    change (@bv.of_N word n) with (@bv.of_N xlenbits n) in *.
    generalize dependent (@bv.of_N xlenbits n). intros a HInitMem1 HInitMem2.
    destruct sp as [| |v]; cbn -[ty.SyncVal].
    - (* Secret *)
      iIntros "H".
      iExists (NonSyncVal (get_word μ1 a) (get_word μ2 a)).
      unfold uop.evalRel. rewrite ?liftUnOp_SyncVal; cbn [ty.liftUnOp ty.liftUnOpRV uop.eval ty.projLeftRV ty.projRightRV].
      iSplitL "H".
      { iRevert "H".
        rewrite get_word_nonsync_app.
        rewrite ptstomem_bv_app. rewrite ptstomem_bv_app. rewrite ptstomem_bv_app.
        rewrite ?liftUnOp_SyncVal; cbn [ty.liftUnOp ty.liftUnOpRV].
        rewrite bv_one_eq_of_N. rewrite bv.add_assoc. rewrite bv.of_N_add.
        change (1+2)%N with 3%N.
        rewrite <- (bv.add_zero_r (x:=a)) at 1 2.
        rewrite <- bv_zero_eq_of_N.
        rewrite (bv.add_comm (x:=a) (y:=bv.zero)).
        rewrite (bv.add_comm (x:=bv.of_N 1) (y:=a)).
        rewrite (bv.add_comm (x:=bv.of_N 2) (y:=a)).
        rewrite (bv.add_comm (x:=bv.of_N 3) (y:=a)).
        rewrite interp_ptsto_ptstomem1. rewrite interp_ptsto_ptstomem1. rewrite interp_ptsto_ptstomem1.
        rewrite relval_app_nil.
        rewrite (bv.add_comm (x:=a) (y:=bv.of_N 2)).
        rewrite bv.add_assoc. rewrite bv.of_N_add.
        change (1+2)%N with 3%N.
        rewrite (bv.add_comm (x:=bv.of_N 3) (y:=a)).
        rewrite <- get_word_byte0'. rewrite <- get_word_byte1c.
        rewrite <- get_word_byte2. rewrite <- get_word_byte3c.
        rewrite <- get_word_byte0'. rewrite <- get_word_byte1c.
        rewrite <- get_word_byte2. rewrite <- get_word_byte3c.
        rewrite bv.add_zero_l.
        iIntros "($&$&$&$)". }
      iSplit; [done|done].
    - (* Public *)
      iIntros "H".
      iExists (SyncVal (get_word μ1 a)).
      unfold uop.evalRel. rewrite ?liftUnOp_SyncVal; cbn [ty.liftUnOp ty.liftUnOpRV uop.eval ty.projLeftRV ty.projRightRV].
      iSplitL "H".
      { iRevert "H".
        rewrite get_word_sync_app.
        rewrite ptstomem_bv_app. rewrite ptstomem_bv_app. rewrite ptstomem_bv_app.
        rewrite ?liftUnOp_SyncVal; cbn [ty.liftUnOp ty.liftUnOpRV].
        rewrite bv_one_eq_of_N. rewrite bv.add_assoc. rewrite bv.of_N_add.
        change (1+2)%N with 3%N.
        rewrite <- (bv.add_zero_r (x:=a)) at 1 2.
        rewrite <- bv_zero_eq_of_N.
        rewrite (bv.add_comm (x:=a) (y:=bv.zero)).
        rewrite (bv.add_comm (x:=bv.of_N 1) (y:=a)).
        rewrite (bv.add_comm (x:=bv.of_N 2) (y:=a)).
        rewrite (bv.add_comm (x:=bv.of_N 3) (y:=a)).
        rewrite interp_ptsto_ptstomem1. rewrite interp_ptsto_ptstomem1. rewrite interp_ptsto_ptstomem1.
        rewrite relval_app_nil.
        rewrite (bv.add_comm (x:=a) (y:=bv.of_N 2)).
        rewrite bv.add_assoc. rewrite bv.of_N_add.
        change (1+2)%N with 3%N.
        rewrite (bv.add_comm (x:=bv.of_N 3) (y:=a)).
        rewrite <- get_word_byte0'. rewrite <- get_word_byte1c.
        rewrite <- get_word_byte2. rewrite <- get_word_byte3c.
        rewrite bv.add_zero_l.
        iIntros "($&$&$&$)". }
      iSplit; [done|done].
    - (* Known v: per-run (NonSyncVal) route, both words equal v *)
      have Hv1 := HInitMem1 v eq_refl. have Hv2 := HInitMem2 v eq_refl.
      rewrite get_word_nonsync_app.
      rewrite ptstomem_bv_app. rewrite ptstomem_bv_app. rewrite ptstomem_bv_app.
      rewrite ?liftUnOp_SyncVal; cbn [ty.liftUnOp ty.liftUnOpRV].
      rewrite bv_one_eq_of_N. rewrite bv.add_assoc. rewrite bv.of_N_add.
      change (1+2)%N with 3%N.
      rewrite <- (bv.add_zero_r (x:=a)) at 1 2.
      rewrite <- bv_zero_eq_of_N.
      rewrite (bv.add_comm (x:=a) (y:=bv.zero)).
      rewrite (bv.add_comm (x:=bv.of_N 1) (y:=a)).
      rewrite (bv.add_comm (x:=bv.of_N 2) (y:=a)).
      rewrite (bv.add_comm (x:=bv.of_N 3) (y:=a)).
      rewrite (bv.add_comm (x:=a) (y:=bv.of_N 2)).
      rewrite bv.add_assoc. rewrite bv.of_N_add.
      change (1+2)%N with 3%N.
      rewrite (bv.add_comm (x:=bv.of_N 3) (y:=a)).
      rewrite <- get_word_byte0. rewrite <- get_word_byte1c.
      rewrite <- get_word_byte2. rewrite <- get_word_byte3c.
      rewrite Hv1.
      rewrite <- get_word_byte0'. rewrite <- get_word_byte1c.
      rewrite <- get_word_byte2. rewrite <- get_word_byte3c.
      rewrite Hv2.
      rewrite relval_app_nil.
      rewrite interp_ptsto_ptstomem1. rewrite interp_ptsto_ptstomem1. rewrite interp_ptsto_ptstomem1.
      rewrite ptstomem_sync_is_nonsync_gen. rewrite ptstomem_sync_is_nonsync_gen.
      rewrite ptstomem_sync_is_nonsync_gen. rewrite ptstomem_sync_is_nonsync_gen.
      iIntros "($&$&$&$)".
  Qed.

  (* ------------------------------------------------------------------ *)
  (* CLASSED data block: ImplPre side of gen_mem_pre_rel_classed          *)
  (* (GenContract.v; PLAN-classed-existentials.md Phase 3).               *)
  (*                                                                      *)
  (* The witness for a class's single existential is the CONCATENATION of  *)
  (* its cell values, so it needs a name before anything can be stated.    *)
  (* mem_class_width (cons k r) is DEFINITIONALLY xlenbits +               *)
  (* mem_class_width r, which is what lets bv.app typecheck with no        *)
  (* transport.                                                           *)
  Fixpoint words_app (μ : Memory) (pv : Val ty_xlenbits) (ks : list N)
      : bv (mem_class_width ks) :=
    match ks return bv (mem_class_width ks) with
    | nil      => bv.nil
    | cons k r => bv.app (get_word μ (bv.add pv (bv.of_N k))) (words_app μ pv r)
    end.

  (* Core of the bridge.  Two statement choices make the induction work, both
     found the hard way:

     - `mwt`, the class variable's TERM, is a PARAMETER rather than fixed to
       `term_var "mw"`.  gen_mem_cells_class's cons branch applies itself to
       `term_unop (uop.bvdrop xlenbits) mwt`, a NON-variable term at the SAME
       logical context; fixing the third argument to a variable puts the IH at a
       different context and it does not apply.
     - `pterm` is a parameter too (cf. byte_addr_rel), so one lemma serves the
       base-relative and concrete address forms.

     Each step is then just bv.take_app / bv.drop_app.  This is the payoff of
     using uop.bvtake/bvdrop rather than uop.vector_subrange in the generator:
     PLAN-byte-memory.md §10 had to bridge subrange against appView by hand.

     The `: RelVal (ty.bvec _)` ascription on Hmw is REQUIRED -- without it
     elaboration reads the RHS as `RV (bv _)` and fails to find
     `Inst ?T (RV (bv _))`.  Note also that plain `cbn` is what exposes the
     `evalRel` form; `cbn [inst inst_env]` leaves `luser` folded and the
     subsequent `rewrite bv.take_app` then finds no subterm. *)
  Lemma gen_mem_cells_class_intro `{sailGS2 Σ}
      (ks : list N) {Σ0} (ι : Valuation Σ0)
      (pterm : Term Σ0 ty_xlenbits) (pv : Val ty_xlenbits)
      (mwt : Term Σ0 (ty.bvec (mem_class_width ks)))
      (μ1 μ2 : Memory)
      (Hp : inst pterm ι = SyncVal pv)
      (Hmw : inst mwt ι =
               (NonSyncVal (words_app μ1 pv ks) (words_app μ2 pv ks)
                : RelVal (ty.bvec (mem_class_width ks)))) :
    ([∗ list] k ∈ ks,
       interp_ptstomem (width := 4) (SyncVal (bv.add pv (bv.of_N k)))
         (NonSyncVal (get_word μ1 (bv.add pv (bv.of_N k)))
                     (get_word μ2 (bv.add pv (bv.of_N k)))))
    ⊢ asn.interpret
        (gen_mem_cells_class ks
           (fun k => term_binop bop.bvadd pterm (term_val ty_xlenbits (bv.of_N k)))
           mwt) ι.
  Proof.
    generalize dependent mwt. induction ks as [|k r IH]; intros mwt Hmw.
    - iIntros "_". done.
    - rewrite big_sepL_cons. iIntros "[Hhead Hrest]".
      cbn [gen_mem_cells_class asn.interpret]. iSplitL "Hhead".
      + cbn. rewrite Hp. cbn [words_app] in Hmw. rewrite Hmw.
        unfold bop.evalRel, uop.evalRel; cbn; rewrite !bv.take_app; iApply "Hhead".
      + assert (Hd : inst (term_unop (uop.bvdrop xlenbits) mwt) ι
                     = (NonSyncVal (words_app μ1 pv r) (words_app μ2 pv r)
                        : RelVal (ty.bvec (mem_class_width r)))).
        { cbn. rewrite Hmw. cbn [words_app].
          unfold uop.evalRel; cbn. rewrite !bv.drop_app. reflexivity. }
        iApply (IH _ Hd). iExact "Hrest".
  Qed.

  (* SyncVal twin, for the PUBLIC class.  A NonSyncVal v v witness would not do:
     secLeak is defined by a match on the CONSTRUCTOR (Formulas.v:117), so
     secLeak (NonSyncVal v v) is False however equal the sides are, and
     secLeakvar on the grouped variable would be unprovable.  Proof script is
     identical to the NonSyncVal case. *)
  Lemma gen_mem_cells_class_intro_sync `{sailGS2 Σ}
      (ks : list N) {Σ0} (ι : Valuation Σ0)
      (pterm : Term Σ0 ty_xlenbits) (pv : Val ty_xlenbits)
      (mwt : Term Σ0 (ty.bvec (mem_class_width ks)))
      (μ : Memory)
      (Hp : inst pterm ι = SyncVal pv)
      (Hmw : inst mwt ι = (SyncVal (words_app μ pv ks)
                           : RelVal (ty.bvec (mem_class_width ks)))) :
    ([∗ list] k ∈ ks,
       interp_ptstomem (width := 4) (SyncVal (bv.add pv (bv.of_N k)))
         (SyncVal (get_word μ (bv.add pv (bv.of_N k)))))
    ⊢ asn.interpret
        (gen_mem_cells_class ks
           (fun k => term_binop bop.bvadd pterm (term_val ty_xlenbits (bv.of_N k)))
           mwt) ι.
  Proof.
    generalize dependent mwt. induction ks as [|k r IH]; intros mwt Hmw.
    - iIntros "_". done.
    - rewrite big_sepL_cons. iIntros "[Hhead Hrest]".
      cbn [gen_mem_cells_class asn.interpret]. iSplitL "Hhead".
      + cbn. rewrite Hp. cbn [words_app] in Hmw. rewrite Hmw.
        unfold bop.evalRel, uop.evalRel; cbn; rewrite !bv.take_app; iApply "Hhead".
      + assert (Hd : inst (term_unop (uop.bvdrop xlenbits) mwt) ι
                     = (SyncVal (words_app μ pv r)
                        : RelVal (ty.bvec (mem_class_width r)))).
        { cbn. rewrite Hmw. cbn [words_app].
          unfold uop.evalRel; cbn. rewrite !bv.drop_app. reflexivity. }
        iApply (IH _ Hd). iExact "Hrest".
  Qed.

  (* The two class wrappers: supply the iExists witness, and for the public
     class discharge secLeakvar on the grouped variable (secLeak (SyncVal _) is
     True by definition).  These are stated at the KEYS level, which is why
     GenContract.v splits gen_mem_*_class_ks out: `destruct (mem_rel_keys
     specs)` fails with "Conclusion depends on the bodies of ..." since the
     existential's type mentions mem_class_width of it. *)
  Lemma gen_mem_priv_class_ks_intro `{sailGS2 Σ} (ks : list N)
      (pv : Val ty_xlenbits) (va : RelVal ty_xlenbits) (μ1 μ2 : Memory) :
    ([∗ list] k ∈ ks,
       interp_ptstomem (width := 4) (SyncVal (bv.add pv (bv.of_N k)))
         (NonSyncVal (get_word μ1 (bv.add pv (bv.of_N k)))
                     (get_word μ2 (bv.add pv (bv.of_N k)))))
    ⊢ asn.interpret (gen_mem_priv_class_ks ks)
        ([env].["p"∷ty_xlenbits ↦ SyncVal pv].["a"∷ty_xlenbits ↦ va]).
  Proof.
    destruct ks as [|k r].
    - iIntros "_". done.
    - cbn [gen_mem_priv_class_ks asn.interpret]. iIntros "H".
      iExists (NonSyncVal (words_app μ1 pv (cons k r)) (words_app μ2 pv (cons k r))).
      iApply gen_mem_cells_class_intro; [reflexivity|reflexivity|iExact "H"].
  Qed.

  Lemma gen_mem_pub_class_ks_intro `{sailGS2 Σ} (ks : list N)
      (pv : Val ty_xlenbits) (va : RelVal ty_xlenbits) (μ : Memory) :
    ([∗ list] k ∈ ks,
       interp_ptstomem (width := 4) (SyncVal (bv.add pv (bv.of_N k)))
         (SyncVal (get_word μ (bv.add pv (bv.of_N k)))))
    ⊢ asn.interpret (gen_mem_pub_class_ks ks)
        ([env].["p"∷ty_xlenbits ↦ SyncVal pv].["a"∷ty_xlenbits ↦ va]).
  Proof.
    destruct ks as [|k r].
    - iIntros "_". done.
    - cbn [gen_mem_pub_class_ks asn.interpret]. iIntros "H".
      iExists (SyncVal (words_app μ pv (cons k r))).
      iSplitL "H".
      + iApply gen_mem_cells_class_intro_sync; [reflexivity|reflexivity|iExact "H"].
      + (* secLeakvar "mwpub": secLeak (SyncVal _) is True by the match in
           Formulas.v:117, but the goal arrives as `instprop (formula_secLeak
           ...) ι`, so it must be reduced first -- a bare `exact I` fails with
           "The term I has type True while it is expected to have type
           instprop (formula_secLeak ...)".  This is also exactly why the public
           class needs the SyncVal cells lemma: with a NonSyncVal witness this
           goal would be False. *)
        iPureIntro. cbn. first [exact I | done].
  Qed.

  (* ====================================================================== *)
  (* BYTE-GRANULAR CLASSED ImplPre (PLAN-unify-generators.md stage 2).        *)
  (*                                                                        *)
  (* Byte twins of the four lemmas above.  The structure is NOT a new         *)
  (* bv-slicing induction, which is what the plan expected: the per-cell      *)
  (* obligation turns out to be exactly the PVExist branch of                 *)
  (* gen_mem_asn_of_ptstomem_bytes MINUS its `iExists` -- there the witness   *)
  (* had to be supplied per entry, here it is already fixed by the group      *)
  (* hypothesis.  So that branch is factored out below as an ABSTRACT-address *)
  (* split and reused on both sides, and the group peel is just               *)
  (* bv.take_app / bv.drop_app, identical to the word case.                   *)
  (* ====================================================================== *)

  (* Split ONE word chunk into its four byte chunks, at an abstract address. *)
  Lemma ptstomem4_split_bytes `{sailGS2 Σ} (a : Val ty_xlenbits) (μ1 μ2 : Memory) :
    interp_ptstomem (width := 4) (SyncVal a)
      (NonSyncVal (get_word μ1 a) (get_word μ2 a))
    ⊢ interp_ptstomem (width := 1) (SyncVal (bv.add a (bv.of_N 0)))
        (NonSyncVal (bv.vector_subrange 0 8 (get_word μ1 a))
                    (bv.vector_subrange 0 8 (get_word μ2 a)))
      ∗ interp_ptstomem (width := 1) (SyncVal (bv.add a (bv.of_N 1)))
          (NonSyncVal (bv.vector_subrange 8 8 (get_word μ1 a))
                      (bv.vector_subrange 8 8 (get_word μ2 a)))
      ∗ interp_ptstomem (width := 1) (SyncVal (bv.add a (bv.of_N 2)))
          (NonSyncVal (bv.vector_subrange 16 8 (get_word μ1 a))
                      (bv.vector_subrange 16 8 (get_word μ2 a)))
      ∗ interp_ptstomem (width := 1) (SyncVal (bv.add a (bv.of_N 3)))
          (NonSyncVal (bv.vector_subrange 24 8 (get_word μ1 a))
                      (bv.vector_subrange 24 8 (get_word μ2 a))).
  Proof.
    rewrite get_word_nonsync_app.
    rewrite ptstomem_bv_app. rewrite ptstomem_bv_app. rewrite ptstomem_bv_app.
    rewrite ?liftUnOp_SyncVal; cbn [ty.liftUnOp ty.liftUnOpRV].
    rewrite bv_one_eq_of_N. rewrite bv.add_assoc. rewrite bv.of_N_add.
    change (1+2)%N with 3%N.
    rewrite <- (bv.add_zero_r (x:=a)) at 1 2.
    rewrite <- bv_zero_eq_of_N.
    rewrite (bv.add_comm (x:=a) (y:=bv.zero)).
    rewrite (bv.add_comm (x:=bv.of_N 1) (y:=a)).
    rewrite (bv.add_comm (x:=bv.of_N 2) (y:=a)).
    rewrite (bv.add_comm (x:=bv.of_N 3) (y:=a)).
    rewrite interp_ptsto_ptstomem1. rewrite interp_ptsto_ptstomem1.
    rewrite interp_ptsto_ptstomem1.
    rewrite relval_app_nil.
    (* Byte 3's address arrives as `of_N 1 + (a + of_N 2)`; fold it to
       `a + of_N 3`.  bv.add_assoc is stated LEFT-to-right, so the forward
       direction re-associates; bv.of_N_add COLLAPSES a sum of two of_N's (it
       does not expand one), so of_N 1 + of_N 2 |-> of_N 3. *)
    rewrite (bv.add_assoc (x:=bv.of_N 1) (y:=a) (z:=bv.of_N 2)).
    rewrite (bv.add_comm (x:=bv.of_N 1) (y:=a)).
    rewrite <- (bv.add_assoc (x:=a) (y:=bv.of_N 1) (z:=bv.of_N 2)).
    rewrite bv.of_N_add.
    change (1+2)%N with 3%N.
    rewrite bv.add_zero_l.
    (* get_word_byte2 is stated with the OFFSET FIRST (`of_N 2 + a`), unlike the
       `c` variants which take the address first -- hence the add_comm before it
       and not before bytes 1 or 3.  Each block of four converts one side. *)
    rewrite <- get_word_byte0'. rewrite <- get_word_byte1c.
    rewrite (bv.add_comm (x:=a) (y:=bv.of_N 2)).
    rewrite <- get_word_byte2.
    rewrite <- get_word_byte3c.
    rewrite <- get_word_byte0'. rewrite <- get_word_byte1c.
    rewrite <- get_word_byte2.
    rewrite <- get_word_byte3c.
    done.
  Qed.

  (* SyncVal twin, for the public class. *)
  Lemma ptstomem4_split_bytes_sync `{sailGS2 Σ} (a : Val ty_xlenbits) (μ : Memory) :
    interp_ptstomem (width := 4) (SyncVal a) (SyncVal (get_word μ a))
    ⊢ interp_ptstomem (width := 1) (SyncVal (bv.add a (bv.of_N 0)))
        (SyncVal (bv.vector_subrange 0 8 (get_word μ a)))
      ∗ interp_ptstomem (width := 1) (SyncVal (bv.add a (bv.of_N 1)))
          (SyncVal (bv.vector_subrange 8 8 (get_word μ a)))
      ∗ interp_ptstomem (width := 1) (SyncVal (bv.add a (bv.of_N 2)))
          (SyncVal (bv.vector_subrange 16 8 (get_word μ a)))
      ∗ interp_ptstomem (width := 1) (SyncVal (bv.add a (bv.of_N 3)))
          (SyncVal (bv.vector_subrange 24 8 (get_word μ a))).
  Proof.
    (* Identical chain, with get_word_sync_app for get_word_nonsync_app and ONE
       block of four byte rewrites rather than two -- one side to convert. *)
    rewrite get_word_sync_app.
    rewrite ptstomem_bv_app. rewrite ptstomem_bv_app. rewrite ptstomem_bv_app.
    rewrite ?liftUnOp_SyncVal; cbn [ty.liftUnOp ty.liftUnOpRV].
    rewrite bv_one_eq_of_N. rewrite bv.add_assoc. rewrite bv.of_N_add.
    change (1+2)%N with 3%N.
    rewrite <- (bv.add_zero_r (x:=a)) at 1 2.
    rewrite <- bv_zero_eq_of_N.
    rewrite (bv.add_comm (x:=a) (y:=bv.zero)).
    rewrite (bv.add_comm (x:=bv.of_N 1) (y:=a)).
    rewrite (bv.add_comm (x:=bv.of_N 2) (y:=a)).
    rewrite (bv.add_comm (x:=bv.of_N 3) (y:=a)).
    rewrite interp_ptsto_ptstomem1. rewrite interp_ptsto_ptstomem1.
    rewrite interp_ptsto_ptstomem1.
    rewrite relval_app_nil.
    rewrite (bv.add_assoc (x:=bv.of_N 1) (y:=a) (z:=bv.of_N 2)).
    rewrite (bv.add_comm (x:=bv.of_N 1) (y:=a)).
    rewrite <- (bv.add_assoc (x:=a) (y:=bv.of_N 1) (z:=bv.of_N 2)).
    rewrite bv.of_N_add.
    change (1+2)%N with 3%N.
    rewrite bv.add_zero_l.
    rewrite <- get_word_byte0'. rewrite <- get_word_byte1c.
    rewrite (bv.add_comm (x:=a) (y:=bv.of_N 2)).
    rewrite <- get_word_byte2.
    rewrite <- get_word_byte3c.
    done.
  Qed.

  Lemma gen_mem_cells_class_bytes_intro `{sailGS2 Σ}
      (ks : list N) {Σ0} (ι : Valuation Σ0)
      (pterm : Term Σ0 ty_xlenbits) (pv : Val ty_xlenbits)
      (mwt : Term Σ0 (ty.bvec (mem_class_width ks)))
      (μ1 μ2 : Memory)
      (Hp : inst pterm ι = SyncVal pv)
      (Hmw : inst mwt ι =
               (NonSyncVal (words_app μ1 pv ks) (words_app μ2 pv ks)
                : RelVal (ty.bvec (mem_class_width ks)))) :
    ([∗ list] k ∈ ks,
       interp_ptstomem (width := 4) (SyncVal (bv.add pv (bv.of_N k)))
         (NonSyncVal (get_word μ1 (bv.add pv (bv.of_N k)))
                     (get_word μ2 (bv.add pv (bv.of_N k)))))
    ⊢ asn.interpret
        (gen_mem_cells_class_bytes ks (fun k j => byte_addr_rel pterm k j) mwt) ι.
  Proof.
    generalize dependent mwt. induction ks as [|k r IH]; intros mwt Hmw.
    - iIntros "_". done.
    - rewrite big_sepL_cons. iIntros "[Hhead Hrest]".
      cbn [gen_mem_cells_class_bytes asn.interpret]. iSplitL "Hhead".
      + (* Group peel, then re-associate `pv + of_N (k+j)` into
           `(pv + of_N k) + of_N j` so the abstract split applies. *)
        cbn. rewrite Hp. cbn [words_app] in Hmw. rewrite Hmw.
        unfold bop.evalRel, uop.evalRel; cbn.
        rewrite !bv.take_app.
        rewrite <- !bv.of_N_add.
        rewrite !bv.add_assoc.
        iApply ptstomem4_split_bytes. iExact "Hhead".
      + assert (Hd : inst (term_unop (uop.bvdrop xlenbits) mwt) ι
                     = (NonSyncVal (words_app μ1 pv r) (words_app μ2 pv r)
                        : RelVal (ty.bvec (mem_class_width r)))).
        { cbn. rewrite Hmw. cbn [words_app].
          unfold uop.evalRel; cbn. rewrite !bv.drop_app. reflexivity. }
        iApply (IH _ Hd). iExact "Hrest".
  Qed.

  (* SyncVal twin.  Needed for the same reason as the word case: secLeak matches
     on the CONSTRUCTOR, so secLeak (NonSyncVal v v) is False however equal the
     sides are, and secLeakvar on the grouped variable would be unprovable. *)
  Lemma gen_mem_cells_class_bytes_intro_sync `{sailGS2 Σ}
      (ks : list N) {Σ0} (ι : Valuation Σ0)
      (pterm : Term Σ0 ty_xlenbits) (pv : Val ty_xlenbits)
      (mwt : Term Σ0 (ty.bvec (mem_class_width ks)))
      (μ : Memory)
      (Hp : inst pterm ι = SyncVal pv)
      (Hmw : inst mwt ι =
               (SyncVal (words_app μ pv ks)
                : RelVal (ty.bvec (mem_class_width ks)))) :
    ([∗ list] k ∈ ks,
       interp_ptstomem (width := 4) (SyncVal (bv.add pv (bv.of_N k)))
         (SyncVal (get_word μ (bv.add pv (bv.of_N k)))))
    ⊢ asn.interpret
        (gen_mem_cells_class_bytes ks (fun k j => byte_addr_rel pterm k j) mwt) ι.
  Proof.
    generalize dependent mwt. induction ks as [|k r IH]; intros mwt Hmw.
    - iIntros "_". done.
    - rewrite big_sepL_cons. iIntros "[Hhead Hrest]".
      cbn [gen_mem_cells_class_bytes asn.interpret]. iSplitL "Hhead".
      + cbn. rewrite Hp. cbn [words_app] in Hmw. rewrite Hmw.
        unfold bop.evalRel, uop.evalRel; cbn.
        rewrite !bv.take_app.
        rewrite <- !bv.of_N_add.
        rewrite !bv.add_assoc.
        iApply ptstomem4_split_bytes_sync. iExact "Hhead".
      + assert (Hd : inst (term_unop (uop.bvdrop xlenbits) mwt) ι
                     = (SyncVal (words_app μ pv r)
                        : RelVal (ty.bvec (mem_class_width r)))).
        { cbn. rewrite Hmw. cbn [words_app].
          unfold uop.evalRel; cbn. rewrite bv.drop_app. reflexivity. }
        iApply (IH _ Hd). iExact "Hrest".
  Qed.

  (* Class wrappers, mirroring gen_mem_{priv,pub}_class_ks_intro above. *)
  Lemma gen_mem_priv_class_ks_bytes_intro `{sailGS2 Σ} (ks : list N)
      (pv : Val ty_xlenbits) (va : RelVal ty_xlenbits) (μ1 μ2 : Memory) :
    ([∗ list] k ∈ ks,
       interp_ptstomem (width := 4) (SyncVal (bv.add pv (bv.of_N k)))
         (NonSyncVal (get_word μ1 (bv.add pv (bv.of_N k)))
                     (get_word μ2 (bv.add pv (bv.of_N k)))))
    ⊢ asn.interpret (gen_mem_priv_class_ks_bytes ks)
        ([env].["p"∷ty_xlenbits ↦ SyncVal pv].["a"∷ty_xlenbits ↦ va]).
  Proof.
    destruct ks as [|k r].
    - iIntros "_". done.
    - cbn [gen_mem_priv_class_ks_bytes asn.interpret]. iIntros "H".
      iExists (NonSyncVal (words_app μ1 pv (cons k r)) (words_app μ2 pv (cons k r))).
      iApply gen_mem_cells_class_bytes_intro; [reflexivity|reflexivity|iExact "H"].
  Qed.

  Lemma gen_mem_pub_class_ks_bytes_intro `{sailGS2 Σ} (ks : list N)
      (pv : Val ty_xlenbits) (va : RelVal ty_xlenbits) (μ : Memory) :
    ([∗ list] k ∈ ks,
       interp_ptstomem (width := 4) (SyncVal (bv.add pv (bv.of_N k)))
         (SyncVal (get_word μ (bv.add pv (bv.of_N k)))))
    ⊢ asn.interpret (gen_mem_pub_class_ks_bytes ks)
        ([env].["p"∷ty_xlenbits ↦ SyncVal pv].["a"∷ty_xlenbits ↦ va]).
  Proof.
    destruct ks as [|k r].
    - iIntros "_". done.
    - cbn [gen_mem_pub_class_ks_bytes asn.interpret]. iIntros "H".
      iExists (SyncVal (words_app μ pv (cons k r))).
      iSplitL "H".
      + iApply gen_mem_cells_class_bytes_intro_sync;
          [reflexivity|reflexivity|iExact "H"].
      + iPureIntro. cbn. first [exact I | done].
  Qed.

  (* ---------------------------------------------------------------------- *)
  (* Splitting the resource list by class -- the last structural piece of the *)
  (* classed bridge.  gen_mem_pre_rel_classed groups its cells by publicness  *)
  (* while interp_mem_with_public_memory is a big_opL in SPEC order, so the   *)
  (* resources must be re-associated into pinned ++ public ++ private.        *)
  (*                                                                        *)
  (* This is provable only because that big_opL's body does NOT depend on the *)
  (* index: Iris's big_opL_permutation applies to `λ _ : nat, f` exactly.      *)
  (* ---------------------------------------------------------------------- *)
  Lemma three_way_perm {A} (p q : A -> bool) (l : list A) :
    l ≡ₚ List.filter (fun x => negb (p x)) l
      ++ List.filter (fun x => andb (p x) (q x)) l
      ++ List.filter (fun x => andb (p x) (negb (q x))) l.
  Proof.
    induction l as [|a l IH]; [reflexivity|].
    cbn. destruct (p a) eqn:Hp; destruct (q a) eqn:Hq; cbn.
    (* Permutation_cons_app is the exact shape here; `rewrite
       Permutation_middle` matches an UNINTENDED instance and leaves an
       unprovable goal. *)
    - now apply Permutation_cons_app.
    - rewrite app_assoc. apply Permutation_cons_app. rewrite <- app_assoc. exact IH.
    - now apply perm_skip.
    - now apply perm_skip.
  Qed.

  (* Generic and reusable: split a big_sepL three ways by two booleans. *)
  Lemma big_sepL_three_way {PROP : bi} {A} (p q : A -> bool) (Φ : A -> PROP)
      (l : list A) :
    ([∗ list] x ∈ l, Φ x)
    ⊢ ([∗ list] x ∈ List.filter (fun x => negb (p x)) l, Φ x)
      ∗ ([∗ list] x ∈ List.filter (fun x => andb (p x) (q x)) l, Φ x)
      ∗ ([∗ list] x ∈ List.filter (fun x => andb (p x) (negb (q x))) l, Φ x).
  Proof.
    rewrite (big_opL_permutation Φ l _ (three_way_perm p q l)).
    rewrite !big_sepL_app. done.
  Qed.

  (* The resource-level instance.  big_sepL_fmap moves the map inside so the
     filters stay on the ORIGINAL spec list -- doing it the other way round
     would additionally require filter/map commutation. *)
  Lemma interp_mem_partition `{sailGS2 Σ} (μ1 μ2 : Memory)
      (specs : list mem_cell) :
    interp_mem_with_public_memory μ1 μ2 (specs)
    ⊢ interp_mem_with_public_memory μ1 μ2
        ((List.filter (fun s => negb (mem_full_is_exist s)) specs))
      ∗ interp_mem_with_public_memory μ1 μ2
        ((List.filter (fun s => andb (mem_full_is_exist s) (mem_full_is_pub s)) specs))
      ∗ interp_mem_with_public_memory μ1 μ2
        ((List.filter (fun s => andb (mem_full_is_exist s) (negb (mem_full_is_pub s))) specs)).
  Proof.
    unfold interp_mem_with_public_memory.
    apply (big_sepL_three_way mem_full_is_exist mem_full_is_pub).
  Qed.

  (* ---------------------------------------------------------------------- *)
  (* Bridging the two FILTER LEVELS.  interp_mem_partition filters at the    *)
  (* mem_cell level, on `map (concretize_mem ia) specs`; the classed     *)
  (* precondition filters at the mem_spec_rel level, on `specs`.  The two     *)
  (* classifications agree under concretize_mem (it sends PVExist to None,    *)
  (* PVConst/PVBaseOff to Some _, and copies the publicness bit), so the      *)
  (* filters commute with the map.                                           *)
  (*                                                                        *)
  (* interp_mem_partition itself dodges filter/map commutation via            *)
  (* big_sepL_fmap; it is unavoidable here, at the spec-level boundary.       *)
  (* ---------------------------------------------------------------------- *)
  Lemma concretize_mem_is_exist (ia : N) (s : mem_spec_rel) :
    mem_full_is_exist (concretize_mem ia s) = mem_spec_is_exist s.
  Proof. destruct s as [k sp]; destruct sp; reflexivity. Qed.

  Lemma concretize_mem_is_pub (ia : N) (s : mem_spec_rel) :
    mem_full_is_pub (concretize_mem ia s) = mem_spec_is_pub s.
  Proof. destruct s as [k sp]; destruct sp; reflexivity. Qed.

  (* Generic in the predicate pair, so the three class filters below are one
     line each.  NOTE `cbn [List.map]` rather than `cbn [map]`: the bare name
     is ambiguous here (Ltac2's List.map is in scope) and a one-element delta
     flag `[map]` is a PARSE error, "[smart_global] expected after '['" --
     while `[map List.filter]` happens to parse.  Qualify it. *)
  Lemma filter_map_concretize_mem (ia : N)
      (P : mem_spec_rel -> bool) (Q : mem_cell -> bool)
      (HPQ : forall s, Q (concretize_mem ia s) = P s)
      (specs : list mem_spec_rel) :
    map (concretize_mem ia) (List.filter P specs)
    = List.filter Q (map (concretize_mem ia) specs).
  Proof.
    induction specs as [|s r IH]; [reflexivity|].
    cbn [map List.filter]. rewrite HPQ. destruct (P s).
    - cbn [List.map]. f_equal. exact IH.
    - exact IH.
  Qed.

  (* The three instances, one per class of gen_mem_pre_rel_classed.  Two
     separate `rewrite`s rather than `rewrite A, B` -- the comma form is a
     parse error in this file's notation environment. *)
  Lemma filter_pinned_concretize (ia : N) (specs : list mem_spec_rel) :
    map (concretize_mem ia) (List.filter (fun s => negb (mem_spec_is_exist s)) specs)
    = List.filter (fun s => negb (mem_full_is_exist s)) (map (concretize_mem ia) specs).
  Proof.
    apply filter_map_concretize_mem. intros s. now rewrite concretize_mem_is_exist.
  Qed.

  Lemma filter_pub_concretize (ia : N) (specs : list mem_spec_rel) :
    map (concretize_mem ia)
      (List.filter (fun s => andb (mem_spec_is_exist s) (mem_spec_is_pub s)) specs)
    = List.filter (fun s => andb (mem_full_is_exist s) (mem_full_is_pub s))
        (map (concretize_mem ia) specs).
  Proof.
    apply filter_map_concretize_mem. intros s.
    rewrite concretize_mem_is_exist. rewrite concretize_mem_is_pub. reflexivity.
  Qed.

  Lemma filter_priv_concretize (ia : N) (specs : list mem_spec_rel) :
    map (concretize_mem ia)
      (List.filter (fun s => andb (mem_spec_is_exist s) (negb (mem_spec_is_pub s))) specs)
    = List.filter (fun s => andb (mem_full_is_exist s) (negb (mem_full_is_pub s)))
        (map (concretize_mem ia) specs).
  Proof.
    apply filter_map_concretize_mem. intros s.
    rewrite concretize_mem_is_exist. rewrite concretize_mem_is_pub. reflexivity.
  Qed.

  (* Restricting to the PINNED class does not change the required initial
     memory: gen_init_mem is an omap that already drops every None entry, and
     concretize_mem sends exactly the PVExist (i.e. non-pinned) entries to
     None.  This is what lets gen_implpre_mem be reused for the pinned group
     with the caller's unfiltered declare_init_memory hypotheses. *)
  Lemma gen_init_mem_filter_pinned (ia : N) (specs : list mem_spec_rel) :
    gen_init_mem (map (concretize_mem ia)
      (List.filter (fun s => negb (mem_spec_is_exist s)) specs))
    = gen_init_mem (map (concretize_mem ia) specs).
  Proof.
    induction specs as [|[k sp] r IH]; [reflexivity|].
    (* gen_init_mem must be unfolded in the IH too, or `rewrite IH` finds no
       subterm once the goal's copy has been reduced to its omap. *)
    unfold gen_init_mem in *.
    destruct sp;
      cbn [List.map List.filter mem_spec_is_exist negb concretize_mem omap list_omap];
      rewrite IH; reflexivity.
  Qed.

  (* ---------------------------------------------------------------------- *)
  (* Per-group resource conversion: one class's slice of                     *)
  (* interp_mem_with_public_memory, in the [∗ list] over KEYS form that       *)
  (* gen_mem_{pub,priv}_class_ks_intro consume.                              *)
  (*                                                                        *)
  (* Only the publicness hypothesis is needed -- interp_mem_with_public_memory *)
  (* branches on the pub bit and ignores the value slot entirely, so nothing   *)
  (* here has to know the group is PVExist.  bv.of_N_add relates              *)
  (* concretize_mem's `of_N (ia + k)` to the wrappers' `add (of_N ia)          *)
  (* (of_N k)`, exactly as in gen_mem_pre_rel_concretize.                     *)
  (* ---------------------------------------------------------------------- *)
  Lemma interp_mem_group_priv `{sailGS2 Σ} (μ1 μ2 : Memory) (ia : N)
      (G : list mem_spec_rel)
      (Hpriv : forall s, In s G -> mem_spec_is_pub s = false) :
    interp_mem_with_public_memory μ1 μ2
      ((map (concretize_mem ia) G))
    ⊢ [∗ list] k ∈ mem_rel_keys G,
        interp_ptstomem (width := 4)
          (SyncVal (bv.add (bv.of_N ia) (bv.of_N k)))
          (NonSyncVal (get_word μ1 (bv.add (bv.of_N ia) (bv.of_N k)))
                      (get_word μ2 (bv.add (bv.of_N ia) (bv.of_N k)))).
  Proof.
    revert Hpriv. induction G as [|s G' IH]; intros Hpriv.
    - done.
    - destruct s as [k sp].
      assert (Hp : mem_spec_is_pub (k, sp) = false) by (apply Hpriv; now left).
      cbn [List.map mem_rel_keys concretize_mem].
      unfold interp_mem_with_public_memory. cbn [big_opL].
      unfold cell_pub, cell_addr. cbn [fst snd].
      destruct sp as [| |pv]; [|discriminate|]; cbn [val_spec_map];
        (iIntros "[Hh Ht]"; iSplitL "Hh";
         [ rewrite bv.of_N_add; iExact "Hh"
         | iApply IH; [ intros s Hs; apply Hpriv; now right | iExact "Ht" ] ]).
  Qed.

  (* Public twin.  Note the value is get_word μ1 on BOTH sides -- that is what
     interp_mem_with_public_memory's public branch hands out, and it is why the
     SyncVal cells lemma (and hence a provable secLeakvar) is available here. *)
  Lemma interp_mem_group_pub `{sailGS2 Σ} (μ1 μ2 : Memory) (ia : N)
      (G : list mem_spec_rel)
      (Hpub : forall s, In s G -> mem_spec_is_pub s = true) :
    interp_mem_with_public_memory μ1 μ2
      ((map (concretize_mem ia) G))
    ⊢ [∗ list] k ∈ mem_rel_keys G,
        interp_ptstomem (width := 4)
          (SyncVal (bv.add (bv.of_N ia) (bv.of_N k)))
          (SyncVal (get_word μ1 (bv.add (bv.of_N ia) (bv.of_N k)))).
  Proof.
    revert Hpub. induction G as [|s G' IH]; intros Hpub.
    - done.
    - destruct s as [k sp].
      assert (Hp : mem_spec_is_pub (k, sp) = true) by (apply Hpub; now left).
      cbn [List.map mem_rel_keys concretize_mem].
      unfold interp_mem_with_public_memory. cbn [big_opL].
      unfold cell_pub, cell_addr. cbn [fst snd].
      destruct sp as [| |pv]; [discriminate| |discriminate]; cbn [val_spec_map].
      iIntros "[Hh Ht]". iSplitL "Hh".
      + rewrite bv.of_N_add. iExact "Hh".
      + iApply IH; [ intros s Hs; apply Hpub; now right | iExact "Ht" ].
  Qed.

  (* interp_mem_partition restated with the filters at the mem_spec_rel level,
     which is where gen_mem_pre_rel_classed puts them. *)
  Lemma interp_mem_partition_rel `{sailGS2 Σ} (μ1 μ2 : Memory) (ia : N)
      (specs : list mem_spec_rel) :
    interp_mem_with_public_memory μ1 μ2
      ((map (concretize_mem ia) specs))
    ⊢ interp_mem_with_public_memory μ1 μ2
        ((map (concretize_mem ia)
           (List.filter (fun s => negb (mem_spec_is_exist s)) specs)))
      ∗ interp_mem_with_public_memory μ1 μ2
        ((map (concretize_mem ia)
           (List.filter (fun s => andb (mem_spec_is_exist s) (mem_spec_is_pub s)) specs)))
      ∗ interp_mem_with_public_memory μ1 μ2
        ((map (concretize_mem ia)
           (List.filter (fun s => andb (mem_spec_is_exist s) (negb (mem_spec_is_pub s))) specs))).
  Proof.
    rewrite filter_pinned_concretize.
    rewrite filter_pub_concretize.
    rewrite filter_priv_concretize.
    apply interp_mem_partition.
  Qed.

  (* Once-and-for-all ImplPre for the memory portion of gen_contract:
     converts interp_mem_with_public_memory μ1 μ2 (specs)
     into asn.interpret (gen_mem_pre specs) ι. *)
  Lemma gen_implpre_mem `{sailGS2 Σ}
      (specs : list mem_cell) (μ1 μ2 : Memory)
      {Σ0} (ι : Valuation (Σ0 ▻ "a"∷ty_xlenbits))
      (HInitMem1 : declare_init_memory μ1 (gen_init_mem specs))
      (HInitMem2 : declare_init_memory μ2 (gen_init_mem specs)) :
    interp_mem_with_public_memory μ1 μ2 (specs) ⊢
    asn.interpret (gen_mem_pre specs) ι.
  Proof.
    iInduction specs as [|[n sp] rest] "IH"
        forall (μ1 μ2 HInitMem1 HInitMem2).
    - iIntros "_". done.
    - unfold interp_mem_with_public_memory. cbn [big_opL].
      iIntros "[Hhead Hrest]".
      cbn [gen_mem_pre List.fold_right asn.interpret].
      iSplitL "Hhead".
      { iApply gen_mem_asn_of_ptstomem.
        - intros v Hv. cbn [snd] in Hv. subst sp.
          unfold declare_init_memory, gen_init_mem in HInitMem1.
          cbn [base.omap list_omap] in HInitMem1.
          apply Forall_inv in HInitMem1. exact HInitMem1.
        - intros v Hv. cbn [snd] in Hv. subst sp.
          unfold declare_init_memory, gen_init_mem in HInitMem2.
          cbn [base.omap list_omap] in HInitMem2.
          apply Forall_inv in HInitMem2. exact HInitMem2.
        - iExact "Hhead". }
      iApply ("IH" $! μ1 μ2 with "[%] [%] Hrest").
      * eapply declare_init_mem_tail. exact HInitMem1.
      * eapply declare_init_mem_tail. exact HInitMem2.
  Qed.

```

## case_study/RiscvPmp/CFGVer/EndToEnd.v (lines 1429-1745)

```coq
  (* ------------------------------------------------------------------ *)
  (* cfg_instrs_endToEnd_with_memory                                     *)
  (* Like cfg_instrs_endToEnd, but also passes data memory ownership     *)
  (* to ImplPre via interp_mem_with_public_memory.                       *)
  (* data_specs describes the data words at init_addr + 4*|instrs| + …  *)
  (* (contiguous layout immediately after the instruction region).       *)
  (* ------------------------------------------------------------------ *)
    Lemma cfg_instrs_endToEnd_with_memory
        {γ1 γ2 γ1' : RegStore} {μ1 μ2 μ1' : Memory}
        {instrs} exit_addr n ws_instrs {R} {ι : Valuation R}
        public_registers
        (HpubReg : declare_public_registers γ1 γ2 public_registers)
        data_specs
        (HpubMem : declare_public_memory μ1 μ2 (gen_public_addrs data_specs))
        (contract : @CFGVerifierContract R)
        (* THE CONTRACT, VALID -- sealed (PLAN-valid-blk-annot.md Phase 4): no
           annotated list, no raw VC, no block premise at this level. *)
        (valid_contract : ValidCFGVerifierContract contract)
        (contractInstrs : cfg_instrs contract = instrs)
        (init_addr : N)
        (contractPlacement : inst (T := fun Σ => Term Σ ty_xlenbits) (cfg_placement contract) ι
                          = ty.SyncVal (@bv.of_N xlenbits init_addr))
        (HexitFaith : etable_rel (w := wlctx R)
                         (ty.SyncVal (bv.of_N exit_addr)) (cfg_exit contract) ι)
        (HDataAddrs : ∀ i spec, data_specs !! i = Some spec →
            spec.1 = (init_addr + 4 * N.of_nat (length instrs)
                      + 4 * N.of_nat i)%N)
        (ImplPre : forall `{sailGS2 Σ},
            interp_gprs_with_public_registers γ1 γ2 (pub_regs_sig public_registers) ∗
            interp_mem_with_public_memory μ1 μ2 data_specs ∗
            cur_privilege ↦ᵣ ty.SyncVal Machine ∗
            interp_inv_constant_time -∗
            asn.interpret (extend_to_minimal_pre (cfg_precondition contract))
              ι.["a"∷ty_xlenbits ↦ SyncVal (bv.of_N init_addr)]) :
        (init_addr + 4 * N.of_nat (length instrs) +
         4 * N.of_nat (length data_specs) < lenAddr)%N →
        mem_has_instrs μ1 (bv.of_N init_addr) ws_instrs instrs →
        mem_has_instrs μ2 (bv.of_N init_addr) ws_instrs instrs →
        RiscvPmpProgram.read_register γ1 cur_privilege = Machine →
        RiscvPmpProgram.read_register γ2 cur_privilege = Machine →
        RiscvPmpProgram.read_register γ1 pc = bv.of_N init_addr →
        RiscvPmpProgram.read_register γ2 pc = bv.of_N init_addr →
        ⟨ γ1, μ1 ⟩ -(atPc exit_addr, n)->* ⟨ γ1', μ1' ⟩ →
        leakage_trace μ1 = leakage_trace μ2 →
        ∃ γ2' μ2',
          ⟨ γ2, μ2 ⟩ -(atPc exit_addr, n)->* ⟨ γ2', μ2' ⟩ ∧
          leakage_trace μ1' = leakage_trace μ2'.
    Proof.
      intros Hlen.
      refine (@cfg_instrs_endToEnd_gen γ1 γ2 γ1' μ1 μ2 μ1' instrs exit_addr n ws_instrs R ι
                public_registers HpubReg data_specs HpubMem contract valid_contract
                contractInstrs init_addr contractPlacement HexitFaith
                (contig_data_layout init_addr instrs data_specs Hlen HDataAddrs) ImplPre _).
      lia.
    Qed.

  (* gen_contract_noninterferent_param is defined further down, with the other
     thin delegations, after the unified pair gen_contract_noninterferent_u /
     _u_simple that they all delegate to (PLAN-unify-generators.md stage 3b). *)

  Lemma gen_pre_rel_concretize `{sailGS2 Σ}
      (reg_specs : list reg_spec_rel) (ia : N) (va : RelVal ty_xlenbits) :
    asn.interpret (gen_pre_rel reg_specs)
      ([env].["p"∷ty_xlenbits ↦ SyncVal (bv.of_N ia)].["a"∷ty_xlenbits ↦ va])
    = asn.interpret (gen_pre (map (concretize_reg ia) reg_specs))
      ([env].["p"∷ty_xlenbits ↦ SyncVal (bv.of_N ia)].["a"∷ty_xlenbits ↦ va]).
  Proof.
    induction reg_specs as [|[r sp] rest IH]; [reflexivity|].
    cbn [gen_pre_rel gen_pre map List.fold_right].
    cbn [asn.interpret]. f_equal; [|exact IH].
    destruct sp as [| |[v|k]]; cbn.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - unfold asn_regidx_pts.
      destruct (reg_convert r) as [reg|]; cbn; [|reflexivity].
      rewrite <- bv.of_N_add. reflexivity.
  Qed.

  Lemma gen_mem_pre_rel_concretize `{sailGS2 Σ}
      (mem_specs : list mem_spec_rel) (ia : N) (va : RelVal ty_xlenbits) :
    asn.interpret (gen_mem_pre_rel mem_specs)
      ([env].["p"∷ty_xlenbits ↦ SyncVal (bv.of_N ia)].["a"∷ty_xlenbits ↦ va])
    = asn.interpret (gen_mem_pre (map (concretize_mem ia) mem_specs))
      ([env].["p"∷ty_xlenbits ↦ SyncVal (bv.of_N ia)].["a"∷ty_xlenbits ↦ va]).
  Proof.
    induction mem_specs as [|[k sp] rest IH]; [reflexivity|].
    cbn [gen_mem_pre_rel gen_mem_pre map List.fold_right].
    cbn [asn.interpret]. f_equal; [|exact IH].
    destruct sp as [| |[v|k2]]; cbn.
    3: { rewrite <- ?bv.of_N_add. reflexivity. }
    3: { rewrite <- ?bv.of_N_add. reflexivity. }
    all: cbn [ty.valToRelVal]; rewrite bv.of_N_add; reflexivity.
  Qed.

  (* ---------------------------------------------------------------------- *)
  (* CLASSED memory ImplPre (PLAN-classed-existentials.md Phase 3, step 2).   *)
  (*                                                                        *)
  (* The counterpart of gen_implpre_mem for gen_mem_pre_rel_classed.  Unlike   *)
  (* the _rel path there is NO concretize rewrite to lean on -- see the note   *)
  (* at gen_mem_pre_rel_classed in GenContract.v on why no concrete classed    *)
  (* builder can exist (the two sides' existential widths agree only           *)
  (* propositionally) -- so this attacks the rel assertion directly:            *)
  (*                                                                        *)
  (*   interp_mem_partition_rel  splits the resources three ways,              *)
  (*   gen_implpre_mem           handles the PINNED group (via the concretize   *)
  (*                             rewrite, which IS available for that group),  *)
  (*   interp_mem_group_{pub,priv} + gen_mem_{pub,priv}_class_ks_intro          *)
  (*                             handle the two grouped-existential classes.   *)
  (* ---------------------------------------------------------------------- *)
  Lemma gen_implpre_mem_class `{sailGS2 Σ}
      (specs : list mem_spec_rel) (ia : N) (μ1 μ2 : Memory)
      (va : RelVal ty_xlenbits)
      (HInitMem1 : declare_init_memory μ1 (gen_init_mem (map (concretize_mem ia) specs)))
      (HInitMem2 : declare_init_memory μ2 (gen_init_mem (map (concretize_mem ia) specs))) :
    interp_mem_with_public_memory μ1 μ2
      ((map (concretize_mem ia) specs))
    ⊢ asn.interpret (gen_mem_pre_rel_classed specs)
        ([env].["p"∷ty_xlenbits ↦ SyncVal (bv.of_N ia)].["a"∷ty_xlenbits ↦ va]).
  Proof.
    assert (Hpin1 : declare_init_memory μ1 (gen_init_mem (map (concretize_mem ia)
              (List.filter (fun s => negb (mem_spec_is_exist s)) specs)))).
    { rewrite gen_init_mem_filter_pinned. exact HInitMem1. }
    assert (Hpin2 : declare_init_memory μ2 (gen_init_mem (map (concretize_mem ia)
              (List.filter (fun s => negb (mem_spec_is_exist s)) specs)))).
    { rewrite gen_init_mem_filter_pinned. exact HInitMem2. }
    iIntros "H".
    iDestruct (interp_mem_partition_rel with "H") as "(Hpin & Hpub & Hpriv)".
    unfold gen_mem_pre_rel_classed. cbn [asn.interpret].
    iSplitL "Hpin".
    { rewrite gen_mem_pre_rel_concretize.
      iApply (gen_implpre_mem (map (concretize_mem ia)
                (List.filter (fun s => negb (mem_spec_is_exist s)) specs)) _ Hpin1 Hpin2).
      iExact "Hpin". }
    iSplitL "Hpub".
    { unfold gen_mem_pub_class_rel.
      iApply (gen_mem_pub_class_ks_intro _ (bv.of_N ia) va μ1).
      iApply (interp_mem_group_pub μ1 μ2 ia _).
      - intros s Hs. apply filter_In in Hs. destruct Hs as [_ Hf].
        destruct (andb_prop _ _ Hf) as [_ Hb]. exact Hb.
      - iExact "Hpub". }
    unfold gen_mem_priv_class_rel.
    iApply (gen_mem_priv_class_ks_intro _ (bv.of_N ia) va μ1 μ2).
    iApply (interp_mem_group_priv μ1 μ2 ia _).
    - intros s Hs. apply filter_In in Hs. destruct Hs as [_ Hf].
      destruct (andb_prop _ _ Hf) as [_ Hb]. apply negb_true_iff. exact Hb.
    - iExact "Hpriv".
  Qed.

  (* ------------------------------------------------------------------ *)
  (* Byte-granular counterpart of gen_mem_pre_rel_concretize
     (PLAN-check-scalar-full.md §3): pure asn.interpret equality, no Iris.
     Each entry now needs FOUR address reconciliations (one per byte
     offset j = 0..3) instead of one. *)
  Lemma addr_reconcile (ia k j : N) :
    @bv.add xlenbits (bv.of_N ia) (bv.of_N (k+j)) = @bv.add xlenbits (bv.of_N (ia+k)) (bv.of_N j).
  Proof. rewrite bv.of_N_add. rewrite bv.of_N_add. f_equal. lia. Qed.

  Lemma gen_mem_pre_rel_bytes_concretize `{sailGS2 Σ}
      (mem_specs : list mem_spec_rel) (ia : N) (va : RelVal ty_xlenbits) :
    asn.interpret (gen_mem_pre_rel_bytes mem_specs)
      ([env].["p"∷ty_xlenbits ↦ SyncVal (bv.of_N ia)].["a"∷ty_xlenbits ↦ va])
    = asn.interpret (gen_mem_pre_bytes (map (concretize_mem ia) mem_specs))
      ([env].["p"∷ty_xlenbits ↦ SyncVal (bv.of_N ia)].["a"∷ty_xlenbits ↦ va]).
  Proof.
    induction mem_specs as [|[k sp] rest IH]; [reflexivity|].
    cbn [gen_mem_pre_rel_bytes gen_mem_pre_bytes map List.fold_right].
    cbn [asn.interpret]. f_equal; [|exact IH].
    destruct sp as [| |[v|k2]]; cbn.
    - rewrite (addr_reconcile ia k 0). rewrite (addr_reconcile ia k 1).
      rewrite (addr_reconcile ia k 2). rewrite (addr_reconcile ia k 3).
      reflexivity.
    - rewrite (addr_reconcile ia k 0). rewrite (addr_reconcile ia k 1).
      rewrite (addr_reconcile ia k 2). rewrite (addr_reconcile ia k 3).
      reflexivity.
    - rewrite (addr_reconcile ia k 0). rewrite (addr_reconcile ia k 1).
      rewrite (addr_reconcile ia k 2). rewrite (addr_reconcile ia k 3).
      reflexivity.
    - rewrite (addr_reconcile ia k 0). rewrite (addr_reconcile ia k 1).
      rewrite (addr_reconcile ia k 2). rewrite (addr_reconcile ia k 3).
      rewrite bv.of_N_add. rewrite bv.of_N_add.
      reflexivity.
  Qed.

  (* Byte-granular counterpart of gen_implpre_mem: list-level induction over
     gen_implpre_mem_bytes's per-entry bridge gen_mem_asn_of_ptstomem_bytes. *)
  Lemma gen_implpre_mem_bytes `{sailGS2 Σ}
      (specs : list mem_cell) (μ1 μ2 : Memory)
      {Σ0} (ι : Valuation Σ0)
      (HInitMem1 : declare_init_memory μ1 (gen_init_mem specs))
      (HInitMem2 : declare_init_memory μ2 (gen_init_mem specs)) :
    interp_mem_with_public_memory μ1 μ2 (specs) ⊢
    asn.interpret (gen_mem_pre_bytes specs) ι.
  Proof.
    iInduction specs as [|[n sp] rest] "IH"
        forall (μ1 μ2 HInitMem1 HInitMem2).
    - iIntros "_". done.
    - unfold interp_mem_with_public_memory. cbn [big_opL].
      iIntros "[Hhead Hrest]".
      cbn [gen_mem_pre_bytes List.fold_right asn.interpret].
      iSplitL "Hhead".
      { iApply gen_mem_asn_of_ptstomem_bytes.
        - intros v Hv. cbn [snd] in Hv. subst sp.
          unfold declare_init_memory, gen_init_mem in HInitMem1.
          cbn [base.omap list_omap] in HInitMem1.
          apply Forall_inv in HInitMem1. exact HInitMem1.
        - intros v Hv. cbn [snd] in Hv. subst sp.
          unfold declare_init_memory, gen_init_mem in HInitMem2.
          cbn [base.omap list_omap] in HInitMem2.
          apply Forall_inv in HInitMem2. exact HInitMem2.
        - iExact "Hhead". }
      iApply ("IH" $! μ1 μ2 with "[%] [%] Hrest").
      * eapply declare_init_mem_tail. exact HInitMem1.
      * eapply declare_init_mem_tail. exact HInitMem2.
  Qed.

  (* Three-way-partition ImplPre for the BYTE-granular classed block
     (PLAN-unify-generators.md stage 2).  Byte twin of gen_implpre_mem_class:
     same partition, same pinned-group treatment, but the two grouped classes go
     through the _bytes class intros and the pinned group through
     gen_mem_pre_rel_bytes_concretize + gen_implpre_mem_bytes.

     Note gen_mem_pre_rel_bytes_classed names gen_mem_{pub,priv}_class_ks_bytes
     with mem_rel_keys inline, so unlike the word case there is no
     gen_mem_*_class_rel wrapper to unfold first. *)
  Lemma gen_implpre_mem_bytes_class `{sailGS2 Σ}
      (specs : list mem_spec_rel) (ia : N) (μ1 μ2 : Memory)
      (va : RelVal ty_xlenbits)
      (HInitMem1 : declare_init_memory μ1 (gen_init_mem (map (concretize_mem ia) specs)))
      (HInitMem2 : declare_init_memory μ2 (gen_init_mem (map (concretize_mem ia) specs))) :
    interp_mem_with_public_memory μ1 μ2
      ((map (concretize_mem ia) specs))
    ⊢ asn.interpret (gen_mem_pre_rel_bytes_classed specs)
        ([env].["p"∷ty_xlenbits ↦ SyncVal (bv.of_N ia)].["a"∷ty_xlenbits ↦ va]).
  Proof.
    assert (Hpin1 : declare_init_memory μ1 (gen_init_mem (map (concretize_mem ia)
              (List.filter (fun s => negb (mem_spec_is_exist s)) specs)))).
    { rewrite gen_init_mem_filter_pinned. exact HInitMem1. }
    assert (Hpin2 : declare_init_memory μ2 (gen_init_mem (map (concretize_mem ia)
              (List.filter (fun s => negb (mem_spec_is_exist s)) specs)))).
    { rewrite gen_init_mem_filter_pinned. exact HInitMem2. }
    iIntros "H".
    iDestruct (interp_mem_partition_rel with "H") as "(Hpin & Hpub & Hpriv)".
    unfold gen_mem_pre_rel_bytes_classed. cbn [asn.interpret].
    iSplitL "Hpin".
    { rewrite gen_mem_pre_rel_bytes_concretize.
      iApply (gen_implpre_mem_bytes (map (concretize_mem ia)
                (List.filter (fun s => negb (mem_spec_is_exist s)) specs)) _ Hpin1 Hpin2).
      iExact "Hpin". }
    iSplitL "Hpub".
    { iApply (gen_mem_pub_class_ks_bytes_intro _ (bv.of_N ia) va μ1).
      iApply (interp_mem_group_pub μ1 μ2 ia _).
      - intros s Hs. apply filter_In in Hs. destruct Hs as [_ Hf].
        destruct (andb_prop _ _ Hf) as [_ Hb]. exact Hb.
      - iExact "Hpub". }
    iApply (gen_mem_priv_class_ks_bytes_intro _ (bv.of_N ia) va μ1 μ2).
    iApply (interp_mem_group_priv μ1 μ2 ia _).
    - intros s Hs. apply filter_In in Hs. destruct Hs as [_ Hf].
      destruct (andb_prop _ _ Hf) as [_ Hb]. apply negb_true_iff. exact Hb.
    - iExact "Hpriv".
  Qed.

  (* ===================================================================== *)
  (* THE UNIFIED BRIDGE (PLAN-unify-generators.md stage 3b).                *)
  (*                                                                        *)
  (* One noninterference bridge over gen_contract_u, carrying BOTH a         *)
  (* word-granular classed block and a byte-granular block.  This is the     *)
  (* generalisation the (now-deleted) gen_contract_noninterferent_rel_bytes'  *)
  (* own header comment asked for -- it fixed its word list to [] "to avoid   *)
  (* threading a big_sepL_app list-append split through the ImplPre proof    *)
  (* for a case nothing exercises", and said to generalise "if that need     *)
  (* ever arises".  Unifying the family is that need, so the split is done   *)
  (* here once, in interp_mem_app / gen_init_mem_app below.                  *)
  (*                                                                        *)
  (* The trusted side sees ONE data list, word_data ++ byte_data, matching   *)
  (* the concatenation gen_contract_rel_bytes already assumed on that side   *)
  (* (GenContract.v) -- so HDataAddrs' contiguous layout is unchanged, and    *)
  (* callers keep word cells first.                                          *)
  (* ===================================================================== *)

  (* Append split for the data resource.  interp_mem_with_public_memory is a
     big_sepL over the mapped list, so this is just map_app + big_sepL_app --
     the same shape big_sepL_three_way / interp_mem_partition already exploit
     for the three-way publicness split. *)
  Lemma interp_mem_app `{sailGS2 Σ} (μ1 μ2 : Memory) (A B : list mem_cell) :
    interp_mem_with_public_memory μ1 μ2 ((A ++ B))
    ⊢ interp_mem_with_public_memory μ1 μ2 (A)
      ∗ interp_mem_with_public_memory μ1 μ2 (B).
  Proof.
    unfold interp_mem_with_public_memory.
    rewrite big_sepL_app.
    done.
  Qed.

  (* gen_init_mem is a base.omap, which distributes over append; so the
     caller's single declare_init_memory hypothesis splits into one per block. *)
  (* stdpp already has omap_app; do NOT hand-roll the induction -- `cbn` rewrites
     `omap` to `list_omap` while the IH keeps it folded, so `rewrite IH` then fails
     with "found no subterm" (verified on a scratch probe). *)
  Lemma gen_init_mem_app (A B : list mem_cell) :
    gen_init_mem (A ++ B) = gen_init_mem A ++ gen_init_mem B.
  Proof. unfold gen_init_mem. apply omap_app. Qed.

  Lemma declare_init_mem_app (μ : Memory) (A B : list mem_cell) :
    declare_init_memory μ (gen_init_mem (A ++ B)) ->
    declare_init_memory μ (gen_init_mem A) /\ declare_init_memory μ (gen_init_mem B).
  Proof.
    unfold declare_init_memory.
    rewrite gen_init_mem_app.
    intros HF.
    apply Forall_app in HF.
    exact HF.
  Qed.




```

## case_study/RiscvPmp/CFGVer/EndToEnd.v (lines 1845-2135)

```coq
  Lemma gen_contract_noninterferent_u
      (reg_specs : list reg_spec_rel)
      (word_data : list mem_spec_rel)
      (byte_data : list mem_spec_rel)
      (instrs : list AST)
      (bound : N)
      (fuel : nat)
      (init_addr : N)
      (HND : NoDup (map reg_spec_idx (map (concretize_reg init_addr) reg_specs)))
      (HDataAddrs : ∀ i spec,
          ((map (concretize_mem init_addr) (word_data ++ byte_data))) !! i = Some spec →
          spec.1 = (init_addr + 4 * N.of_nat (length instrs)
                    + 4 * N.of_nat i)%N)
      (Hlen : (init_addr + 4 * N.of_nat (length instrs) +
               4 * N.of_nat (length (word_data ++ byte_data)) < lenAddr)%N)
      (Hbound : (init_addr + bound < lenAddr)%N)
      (* ANNOTATION-FREE since 2026-09-23.  The hint list, the strip equation
         and the block obligations are all SEALED inside
         ValidCFGVerifierContract; a caller supplies this in one line with
         `solve_valid <its own VC>` and never names a hint. *)
      (valid_contract : ValidCFGVerifierContract
          (gen_contract_u reg_specs word_data byte_data instrs
             bound fuel)) :
    (* THE EXIT is the fall-through, the only exit a gen_contract has
       (PLAN-exit-targets.md D7). *)
    ni_cells init_addr instrs (init_addr + 4 * N.of_nat (length instrs))
      (map (concretize_reg init_addr) reg_specs)
      (map (concretize_mem init_addr) (word_data ++ byte_data)).
  Proof.
    intros γ1 γ2 μ1 μ2 ws Hmem1 Hmem2 HpubReg HpubMem
      HInitReg1 HInitReg2 HInitMem1 HInitMem2
      γ1curpriv γ2curpriv γ1pc γ2pc Htrace n γ1' μ1' steps1.
    (* The exit term IS the concrete exit address at the bridge's valuation.
       This used to be HexitOffs, a caller-supplied premise relating a
       separate exit condition to every exit offset; it is now a fact about
       the generator, proved here once. *)
    assert (HexitFaith : etable_rel (w := wlctx ["p"∷ty_xlenbits])
      (ty.SyncVal (bv.of_N (init_addr + 4 * N.of_nat (length instrs))))
      (exit_of_off (term_var "p") (4 * N.of_nat (length instrs)))
      ([env].["p"∷ty_xlenbits ↦ SyncVal (bv.of_N init_addr)])).
    { rewrite <- bv.of_N_add. now apply etable_faith_exit_of_off. }
    (* Split the caller's single declare_init_memory pair, one per block. *)
    rewrite map_app in HInitMem1.
    rewrite map_app in HInitMem2.
    apply declare_init_mem_app in HInitMem1.
    apply declare_init_mem_app in HInitMem2.
    destruct HInitMem1 as [HInitMem1w HInitMem1b].
    destruct HInitMem2 as [HInitMem2w HInitMem2b].
    eapply (@cfg_instrs_endToEnd_with_memory γ1 γ2 γ1' μ1 μ2 μ1'
      instrs (init_addr + 4 * N.of_nat (length instrs)) n ws
      ["p"∷ty_xlenbits] ([env].["p"∷ty_xlenbits ↦ SyncVal (bv.of_N init_addr)])
      (gen_public_regs (map (concretize_reg init_addr) reg_specs)) HpubReg
      ((map (concretize_mem init_addr) (word_data ++ byte_data))) HpubMem
      (gen_contract_u reg_specs word_data byte_data instrs
         bound fuel)
      valid_contract eq_refl
      init_addr
      (* contractPlacement; contractInitAddr went with cfg_init_addr
         (PLAN-valid-blk-annot §8.2). *)
      eq_refl HexitFaith HDataAddrs).
    all: try eauto.
    2: { rewrite !length_map. exact Hlen. }
    intros Σ H.
    iIntros "(Hregs & Hmemdata & Hpriv & #Hinv)".
    cbn.
    iFrame "Hpriv #".
    iSplitL "".
    { iSplit; [iPureIntro | done]. cbn [ty.valToRelVal]. reflexivity. }
    iSplitL "".
    { iSplit; [iPureIntro | done]. unfold bv.unsigned.
      pose proof lenAddr_rep as Hexp.
      assert (Hib : (init_addr < bv.exp2 xlenbits)%N).
      { set (E := bv.exp2 xlenbits) in *; clearbody E. lia. }
      rewrite (bv.bin_of_N_small Hib). lia. }
    iSplitL "Hregs".
    { rewrite gen_pre_rel_concretize.
      iApply (gen_implpre (map (concretize_reg init_addr) reg_specs) _ HpubReg HND HInitReg1 HInitReg2).
      iExact "Hregs". }
    (* Now the two data blocks.  Split the resource the same way the
       hypotheses were split above, then hand each half to its own ImplPre.
       μ1/μ2 stay IMPLICIT in both gen_implpre_mem_* lemmas -- positional and
       μ-free is the only form that elaborates; passing them positionally reports
       "μ1 has type Memory while RelVal ty_xlenbits was expected", and the fully
       named form fails too (Coq's `(x := v)` accepts implicit names only).  See
       cfgver-endtoend-internals, "the CLASSED memory ImplPre". *)
    rewrite map_app.
    iDestruct (interp_mem_app with "Hmemdata") as "(Hword & Hbyte)".
    iSplitL "Hword".
    { iApply (gen_implpre_mem_class word_data init_addr _ HInitMem1w HInitMem2w).
      iExact "Hword". }
    (* Byte half now goes through the CLASSED ImplPre (stage 2), symmetrically
       with the word half above -- no concretize rewrite is needed, because
       gen_implpre_mem_bytes_class attacks the rel assertion directly for the same
       width-index reason gen_implpre_mem_class does. *)
    iApply (gen_implpre_mem_bytes_class byte_data init_addr _
              HInitMem1b HInitMem2b).
    iExact "Hbyte".
  Qed.

  (* ------------------------------------------------------------------- *)
  (* Thin delegations onto the unified pair above (stage 3b).  These keep    *)
  (* their callers unchanged -- all 13 Example/*Result.v proofs and every     *)
  (* end-theorem STATEMENT are byte-identical across this refactor -- and     *)
  (* they absorb the append/naming ritual that calling _u directly would     *)
  (* otherwise export to each call site.  Only TWO real implementations       *)
  (* remain: gen_contract_noninterferent_u and _u_simple.                     *)
  (* The three GENERAL bridges these replaced (_rel over gen_contract_rel,    *)
  (* _rel_classed, _rel_bytes) were deleted 2026-08-18 -- they had no callers *)
  (* once the _simple forms were re-pointed here.  (_rel is back, above,     *)
  (* since 2026-09-29, for the flat muladd with loop blocks.)                 *)
  (* ------------------------------------------------------------------- *)


  (* Parameterized-base noninterference bridge for a REGISTER-ONLY program
     (PLAN Phase 4.2).  Consumes the symbolic-base contract gen_contract_param
     (Σ = ["p"]); the symbolic VC is proved ONCE, uniformly in init_addr, and
     reused here for every concrete init_addr -- no per-address vm_compute.

     Two ancestors are gone, both 2026-08-18 (PLAN-unify-generators.md):
     stage 0 deleted the non-parametric gen_contract_noninterferent (over
     gen_contract at a literal base) as dead -- recover it from git history if a
     concrete-base end theorem is ever wanted.  Stage 1 replaced this lemma's own
     ~40-line copy of the cfg_instrs_endToEnd_with_memory + ImplPre ritual with a
     DELEGATION -- then to gen_contract_noninterferent_rel_classed, and since
     stage 3b straight to gen_contract_noninterferent_u (that intermediate bridge
     is now deleted).  It type-checks because, at word_data = byte_data = [],
     _rel_classed's conclusion
       noninterferent_strong .. (map (concretize_reg ia) rs_rel)
                                (map (concretize_mem ia) [])
     collapses to this one's: the memory list is [] definitionally, and the
     register list is reg_specs by map_concretize_reg_to_rel -- concretize_reg
     inverts reg_spec_to_rel at EVERY base, since a constant-value reg_spec is by
     construction base-independent.  That equation is not definitional for a
     variable list, which is why the proof opens by rewriting the goal into the
     concretized form rather than applying directly.

     Note there is no HDataAddrs premise any more (it quantified over the deleted
     mem_specs, and is vacuous at []), and Hlen lost its 4*|mem_specs| term. *)
  Lemma gen_contract_noninterferent_param
      (reg_specs : list reg_spec)
      (instrs : list AST)
      (fuel : nat)
      (init_addr : N)      (HND : NoDup (map reg_spec_idx reg_specs))
      (Hlen : (init_addr + 4 * N.of_nat (length instrs) < lenAddr)%N)
      (* ANNOTATION-FREE since 2026-09-23.  The hint list, the strip equation
         and the block obligations are all SEALED inside
         ValidCFGVerifierContract; a caller supplies this in one line with
         `solve_valid <its own VC>` and never names a hint. *)
      (valid_contract : ValidCFGVerifierContract
          (gen_contract_param reg_specs instrs fuel)) :
    ni_cells init_addr instrs (init_addr + 4 * N.of_nat (length instrs)) reg_specs [].
  Proof.
    rewrite <- (map_concretize_reg_to_rel init_addr reg_specs).
    (* Every data argument of _rel_classed is IMPLICIT (each occurs in some
       premise's type, under Set Implicit Arguments), so none may be passed
       POSITIONALLY -- doing so reports `"map reg_spec_to_rel reg_specs" has type
       "list reg_spec_rel" while it is expected to have type "NoDup (...)"`, i.e.
       the first argument is read as HND.  The `(name := v)` form is exactly what
       implicits accept.

       Three of them are NOT determined by the conclusion -- the data lists,
       fuel and bound -- so they are pinned here by name.  Pinning
       mem_specs is not optional: the conclusion's data slot is
       `map (concretize_mem init_addr) ?mem_specs` against our `[]`, and
       unification will NOT solve `map f ?l == []` (verified: it fails with
       "Unable to unify map S ?M = map S ?M with [] = []").  Given by name it goes
       through by CONVERSION instead, since `map f [] == []` definitionally.
       With all four pinned nothing floats, so the usual
       "discharge valid_contract FIRST" ordering hazard cannot arise and the
       premises may be discharged in order. *)
    eapply (gen_contract_noninterferent_u
              (word_data := []) (byte_data := [])
              (bound := (4 * N.of_nat (length instrs))%N) (fuel := fuel)).
    - rewrite map_concretize_reg_to_rel. exact HND.
    - intros i spec Hlk; cbn in Hlk; discriminate.
    - cbn. lia.
    - exact Hlen.
    - exact valid_contract.
  Qed.


  (* ---------------------------------------------------------------------- *)
  (* The `_simple` bridges.                                                *)
  (*                                                                        *)
  (* These used to specialise the general bridges to "no extra exit, the    *)
  (* standard pcOutOfInstrs_exitCond", discharging HexitOffs internally.    *)
  (* Since PLAN-exit-targets.md every generator has exactly ONE exit, the   *)
  (* fall-through, and no exit condition at all, so there is nothing left   *)
  (* to specialise: _param_simple is now an alias of _param, and the two    *)
  (* _rel ones are thin delegations onto _u.  The names are kept because    *)
  (* every Example/*Result.v calls them.                                    *)

  (* Register-only, straight-line (fall-through exit) programs. *)
  Lemma gen_contract_noninterferent_param_simple
      (reg_specs : list reg_spec) (instrs : list AST) (fuel : nat) (init_addr : N)
      (HND : NoDup (map reg_spec_idx reg_specs))
      (Hlen : (init_addr + 4 * N.of_nat (length instrs) < lenAddr)%N)
      (* ANNOTATION-FREE since 2026-09-23.  The hint list, the strip equation
         and the block obligations are all SEALED inside
         ValidCFGVerifierContract; a caller supplies this in one line with
         `solve_valid <its own VC>` and never names a hint. *)
      (valid_contract : ValidCFGVerifierContract
          (gen_contract_param reg_specs instrs fuel)) :
    ni_cells init_addr instrs (init_addr + 4 * N.of_nat (length instrs)) reg_specs [].
  Proof. exact (gen_contract_noninterferent_param HND Hlen valid_contract). Qed.


  (* Base-relative programs (possibly with data memory), straight-line exit, data
     block in CLASSED form.  HDataAddrs / Hlen / Hbound stay caller obligations --
     they depend on the actual data layout and base bound.
     The unclassed twin (gen_contract_noninterferent_rel_simple, over
     gen_contract_rel) was deleted 2026-08-18 as dead -- stage 0 of
     PLAN-unify-generators.md.  Its conclusion was byte-identical to this
     lemma's, which is why migrating an example to gen_contract_rel_classed was a
     one-identifier change in its Result file and did not move the trusted
     statement surface. *)
  Lemma gen_contract_noninterferent_rel_classed_simple
      (reg_specs : list reg_spec_rel) (mem_specs : list mem_spec_rel)
      (instrs : list AST) (bound : N) (fuel : nat) (init_addr : N)
      (HND : NoDup (map reg_spec_idx (map (concretize_reg init_addr) reg_specs)))
      (HDataAddrs : ∀ i spec,
          ((map (concretize_mem init_addr) mem_specs)) !! i = Some spec →
          spec.1 = (init_addr + 4 * N.of_nat (length instrs)
                    + 4 * N.of_nat i)%N)
      (Hlen : (init_addr + 4 * N.of_nat (length instrs) +
               4 * N.of_nat (length mem_specs) < lenAddr)%N)
      (Hbound : (init_addr + bound < lenAddr)%N)
      (* ANNOTATION-FREE since 2026-09-23.  The hint list, the strip equation
         and the block obligations are all SEALED inside
         ValidCFGVerifierContract; a caller supplies this in one line with
         `solve_valid <its own VC>` and never names a hint. *)
      (valid_contract : ValidCFGVerifierContract
          (gen_contract_rel_classed reg_specs mem_specs instrs
             bound fuel)) :
    ni_cells init_addr instrs (init_addr + 4 * N.of_nat (length instrs))
      (map (concretize_reg init_addr) reg_specs)
      (map (concretize_mem init_addr) mem_specs).
  Proof.
    (* Re-pointed at the unified bridge (stage 3b).  `A ++ [] = A` is NOT
       definitional for a variable list, so the goal is first rewritten into the
       append form _u concludes over; the premises then need the same rewrite
       back.  byte_data is named because unification cannot solve
       `map f ?l == []` (see the note in gen_contract_noninterferent_param). *)
    rewrite <- (app_nil_r mem_specs).
    eapply (gen_contract_noninterferent_u
              (byte_data := [])
              (bound := bound) (fuel := fuel)).
    - exact HND.
    - rewrite app_nil_r. exact HDataAddrs.
    - rewrite app_nil_r. exact Hlen.
    - exact Hbound.
    - exact valid_contract.
  Qed.


  (* Byte-granular data block -- mirrors gen_contract_noninterferent_rel_classed_simple. *)
  Lemma gen_contract_noninterferent_rel_bytes_simple
      (reg_specs : list reg_spec_rel) (byte_mem_specs : list mem_spec_rel)
      (instrs : list AST) (bound : N) (fuel : nat) (init_addr : N)
      (HND : NoDup (map reg_spec_idx (map (concretize_reg init_addr) reg_specs)))
      (HDataAddrs : ∀ i spec,
          ((map (concretize_mem init_addr) byte_mem_specs)) !! i = Some spec →
          spec.1 = (init_addr + 4 * N.of_nat (length instrs)
                    + 4 * N.of_nat i)%N)
      (Hlen : (init_addr + 4 * N.of_nat (length instrs) +
               4 * N.of_nat (length byte_mem_specs) < lenAddr)%N)
      (Hbound : (init_addr + bound < lenAddr)%N)
      (* ANNOTATION-FREE since 2026-09-23.  The hint list, the strip equation
         and the block obligations are all SEALED inside
         ValidCFGVerifierContract; a caller supplies this in one line with
         `solve_valid <its own VC>` and never names a hint. *)
      (valid_contract : ValidCFGVerifierContract
          (gen_contract_rel_bytes reg_specs [] byte_mem_specs instrs
             bound fuel)) :
    ni_cells init_addr instrs (init_addr + 4 * N.of_nat (length instrs))
      (map (concretize_reg init_addr) reg_specs)
      (map (concretize_mem init_addr) byte_mem_specs).
  Proof.
    (* Re-pointed at the unified bridge (stage 3b).  Here word_data := [] and
       `[] ++ B` DOES reduce to B, so no goal rewrite is needed -- only the naming
       of word_data, since unification cannot solve `map f ?l == []`. *)
    eapply (gen_contract_noninterferent_u
              (word_data := [])
              (bound := bound) (fuel := fuel)).
    - exact HND.
    - exact HDataAddrs.
    - exact Hlen.
    - exact Hbound.
    - exact valid_contract.
  Qed.

```
