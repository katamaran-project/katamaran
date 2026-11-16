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

(* ======================================================================== *)
(* CFGVer/Verifier.v — the SYMBOLIC CFG executor.                           *)
(*                                                                          *)
(* Defines safeE and Section Symbolic: sexec_cfg_addr and                   *)
(* scfg_verification_condition — address-indexed lookup (each step fetches  *)
(* the instr at PC/bytes_per_instr rather than advancing linearly, so       *)
(* backward and forward jumps both work), ONE exit term (execution stops  *)
(* when the pc IS the exit, except at the entry step; see `first`), and a   *)
(* fuel bound making the executor total.                                    *)
(*                                                                          *)
(* DELIBERATELY Iris-free. The concrete mirror (Section Shallow), the       *)
(* relational bridge (Section Relational, rexec_cfg_addr + RefineCompat)    *)
(* and the soundness scaffolding (Section Soundness, ptsto_instrs) all need *)
(* the binary Iris model and the shallow/refine executors, so they live in  *)
(* VerifierRel.v. Downstream, only Contracts.v needs this file (for safeE   *)
(* and scfg_verification_condition) — which is what keeps the examples off  *)
(* the Iris stack. DON'T re-add an Iris/Shallow require here.               *)
(* ======================================================================== *)

From Coq Require Import
     Classes.Morphisms_Prop
     ZArith.ZArith
     Lists.List
     micromega.Lia
     Strings.String.
From Equations Require Import
     Equations.
From Katamaran Require Import
     Notations
     Semantics
     Bitvector
     Sep.Hoare
     Specification
     Symbolic.Propositions
     Symbolic.Solver
     Symbolic.Worlds
     MicroSail.SymbolicExecutor
     RiscvPmp.CFGVer.Spec
     RiscvPmp.Machine
     RiscvPmp.Sig.
From stdpp Require Import gmap.

Import RiscvPmpProgram.

Set Implicit Arguments.
Import ctx.resolution.
Import ctx.notations.
Import env.notations.
Import ListNotations.
Open Scope string_scope.
Open Scope ctx_scope.
Open Scope Z_scope.

(* ========================================================================= *)
(* Ghost annotations for CFGVer instructions.                               *)
(* ========================================================================= *)

(* Ghost annotation kinds.  Both are interpreted (sexec_ghost, below);
   neither is used by any example yet, so no VC changes.

   AnnotLemmaInvocation's `es` lives at the EMPTY program context [ctx]
   (no program variables in scope at an instruction boundary), which is
   also why Annot is not world-indexed and needs no persist. *)
(* ========================================================================= *)
(* CFGVer-LOCAL GHOST LEMMAS (PLAN-array-invariants D2).                    *)
(*                                                                           *)
(* A small catalogue of ghost lemmas over the `arrv` chunk (Sig.v), each a   *)
(* fixed "consume pre, produce post", proved valid ONCE on the heavy side    *)
(* (clemSem), exactly as Katamaran's own `Lem`s are by lemSemCFGVerif.  They *)
(* are declared HERE rather than as `Lem` constructors because `Lem` lives   *)
(* in Machine.v, which is inside the trusted statement (Noninterference.v    *)
(* imports it) and must not change for verification purposes.               *)
(*                                                                           *)
(* No program arguments and no patterns: an instruction boundary has no      *)
(* program variables.  The logic variables are bound ANGELICALLY by the      *)
(* consume of the ARRAY chunk, which comes first: every `asn.chunk` consume  *)
(* searches the heap (Monads.v, PLAN-order-free-consume T1).  The cell next  *)
(* to it is then matched at `a ± s`.                                         *)
(* ========================================================================= *)
Inductive CLem : Set :=
  (* The array whose contents are NAMED (`arrv`, Sig.v; PLAN-rsa.md Phase 2,
     PLAN-arrv; it replaced `arr`).  Taking a cell is by EQUATION only: on
     the RelVal pair cons is injective and the solver decomposes
     `x' :: r' = x :: r` (simplify_propeq_binop), so a value that is
     syntactically a cons keeps its head's identity through the equation.
     Every arrv lemma names the TAG of each array it matches (PLAN-arrv
     D14/D17): one per array for join (its result has its own);
     the rest keep theirs. *)
  (* arrv a n e vs ∗ n≠0 ⊢ ∃ x r, a ↦ₘ x ∗ range a ∗ arrv (a+s) (n-1) e r ∗ ⌜vs = x :: r⌝ *)
  | clem_arrv_take_first (w : nat) (s : Z) (t : string)
  (* arrv a n e vs ∗ (a-s) ↦ₘ x ∗ range (a-s) ⊢ arrv (a-s) (n+1) e (x :: vs) *)
  | clem_arrv_add_first (w : nat) (s : Z) (t : string)
  (* arrv a n e vs ∗ e ↦ₘ x ∗ range e ⊢ arrv a (n+1) (e+s) (vs ++ [x]) *)
  | clem_arrv_add_last (w : nat) (s : Z) (t : string)
  (* PLAN-arrv Phase A: the rest of the catalogue.  None
     needs a publicness variant: `secLeak vs` is framed, and an equation
     `vs = t` hands it to t's leaves (lifted ops are SyncVal iff all their
     arguments are; PLAN-arrv §1.2). *)
  (* arrv a n e vs ∗ n≠0 ⊢ ∃ x r, (e-s) ↦ₘ x ∗ range (e-s) ∗ arrv a (n-1) (e-s) r
     ∗ ⌜vs = r ++ [x]⌝ *)
  | clem_arrv_take_last (w : nat) (s : Z) (t : string)
  (* arrv a n e vs ∗ a≠e ⊢ arrv a n e vs ∗ n≠0 *)
  | clem_arrv_nonempty (w : nat) (s : Z) (t : string)
  (* secLeak a ⊢ arrv a 0 a [] *)
  | clem_arrv_empty (w : nat) (s : Z) (t : string)
  (* arrv a 0 e vs ⊢ ⌜a = e⌝ ∗ ⌜vs = []⌝ (the second for w ≥ 1 only: then
     cells are disjoint in-range memory, so a count of 0 mod 2^32 is length
     0 in both runs, and a pair of two empty lists IS []) *)
  | clem_arrv_empty_elim (w : nat) (s : Z) (t : string)
  (* the same fact keeping the array, w ≥ 1:
       arrv a 0 e vs ⊢ arrv a 0 e vs ∗ ⌜vs = []⌝ *)
  | clem_arrv_count0 (w : nat) (s : Z) (t : string)
  (* arrv a n e vs ⊢ True *)
  | clem_arrv_drop (w : nat) (s : Z) (t : string)
  (* arrv s a n e vs ⊢ arrv (-s) (e-s) n (a-s) (rev vs) *)
  | clem_arrv_flip (w : nat) (s : Z) (t : string)
  (* arrv a n e v1 ∗ arrv e n2 e2 v2 ⊢ arrv a (n+n2) e2 (v1 ++ v2) -- no
     overflow premise: the count is the length mod 2^32 and wraps with it *)
  | clem_arrv_join (w : nat) (s : Z) (t1 t2 t : string)
  (* arrv a n e vs ∗ r ↦ᵣ k ∗ secLeak k ∗ k ≤u n ⊢ r ↦ᵣ k ∗ ∃ v1 v2, arrv a k (a+s·k) v1 ∗
     arrv (a+s·k) (n-k) e v2 ∗ ⌜vs = v1 ++ v2⌝ -- the count k is the one
     REGISTER r holds (PLAN-arrv-auto, montymul P3; Emiel "Generalise
     clem_arrv_split"): an unrolled loop and its remainder loop split one
     array at a computed bound (montymul's a1 = len & -4), which no literal
     names.  r ↦ᵣ k binds k (a register chunk is precise); secLeak k is
     REQUIRED (arrv is False at a NonSyncVal count, and neither the register
     nor k ≤u n makes the two runs' k agree).  The source is tag t, the
     prefix gets t1 and the suffix t2 (join's mirror; Emiel "Split names
     two tags"): with ONE tag the two halves are same-shape arrays, and
     every later match on them -- a block's consume, the closing join --
     branches per candidate (on a k = 0 path they even share a base). *)
  | clem_arrv_split (w : nat) (s : Z) (t t1 t2 : string) (r : RegIdx)
  (* PLAN-arrv Phase B: the word ⇄ byte view of a VALUE (D3/D6/D7/D8).
     arrv 4 4 a n e ws ⊢ arrv 1 1 a (4·n) e (regroup ws) -- no overflow
     premise: both counts are lengths mod 2^32 *)
  | clem_arrv_to_bytes (t : string)
  (* arrv 1 1 a (4·k) e (regroup v) ∗ k <u 2^30 ⊢ arrv 4 4 a k e v --
     PATTERN form on both the value and the count (D6/D7): what a to_bytes
     made comes back.  The bound is NEEDED: ·4 is not injective mod 2^32, so
     without it k could be length v + 2^30 *)
  | clem_arrv_of_bytes (t : string)
  (* PLAN-rsa D5: arrv t a n e vs ⊢ arrv t a n e vs ∗ arrv t' a 0 a [] -- an
     empty array at an EXISTING array's start.  Unlike clem_arrv_empty, its
     address is bound (by the angelic match), so a seed made on a path that
     skips the loop it is meant for still sits at a known address. *)
  | clem_arrv_empty_at (w : nat) (s : Z) (t t' : string)
  (* PLAN-rsa GATE 2 (word ⇄ byte view at a CALL SITE): the first word's
     bytes in the open, as the slices le_bytes takes (clem_word_bytes):
       arrv 1 1 a n e (regroup (x :: r)) ⊢ arrv 1 1 a n e (x₀ :: x₁ :: x₂ :: x₃ :: regroup r)
     and, for ONE word, back (PATTERN on the slices of x):
       arrv 1 1 a 4 e [x₀; x₁; x₂; x₃] ⊢ arrv 4 4 a 1 e [x] *)
  | clem_arrv_regroup_cons (t : string)
  | clem_arrv_word_of_bytes1 (t : string)
  (* bytes whose value is NOT syntactically `regroup v` (a callee's
     unnamed output) back to words, with a fresh value:
       arrv 1 1 a (4·k) e vs ∗ k <u 2^30 ⊢ ∃ v, arrv 4 4 a k e v ∗ ⌜vs = regroup v⌝ *)
  | clem_arrv_of_bytes_any (t : string)
  (* the same, for a byte count that is not syntactically `4·k` but is
     4-aligned (memset's `(h+31)>>3 & -4`, PLAN-rsa 3c); the word count is
     `c >> 2`, so no `<u 2^30` premise:
       arrv 1 1 a c e vs ∗ c & 3 = 0 ⊢ ∃ v, arrv 4 4 a (c >> 2) e v ∗ ⌜vs = regroup v⌝ *)
  | clem_arrv_of_bytes_al (t : string).

Definition clem_off {Σ} (t : Term Σ ty_xlenbits) (z : Z) : Term Σ ty_xlenbits :=
  term_binop bop.bvadd t (term_val ty_xlenbits (bv.of_Z z)).

(* the value type of a w-byte cell *)
Definition clem_cell_ty (w : nat) : Ty := ty.bvec (w * byte).

(* the cell at x is in the data address range: unsigned x + w ≤ maxAddr.
   Every array cell carries it (IrisInstanceBinary.interp_arrv), so a take
   hands it out and an add must be given it. *)
Definition clem_range {Σ} (w : nat) (x : Term Σ ty_xlenbits) : Assertion Σ :=
  asn.formula (formula_relop bop.le
    (term_binop bop.plus (term_unop uop.unsigned x) (term_val ty.int (Z.of_nat w)))
    (term_val ty.int (Z.of_N maxAddr))).

(* arrv's value type, its lemma context, and a points-to with a NAMED value *)
Definition clemv_ty (w : nat) : Ty := ty.list (clem_cell_ty w).
Definition clemv_ctx (w : nat) : LCtx :=
  ["a"∷ty_xlenbits; "n"∷ty_xlenbits; "e"∷ty_xlenbits; "vs"∷clemv_ty w].
Definition clem_arrv {Σ} (w : nat) (s : Z) (t : string) (a n e : Term Σ ty_xlenbits)
    (vs : Term Σ (clemv_ty w)) : Assertion Σ :=
  asn.chunk (chunk_user (arrv w s t) [a; n; e; vs]).
Definition clem_ptsto {Σ} (w : nat) (x : Term Σ ty_xlenbits)
    (v : Term Σ (clem_cell_ty w)) : Assertion Σ :=
  asn.chunk (chunk_user (ptstomem w) [x; v]).
Definition clem_nonzero {Σ} (n : Term Σ ty_xlenbits) : Assertion Σ :=
  asn.formula (formula_relop bop.neq n (term_val ty_xlenbits bv.zero)).
(* 4·n, spelled as peval normalises it (a program's `slli n,2` gives the
   same term), so a byte count made by to_bytes is matched by of_bytes *)
Definition clem_x4 {Σ} (n : Term Σ ty_xlenbits) : Term Σ ty_xlenbits :=
  term_binop bop.bvmul (term_val ty_xlenbits (bv.of_N 4)) n.
Arguments clem_arrv {Σ} w s t a n e vs.
Arguments clem_ptsto {Σ} w x v.
(* the four bytes of a word, least significant first, exactly as
   bv.le_bytes (the eval of uop.regroup) splits it: take 8 of successive
   drop 8's -- prepended to tl *)
Definition clem_word_bytes {Σ} (x : Term Σ (clem_cell_ty 4)) (tl : Term Σ (clemv_ty 1))
    : Term Σ (clemv_ty 1) :=
  let d1 := term_unop (uop.bvdrop 8 (n := 24)) x in
  let d2 := term_unop (uop.bvdrop 8 (n := 16)) d1 in
  let d3 := term_unop (uop.bvdrop 8 (n := 8)) d2 in
  term_binop bop.cons (term_unop (uop.bvtake 8 (n := 24)) x)
    (term_binop bop.cons (term_unop (uop.bvtake 8 (n := 16)) d1)
       (term_binop bop.cons (term_unop (uop.bvtake 8 (n := 8)) d2)
          (term_binop bop.cons (term_unop (uop.bvtake 8 (n := 0)) d3) tl))).

(* clem_arrv_split's cut point a + s·k and rest count n + (-1)·k *)
Definition clem_split_at {Σ} (s : Z) (a k : Term Σ ty_xlenbits) : Term Σ ty_xlenbits :=
  term_binop bop.bvadd a (term_binop bop.bvmul (term_val ty_xlenbits (bv.of_Z s)) k).
Definition clem_split_rest {Σ} (n k : Term Σ ty_xlenbits) : Term Σ ty_xlenbits :=
  term_binop bop.bvadd n (term_binop bop.bvmul (term_val ty_xlenbits (bv.of_Z (-1))) k).

Definition clem_lemma (k : CLem) : Lemma [ctx] :=
  match k with
  | clem_arrv_take_first w s t =>
      MkLemma [ctx] (clemv_ctx w) [env]
        (asn.sep (clem_arrv w s t (term_var "a") (term_var "n") (term_var "e") (term_var "vs"))
           (clem_nonzero (term_var "n")))
        (asn.exist "x" (clem_cell_ty w) (asn.exist "r" (clemv_ty w)
           (asn.sep (clem_ptsto w (term_var "a") (term_var "x"))
              (asn.sep (clem_range w (term_var "a"))
                 (asn.sep (clem_arrv w s t (clem_off (term_var "a") s) (clem_off (term_var "n") (-1))
                             (term_var "e") (term_var "r"))
                    (asn.formula (formula_propeq (term_var "vs")
                       (term_binop bop.cons (term_var "x") (term_var "r")))))))))
  | clem_arrv_add_first w s t =>
      MkLemma [ctx] (clemv_ctx w ▻ "x"∷clem_cell_ty w) [env]
        (asn.sep (clem_arrv w s t (term_var "a") (term_var "n") (term_var "e") (term_var "vs"))
           (asn.sep (clem_ptsto w (clem_off (term_var "a") (- s)) (term_var "x"))
              (clem_range w (clem_off (term_var "a") (- s)))))
        (clem_arrv w s t (clem_off (term_var "a") (- s)) (clem_off (term_var "n") 1) (term_var "e")
           (term_binop bop.cons (term_var "x") (term_var "vs")))
  | clem_arrv_add_last w s t =>
      MkLemma [ctx] (clemv_ctx w ▻ "x"∷clem_cell_ty w) [env]
        (asn.sep (clem_arrv w s t (term_var "a") (term_var "n") (term_var "e") (term_var "vs"))
           (asn.sep (clem_ptsto w (term_var "e") (term_var "x"))
              (clem_range w (term_var "e"))))
        (clem_arrv w s t (term_var "a") (clem_off (term_var "n") 1) (clem_off (term_var "e") s)
           (term_binop bop.append (term_var "vs")
              (term_binop bop.cons (term_var "x") (term_val (clemv_ty w) nil))))
  | clem_arrv_take_last w s t =>
      MkLemma [ctx] (clemv_ctx w) [env]
        (asn.sep (clem_arrv w s t (term_var "a") (term_var "n") (term_var "e") (term_var "vs"))
           (clem_nonzero (term_var "n")))
        (asn.exist "x" (clem_cell_ty w) (asn.exist "r" (clemv_ty w)
           (asn.sep (clem_ptsto w (clem_off (term_var "e") (- s)) (term_var "x"))
              (asn.sep (clem_range w (clem_off (term_var "e") (- s)))
                 (asn.sep (clem_arrv w s t (term_var "a") (clem_off (term_var "n") (-1))
                             (clem_off (term_var "e") (- s)) (term_var "r"))
                    (asn.formula (formula_propeq (term_var "vs")
                       (term_binop bop.append (term_var "r")
                          (term_binop bop.cons (term_var "x") (term_val (clemv_ty w) nil))))))))))
  | clem_arrv_nonempty w s t =>
      MkLemma [ctx] (clemv_ctx w) [env]
        (asn.sep (clem_arrv w s t (term_var "a") (term_var "n") (term_var "e") (term_var "vs"))
           (asn.formula (formula_relop bop.neq (term_var "a") (term_var "e"))))
        (asn.sep (clem_arrv w s t (term_var "a") (term_var "n") (term_var "e") (term_var "vs"))
           (clem_nonzero (term_var "n")))
  | clem_arrv_empty w s t =>
      (* secLeak a REQUIRED: arrv is False at a NonSyncVal address *)
      MkLemma [ctx] ["a"∷ty_xlenbits] [env]
        (asn.formula (formula_secLeak (term_var "a")))
        (clem_arrv w s t (term_var "a") (term_val ty_xlenbits bv.zero) (term_var "a")
           (term_val (clemv_ty w) nil))
  | clem_arrv_empty_elim w s t =>
      (* `vs = []` only for w ≥ 1 (SpecIris interp_arrv_count0): for w = 0
         cells own no bytes, so a count of 0 mod 2^32 says nothing *)
      MkLemma [ctx] ["a"∷ty_xlenbits; "e"∷ty_xlenbits; "vs"∷clemv_ty w] [env]
        (clem_arrv w s t (term_var "a") (term_val ty_xlenbits bv.zero) (term_var "e")
           (term_var "vs"))
        (asn.sep (asn.formula (formula_relop bop.eq (term_var "a") (term_var "e")))
           (asn.formula (if Nat.eqb w 0 then formula_true
                         else formula_propeq (term_var "vs") (term_val (clemv_ty w) nil))))
  | clem_arrv_count0 w s t =>
      (* w ≥ 1 is what makes it sound (as for empty_elim); for w = 0 the
         precondition is False *)
      MkLemma [ctx] ["a"∷ty_xlenbits; "e"∷ty_xlenbits; "vs"∷clemv_ty w] [env]
        (asn.sep (clem_arrv w s t (term_var "a") (term_val ty_xlenbits bv.zero) (term_var "e")
                    (term_var "vs"))
           (asn.formula (match w with O => formula_false | S _ => formula_true end)))
        (asn.sep (clem_arrv w s t (term_var "a") (term_val ty_xlenbits bv.zero) (term_var "e")
                    (term_var "vs"))
           (asn.formula (formula_propeq (term_var "vs") (term_val (clemv_ty w) nil))))
  | clem_arrv_drop w s t =>
      MkLemma [ctx] (clemv_ctx w) [env]
        (clem_arrv w s t (term_var "a") (term_var "n") (term_var "e") (term_var "vs"))
        (asn.formula formula_true)
  | clem_arrv_flip w s t =>
      MkLemma [ctx] (clemv_ctx w) [env]
        (clem_arrv w s t (term_var "a") (term_var "n") (term_var "e") (term_var "vs"))
        (clem_arrv w (- s) t (clem_off (term_var "e") (- s)) (term_var "n")
           (clem_off (term_var "a") (- s)) (term_unop uop.rev (term_var "vs")))
  | clem_arrv_join w s t1 t2 t =>
      MkLemma [ctx]
        ["a"∷ty_xlenbits; "n"∷ty_xlenbits; "e"∷ty_xlenbits; "v1"∷clemv_ty w;
         "n2"∷ty_xlenbits; "e2"∷ty_xlenbits; "v2"∷clemv_ty w] [env]
        (asn.sep (clem_arrv w s t1 (term_var "a") (term_var "n") (term_var "e") (term_var "v1"))
           (clem_arrv w s t2 (term_var "e") (term_var "n2") (term_var "e2") (term_var "v2")))
        (clem_arrv w s t (term_var "a") (term_binop bop.bvadd (term_var "n") (term_var "n2"))
           (term_var "e2") (term_binop bop.append (term_var "v1") (term_var "v2")))
  | clem_arrv_split w s t t1 t2 r =>
      MkLemma [ctx] (clemv_ctx w ▻ "k"∷ty_xlenbits) [env]
        (asn.sep (clem_arrv w s t (term_var "a") (term_var "n") (term_var "e") (term_var "vs"))
           (asn.sep (RiscvPmpCFGVerifSpec.asn_reg_ptsto (term_val ty_regno r) (term_var "k"))
              (asn.sep (asn.formula (formula_secLeak (term_var "k")))
                 (asn.formula (formula_relop bop.bvule (term_var "k") (term_var "n"))))))
        (asn.sep (RiscvPmpCFGVerifSpec.asn_reg_ptsto (term_val ty_regno r) (term_var "k"))
           (asn.exist "v1" (clemv_ty w) (asn.exist "v2" (clemv_ty w)
              (asn.sep (clem_arrv w s t1 (term_var "a") (term_var "k") (clem_split_at s (term_var "a") (term_var "k")) (term_var "v1"))
                 (asn.sep (clem_arrv w s t2 (clem_split_at s (term_var "a") (term_var "k")) (clem_split_rest (term_var "n") (term_var "k")) (term_var "e") (term_var "v2"))
                    (asn.formula (formula_propeq (term_var "vs")
                       (term_binop bop.append (term_var "v1") (term_var "v2")))))))))
  | clem_arrv_to_bytes t =>
      MkLemma [ctx] (clemv_ctx 4) [env]
        (clem_arrv 4 4 t (term_var "a") (term_var "n") (term_var "e") (term_var "vs"))
        (clem_arrv 1 1 t (term_var "a") (clem_x4 (term_var "n")) (term_var "e")
           (term_unop uop.regroup (term_var "vs")))
  | clem_arrv_of_bytes t =>
      MkLemma [ctx] ["a"∷ty_xlenbits; "k"∷ty_xlenbits; "e"∷ty_xlenbits; "v"∷clemv_ty 4] [env]
        (asn.sep (clem_arrv 1 1 t (term_var "a") (clem_x4 (term_var "k")) (term_var "e")
                    (term_unop uop.regroup (term_var "v")))
           (asn.formula (formula_relop bop.bvult (term_var "k")
              (term_val ty_xlenbits (bv.of_N 0x40000000)))))
        (clem_arrv 4 4 t (term_var "a") (term_var "k") (term_var "e") (term_var "v"))
  | clem_arrv_empty_at w s t t' =>
      MkLemma [ctx] (clemv_ctx w) [env]
        (clem_arrv w s t (term_var "a") (term_var "n") (term_var "e") (term_var "vs"))
        (asn.sep (clem_arrv w s t (term_var "a") (term_var "n") (term_var "e") (term_var "vs"))
           (clem_arrv w s t' (term_var "a") (term_val ty_xlenbits bv.zero) (term_var "a")
              (term_val (clemv_ty w) nil)))
  | clem_arrv_regroup_cons t =>
      MkLemma [ctx]
        ["a"∷ty_xlenbits; "n"∷ty_xlenbits; "e"∷ty_xlenbits; "x"∷clem_cell_ty 4; "r"∷clemv_ty 4] [env]
        (clem_arrv 1 1 t (term_var "a") (term_var "n") (term_var "e")
           (term_unop uop.regroup (term_binop bop.cons (term_var "x") (term_var "r"))))
        (clem_arrv 1 1 t (term_var "a") (term_var "n") (term_var "e")
           (clem_word_bytes (term_var "x") (term_unop uop.regroup (term_var "r"))))
  | clem_arrv_word_of_bytes1 t =>
      MkLemma [ctx] ["a"∷ty_xlenbits; "e"∷ty_xlenbits; "x"∷clem_cell_ty 4] [env]
        (clem_arrv 1 1 t (term_var "a") (term_val ty_xlenbits (bv.of_N 4)) (term_var "e")
           (clem_word_bytes (term_var "x") (term_val (clemv_ty 1) nil)))
        (clem_arrv 4 4 t (term_var "a") (term_val ty_xlenbits (bv.of_N 1)) (term_var "e")
           (term_binop bop.cons (term_var "x") (term_val (clemv_ty 4) nil)))
  | clem_arrv_of_bytes_any t =>
      MkLemma [ctx] ["a"∷ty_xlenbits; "k"∷ty_xlenbits; "e"∷ty_xlenbits; "vs"∷clemv_ty 1] [env]
        (asn.sep (clem_arrv 1 1 t (term_var "a") (clem_x4 (term_var "k")) (term_var "e")
                    (term_var "vs"))
           (asn.formula (formula_relop bop.bvult (term_var "k")
              (term_val ty_xlenbits (bv.of_N 0x40000000)))))
        (asn.exist "v" (clemv_ty 4)
           (asn.sep (clem_arrv 4 4 t (term_var "a") (term_var "k") (term_var "e") (term_var "v"))
              (asn.formula (formula_propeq (term_var "vs") (term_unop uop.regroup (term_var "v"))))))
  | clem_arrv_of_bytes_al t =>
      MkLemma [ctx] ["a"∷ty_xlenbits; "c"∷ty_xlenbits; "e"∷ty_xlenbits; "vs"∷clemv_ty 1] [env]
        (asn.sep (clem_arrv 1 1 t (term_var "a") (term_var "c") (term_var "e") (term_var "vs"))
           (asn.formula (formula_relop bop.eq
              (term_binop bop.bvand (term_var "c") (term_val ty_xlenbits (bv.of_N 3)))
              (term_val ty_xlenbits bv.zero))))
        (asn.exist "v" (clemv_ty 4)
           (asn.sep (clem_arrv 4 4 t (term_var "a")
                       (term_binop bop.shiftr (term_var "c") (term_val (ty.bvec 5) (bv.of_N 2)))
                       (term_var "e") (term_var "v"))
              (asn.formula (formula_propeq (term_var "vs") (term_unop uop.regroup (term_var "v"))))))
  end.

Inductive Annot :=
  | AnnotDebugBreak
  | AnnotLemmaInvocation {Δ} (l : 𝑳 Δ) (es : NamedEnv (Exp [ctx]) Δ)
  (* A CFGVer-local ghost lemma from the catalogue above. *)
  | AnnotCLemma (k : CLem).

(* A BLOCK CONTRACT carried by an instruction: everything needed to say what
   standing in for a run of instructions PROMISES, plus where execution
   resumes.  This is CFGVerifierContract's data minus `cfg_instrs` -- the code
   is a plain `list AST` rather than `list AnnotInstr`.  It resumes at the
   contract's single exit (cfg_exit).

   IT DOES HAVE A CODE FIELD, and that is load-bearing (changed 2026-09-23,
   PLAN-contract-ast §2c).  `cfg_instrs (blk_contract b)` is a `list AST`
   naming the code the block stands for, so the block's SPAN --
   `instrs_of_list v (cfg_instrs (blk_contract b))`, Adequacy.blk_span -- is
   derivable from the annotation alone.  That is what lets a block own only its
   own instruction memory, with the enclosing run keeping the rest
   (ptsto_instrs_w_split) and rejoining after.

   The OLD design verified a block against the ENCLOSING program with
   `ai_block` cleared, which needed no ptsto_instrs split -- but it also made a
   block's VC depend on the whole program, which foreclosed NESTING: see the
   retraction in PLAN-contract-ast §2c.

   NO PROOF FIELD HERE: validity rides in AnnotInstrV (below,
   PLAN-valid-blk-annot).  A validity proof's TYPE is the verification
   condition, and the VC runs the symbolic executor over an AnnotInstr-valued
   table -- so a proof field in BlkAnnot would make the type mention itself.
   Breaking that by parameterising the executor over its payload was measured
   at ~220 sites across ten files, including CFGVerifierContract -- the trusted
   statement surface.  Instead `AnnotInstrV Valid` pairs each block with a
   proof `Valid b` and ERASES to AnnotInstr (eraseV), so the executor and
   cfg_vc never see it; the heavy side instantiates Valid with
   Adequacy.blkValid and Validity.ValidCFGVerifierContract seals the result. *)
(* THE CONTRACT RECORD.  It lives HERE, above AnnotInstr, rather than in
   Contracts.v, because `ai_block` carries one (PLAN-contract-ast §2.4) and
   Contracts.v requires this file.  Only the DATA is here; the verification
   condition over it (cfg_vc) stays in Contracts.v, which is what keeps the
   dependency acyclic: the executor reads a contract, and the VC is defined
   by running the executor. *)
Record CFGVerifierContract {Σ} :=
  MkCFGVerifierContract
  { cfg_placement     : Term Σ ty_xlenbits
  (* THE EXIT (PLAN-exit-targets.md, 2026-09-25): ONE address term, over the
     same context as the placement.  A run of this contract stops exactly when
     the pc IS this address.  It replaced both `cfg_exits` (a list of terms)
     and `cfg_exitCond` (a concrete `bv -> bool`), which stored the exit twice
     and needed `etable_rel` to relate the two copies. *)
  ; cfg_exit          : Term Σ ty_xlenbits
  ; cfg_precondition  : Assertion (Σ ▻ "a" ∷ ty_xlenbits)
  (* list AST, NOT list AnnotInstr, since 2026-09-22 (PLAN-contract-ast).
     Annotations are TOOL INPUT -- ghost hints and block contracts -- and
     are passed to the VERIFICATION as an argument (`cfg_vc` below), not
     carried in the specification.  This is also what breaks the
     AnnotInstr/CFGVerifierContract circularity, so that a block
     annotation can carry a real contract instead of a cloned SBlk (gone as of Phase 4). *)
  ; cfg_instrs        : list AST
  ; cfg_fuel          : nat
  ; cfg_postcondition : Assertion (Σ ▻ "a" ∷ ty_xlenbits ▻ "an" ∷ ty_xlenbits)
  }.

Definition cfg_map {Σ A} (c : @CFGVerifierContract Σ)
  (f : Term Σ ty_xlenbits -> Term Σ ty_xlenbits ->
       Assertion (Σ ▻ "a" ∷ ty_xlenbits) -> list AST -> nat ->
       Assertion (Σ ▻ "a" ∷ ty_xlenbits ▻ "an" ∷ ty_xlenbits) -> A) : A :=
  match c with
  | {| cfg_placement := p; cfg_exit := ex;
       cfg_precondition := pre; cfg_instrs := i; cfg_fuel := fl;
       cfg_postcondition := post |} => f p ex pre i fl post
  end.

(* A BLOCK ANNOTATION: a contract, plus where execution resumes.

   This replaced `SBlk` on 2026-09-22 (PLAN-contract-ast Phase 4).  SBlk was
   CFGVerifierContract's data minus cfg_instrs and cfg_init_addr, cloned here
   ONLY because the record could not be referenced from this file -- it carried
   `list AnnotInstr`, so contract and annotation were mutually recursive.  With
   cfg_instrs a `list AST` the record is well-founded and now lives just above,
   so the clone is gone and a block carries the real thing.

   `sblk_place` is NOT carried over: it was dead (its only occurrences were its
   own declaration and three comment lines in Adequacy.v).  `cfg_placement` of
   the contract does that job.

   There is no resume offset any more (`blk_off`, removed 2026-09-25 by
   PLAN-exit-targets.md): a contract has exactly ONE exit, `cfg_exit`, and a
   block resumes there -- at the exit term instantiated by the valuation chosen
   when the block's precondition was consumed (sexec_block).  This is
   PLAN-contract-ast §2b. *)
(* THE CONTEXT IS SPLIT (PLAN-arrv-auto D1, 2026-11-09): `blk_fixed` are
   the parameters a LOOP'S SELF-CALL pins to the caller's values (what never
   changes across trips), `blk_entry` the ones it instantiates afresh at
   every call (angelic, like every parameter of an ordinary block firing).
   An ordinary firing (sexec_block) instantiates both angelically, so the
   split matters only at a self-call.  `selfBlk` puts everything in
   `blk_fixed`, which is what every pre-split contract means.  `blk_ctx` is
   a NOTATION for the concatenation, not a Definition, so it is the same
   term everywhere and no proof has to unfold it. *)
Record BlkAnnot : Type := MkBlkAnnot
  { blk_fixed    : LCtx
  ; blk_entry    : LCtx
  ; blk_contract : @CFGVerifierContract (blk_fixed ▻▻ blk_entry) }.
Notation blk_ctx b := (blk_fixed b ▻▻ blk_entry b).

(* A LOOP'S SELF-CALL (PLAN-arrv-auto D5): the loop's own block, and its
   fixed parameters as terms over the run's contract context Σ0 (the loop
   VC's `blk_ctx b ▻ "a"`).  The executor fires it at the head, with the
   fixed parameters read through the run's `trans`. *)
Record SelfCall (Σ0 : LCtx) : Type := MkSelfCall
  { sc_blk : BlkAnnot
  ; sc_fix : Sub (blk_fixed sc_blk) Σ0 }.
Arguments MkSelfCall {Σ0} sc_blk sc_fix.
Arguments sc_blk {Σ0} _.
Arguments sc_fix {Σ0} _.


(* One instruction together with the ghost annotations attached to it.
   A PRODUCT, not a sum (`AnnotAST i | AnnotGhost a` was reverted at
   13eb91e0): a sum can represent a ghost with no instruction to attach
   to, which forced a grouping fold in table_of_list, a "trailing ghost
   is an error" case, and — if a ghost were given its own table entry —
   a lookup_instr that returns the ghost forever and can never reach the
   instruction at that address.

   `list Annot`, not `option Annot` (which is what 0c8fd8cf landed):
   more than one annotation per instruction is a real case — dump the
   heap AND abstract a term at the same pc, once AnnotLemmaInvocation
   returns in Phase 4 — and the recursion `option` was chosen to avoid
   costs nothing, because ghosts are interpreted by folding TRANSFORMERS
   over the list (see sexec_ghosts), not by building a bind chain.
   Those are different things; conflating them is what motivated the
   `option`. *)
Record AnnotInstr := MkAnnotInstr
  { ai_ghost_before : list Annot
  ; ai_instr        : AST
  ; ai_ghost_after  : list Annot
    (* BLOCK CONTRACT IN THE PAYLOAD (2026-09-15).  When this is `Some b`
       the executor REPLACES this instruction -- and however many follow it
       inside the block -- by b's contract, resuming at its exit (cfg_exit).
       `ai_instr` is then never executed, but it must still be the real
       instruction: MEMORY holds instructions, and `strip` / `ai_instr <$>`
       is what the trusted statements see.

       WHY A FIELD AND NOT A SECOND TABLE.  A parallel block table needs its
       own persist/subst/lookup/faithfulness family (BlkAnnotTableT,
       persist_blktable, lookup_blk, btable_rel and its five lemmas) and a
       second dispatch in the executor loop -- all of which existed here
       between 2026-09-14 and 2026-09-15 and are now deleted.  Riding in the
       payload, the block is covered by `itable_rel` for free: that already
       says `instrs !! v = Some ai` for the matched entry, so the block comes
       with it.  The concrete dispatch also becomes a RIGID match rather than
       an angelic one, because both executors read `ai_block` off the SAME
       `ai`; there is nothing one-way left to accommodate.

       WHY NOT AN `Annot`.  Ghosts run AROUND an instruction: sexec_ghosts
       returns Unit and the executor then executes ai_instr and advances, so
       a ghost cannot skip the step or move the pc by `off`.  And the LEMMA
       mechanism cannot carry it either -- `ValidLemma` is an LTriple, a
       purely logical entailment with no machine steps, while a block's post
       follows from RUNNING.  Admitting blocks through ValidLemma would
       weaken the obligation for every genuine lemma.

       Cost, stated rather than hidden: `_instrs` blocks are TRUSTED
       STATEMENT surface, and this puts proof hints into them.  Same trade
       already made for ghosts, and `strip` is the same mitigation. *)
  ; ai_block        : option BlkAnnot
    (* (A second field, `ai_loop`, carried a loop's own block as a RE-ENTRY
       annotation at its head until PLAN-loop-rule.md.  A loop is now a loop
       contract with its own VC, Contracts.cfg_vc_loop, and needs no
       annotation at all.) *)
  }.

Definition strip (instrs : list AnnotInstr) : list AST :=
  List.map (fun ai => ai_instr ai) instrs.

(* Ghosts occupy no address, so stripping cannot change the program's length.
   Needed wherever a TRUSTED premise is stated over `strip instrs` while the
   caller's bound is over `instrs` (EndToEnd.v's length side conditions).
   Under the PRODUCT AnnotInstr this is just map_length; under the reverted SUM
   it would have been a real fact about the grouping fold. *)
Lemma strip_length (l : list AnnotInstr) : length (strip l) = length l.
Proof. apply List.length_map. Qed.

(* Coercions: wrap plain AST values in AnnotInstr with no ghosts, so that
   existing programs like cmovznz4_instrs : list AST still typecheck as
   list AnnotInstr without modification.

   NOT Local: Prelude.v exports this file (CFGVer/CLAUDE.md) and every
   Example/*.v needs these coercions active. A Local Coercion would never
   reach the examples. *)
(* `nil` spelled out rather than `[]`: list_scope is not opened until
   further down this file (and ctx.notations, re-imported via RiscvPmp.Sig,
   hijacks list notation until it is). *)
Coercion AST_AnnotInstr (a : AST) : AnnotInstr :=
  {| ai_ghost_before := nil; ai_instr := a; ai_ghost_after := nil;
     ai_block := None |}.

Local Arguments List.cons {_} & _ _.

Coercion list_AST_AnnotInstr (l : list AST) : list AnnotInstr :=
  List.map AST_AnnotInstr l.

(* Every program written as a plain list of ASTs carries NO block contracts.
   This is what lets each existing example discharge blocksSound (Adequacy.v)
   in one line without its statement being restricted. *)
Lemma ai_block_none_of_AST (l : list AST) :
  List.Forall (fun ai => ai_block ai = None) (list_AST_AnnotInstr l).
Proof. apply List.Forall_map, List.Forall_forall. reflexivity. Qed.

(* A program written as a plain list of ASTs strips back to itself.  Used by
   the soundness bridge to discharge `strip a = cfg_instrs c` for the
   un-annotated case (PLAN-contract-ast §2.2).  A real lemma rather than
   `reflexivity`, so that it also holds for a SYMBOLIC `l`. *)
Lemma strip_of_AST (l : list AST) : strip (list_AST_AnnotInstr l) = l.
Proof. induction l as [|x l IH]; cbn; [reflexivity | now f_equal]. Qed.

(* ---- ANNOTATIONS THAT CARRY THEIR OWN VALIDITY (PLAN-valid-blk-annot.md) --
   An `ai_block` annotation carries a proof that its block is valid (V1), in
   a SEPARATE type that erases to AnnotInstr (V2), so the executor, cfg_vc and
   every existing example are untouched: the VC is `cfg_vc c (map eraseV LV)`.
   `Valid` is a PARAMETER so this file stays Iris-free (layering invariant
   1); the heavy side instantiates it with Adequacy.blkValid. *)
Record BlkAnnotV (Valid : BlkAnnot -> Prop) := MkBlkAnnotV
  { vb_blk : BlkAnnot ; vb_ok : Valid vb_blk }.
Arguments MkBlkAnnotV {Valid} vb_blk vb_ok.
Arguments vb_blk {Valid} _.
Arguments vb_ok {Valid} _.

Record AnnotInstrV (Valid : BlkAnnot -> Prop) := MkAnnotInstrV
  { aiv_ghost_before : list Annot
  ; aiv_instr        : AST
  ; aiv_ghost_after  : list Annot
  ; aiv_block        : option (BlkAnnotV Valid) }.
Arguments MkAnnotInstrV {Valid} _ _ _ _.
Arguments aiv_ghost_before {Valid} _.
Arguments aiv_instr {Valid} _.
Arguments aiv_ghost_after {Valid} _.
Arguments aiv_block {Valid} _.

(* A contract, as a block: what blkValid_of_loop_contract (GenCompose.v)
   proves valid. *)
Definition selfBlk {Σ} (c : @CFGVerifierContract Σ) : BlkAnnot :=
  {| blk_fixed := Σ ; blk_entry := [ctx] ; blk_contract := c |}.

(* Forget the proofs. *)
Definition eraseV {Valid : BlkAnnot -> Prop} (a : AnnotInstrV Valid) : AnnotInstr :=
  {| ai_ghost_before := aiv_ghost_before a
   ; ai_instr        := aiv_instr a
   ; ai_ghost_after  := aiv_ghost_after a
   ; ai_block        := option_map vb_blk (aiv_block a) |}.

(* A plain instruction: no ghosts, no block.  eraseV takes it to
   AST_AnnotInstr (by reflexivity). *)
Definition AST_AnnotInstrV {Valid : BlkAnnot -> Prop} (i : AST) : AnnotInstrV Valid :=
  MkAnnotInstrV nil i nil None.

Lemma strip_eraseV {Valid} (l : list (AnnotInstrV Valid)) :
  strip (List.map eraseV l) = List.map aiv_instr l.
Proof. unfold strip. rewrite List.map_map. reflexivity. Qed.

(* `strip` commutes with slicing, so a SEGMENT of the annotated program strips
   to the same segment of the AST program.  This is what lets the soundness
   bridge discharge `strip a = cfg_instrs c` for a generated segment contract,
   whose cfg_instrs is `firstn take (skipn skip (strip prog))`. *)
Lemma strip_firstn (n : nat) (l : list AnnotInstr) :
  strip (List.firstn n l) = List.firstn n (strip l).
Proof. unfold strip. now rewrite List.firstn_map. Qed.

Lemma strip_skipn (n : nat) (l : list AnnotInstr) :
  strip (List.skipn n l) = List.skipn n (strip l).
Proof. unfold strip. now rewrite List.skipn_map. Qed.

(* REQUIRED (same trap as Tables.v): RiscvPmp.Sig re-imports ctx.notations,
   whose `_ :: _` Binding notation hijacks list cons. Without this, pattern
   matches on AnnotInstr lists fail with "Found a constructor of inductive
   type Term while a constructor of list is expected". *)
Open Scope list_scope.

(* ======================================================================== *)
(* CFGVerificationDerived                                                  *)
(*                                                                           *)
(* The CFG verifier, structured in four subsections:                        *)
(*   Symbolic  — sexec_cfg_addr and related definitions                 *)
(*   Shallow   — cexec_cfg_addr (concrete, propositional)                   *)
(*   Relational — rexec_cfg_addr (the key soundness bridge via rsolve)  *)
(*   Soundness — ptsto_instrs + the pieces reused by Adequacy.v's myWP2    *)
(*     soundness chain (sound_exec_instruction, ptsto_instrs_lookup)       *)
(* ======================================================================== *)
Section CFGVerificationDerived.

  Import RiscvPmpCFGVerifExecutor.

  (* safeE P: the symbolic proposition P is "safe" — i.e., the verification
     condition holds after erasure of all metadata.  This is the notion of
     validity used in Contracts.cfg_vc (the VERIFICATION CONDITION; it was
     called ValidCFGVerifierContract until 2026-09-22, and that name now
     belongs to the annotation-free semantic form).
     safeE_safe converts to the more basic SymProp.safe form. *)
  Definition safeE {Σ} : 𝕊 Σ -> Prop :=
    fun P => VerificationConditionWithErasure (Erasure.erase_symprop P).

  Definition safeE_safe (p : 𝕊 wnil) (ι : Valuation wnil) : safeE p -> SymProp.safe p [].
  Proof.
    unfold safeE.
    destruct 1 as [H].
    now apply Erasure.erase_safe'.
  Qed.

  Section Symbolic.

    Import ModalNotations.
    Import SStoreSpec (evalStoreSpec).
    Import SHeapSpec SHeapSpec.notations.
    Import asn.notations.
    (* ================================================================== *)
    (* DebugAnnot: AnnotDebugBreak's payload — a (pathcondition, heap)     *)
    (* snapshot at one program point.                                     *)
    (*                                                                     *)
    (* WHY a payload is needed at all: the symbolic heap is an SHeapSpec   *)
    (* ACCUMULATOR, not part of the VC, so the only position it can        *)
    (* otherwise be observed at is the precondition boundary — and a fuel  *)
    (* truncation carries no state either (`error msg => False` in both    *)
    (* `safe` and `safe_debug`).  A debug node planted mid-run is the only *)
    (* way to ask "what does the heap look like HERE".                     *)
    (*                                                                     *)
    (* WHY AN ALIAS AND NOT A RECORD.  The framework's DebugAsn            *)
    (* (theories/Symbolic/Monads.v:71-101) already has exactly these two   *)
    (* fields WITH Subst/SubstLaws/OccursCheck #[export]ed — the three     *)
    (* instances `amsg.mk` requires — so a CFGVer record would be pure     *)
    (* duplication.  It has been written as one three times already (the   *)
    (* reverted sum-type attempt 2274a22b, BlockVer's DebugBlockver, and   *)
    (* once more here on 2026-08-21 before this was noticed).  Do not add  *)
    (* a fourth.                                                          *)
    (*                                                                     *)
    (* But the two are CONCEPTUALLY DISTINCT and expected to diverge, so   *)
    (* ghost code names the payload through this alias rather than saying  *)
    (* DebugAsn directly.  DebugAsn fires when the executor produces or    *)
    (* consumes an `asn.debug` node inside an ASSERTION (Monads.v:1028,    *)
    (* :1075) — its commented-out fields (program context, localstore) are *)
    (* what assertion debugging wants.  A ghost break fires at an          *)
    (* INSTRUCTION BOUNDARY chosen by whoever wrote the program, and would *)
    (* plausibly want the pc or which annotation fired.  Neither field set *)
    (* belongs in the other.  Fork here if that day comes.                 *)
    (*                                                                     *)
    (* `Notation` and not `Definition` so instance resolution needs no     *)
    (* unfolding: `Subst DebugAnnot` IS `Subst DebugAsn`, syntactically.   *)
    (* Caveat: an alias does not change what a dump PRINTS — the           *)
    (* constructor stays MkDebugAsn and the fields stay debug_asn_*, so in *)
    (* a vc_debug output an assertion debug and a ghost break are still    *)
    (* told apart only by position in the tree.  If Phase 3 finds that     *)
    (* ambiguous, THEN a distinct record earns its 25 lines.               *)
    (* ================================================================== *)
    Notation DebugAnnot := DebugAsn.

    (* exec_instruction_prologue i: the Hoare precondition for executing
       instruction i at address a, with np the INCOMING nextpc value.  Asserts:
         pc ↦ a, ptstoinstr a i (instruction ownership), nextpc ↦ np,
         secLeak a (PC is public → same instruction in both worlds).
       After execution, exec_instruction_epilogue i holds:
         pc ↦ an, ptstoinstr a i (unchanged), nextpc ↦ an, secLeak a, secLeak an
       The two assertions together form the frame for one `step` invocation.

       WHY np is a PARAMETER and not `asn.exist "an" ...` (which is what this
       was until 2026-07-31): the prologue is PRODUCED (sexec_instruction
       below), so an existential here becomes a fresh DEMONIC variable in wctx
       on EVERY step, and demonic variables are never unified away, so |wctx|
       grows linearly in steps.  Keeping it flat is worth doing on its own
       merits, but do NOT read this as the cost driver of loop examples: with
       both this and `encoded_instr` fixed at source, |wctx| is measured flat
       (a constant 20.6 live variables per node at every trip count) and
       `vm_compute` is STILL an exact quadratic.  The measured law is
       `work ~ (heap size) x (steps + steps^2)`; see PLAN-encoded-instr.md §9.

       A ∀-parameter is exactly as general as an existential (∀n.{nextpc ↦ n}c{Q}
       and {∃n.nextpc ↦ n}c{Q} are the same statement), so this costs no
       generality, and it is NOT the same as assuming nextpc = pc — which would
       be a real strengthening and was rejected.  The caller supplies a term it
       already holds: after any step the epilogue below gives pc = nextpc = an,
       so from step two onward it is just apc'.  Only the first step needs a
       fresh variable, introduced ONCE in sexec_triple_addr.

       The incoming value is genuinely dead, for the record: fun_step
       (Machine.v) writes `nextpc := pc +ᵇ 4` BEFORE `call execute`.  nextpc IS
       read afterwards — execute_RISCV_JAL/JALR for the link register, and
       tick_pc — but always after that write.

       Full rationale, including why the world-GC that this replaces could not
       be proved sound: PLAN-nextpc-param.md. *)
    Definition exec_instruction_prologue (i : AST) :
      Assertion ([ctx] ▻ ("a":: ty_xlenbits) ▻ ("np":: ty_xlenbits)
                      ▻ ("w":: ty_word)) :=
      pc     ↦ term_var "a" ∗
      asn.chunk (chunk_user ptstoinstr [term_var "a"; term_var "w"; term_val ty_ast i]) ∗
      nextpc ↦ term_var "np" ∗
      asn.formula (formula_secLeak (term_var "a"))
    .

    Definition exec_instruction_epilogue (i : AST) :
      Assertion ([ctx] ▻ ("a":: ty_xlenbits) ▻ ("an":: ty_xlenbits)
                      ▻ ("w":: ty_word)) :=
      pc     ↦ term_var "an" ∗
      asn.chunk (chunk_user ptstoinstr [term_var "a"; term_var "w"; term_val ty_ast i]) ∗
      nextpc ↦ term_var "an" ∗
      asn.formula (formula_secLeak (term_var "a")) ∗
      asn.formula (formula_secLeak (term_var "an"))
    .

    (* inputs:
     * - i: instruction to be executed
     * - a: term representing current pc value.
     * - np: term representing the INCOMING nextpc value (see the prologue's
     *   comment for why this is a parameter rather than an existential).
     * output: term representing nextpc value after executing the instruction.
     *)
    Definition sexec_instruction (i : AST) :
      ⊢ STerm ty_xlenbits -> STerm ty_xlenbits -> STerm ty_word ->
        SHeapSpec (STerm ty_xlenbits) :=
      let inline_fuel := 10%nat in
      fun _ a np w =>
        ⟨ θ1 ⟩ _  <- produce
                       (exec_instruction_prologue i)
                       [env].["a"∷_ ↦ a].["np"∷_ ↦ np].["w"∷_ ↦ w] ;;
        ⟨ θ2 ⟩ _  <- evalStoreSpec (sexec default_config inline_fuel (FunDef step) _) [env] ;;
        ⟨ θ3 ⟩ na <- angelic None _ ;;
        let a3 := persist__term a (θ1 ∘ θ2 ∘ θ3) in
        let w3 := persist__term w (θ1 ∘ θ2 ∘ θ3) in
        ⟨ θ4 ⟩ _  <- consume
                       (exec_instruction_epilogue i)
                       [env].["a"∷_ ↦ a3].["an"∷_ ↦ na].["w"∷_ ↦ w3] ;;
        pure (persist__term na θ4).

    (* ================================================================ *)
    (* PARAMETRIC-BASE SUPPORT — READING GUIDE (Verifier.v side).        *)
    (*                                                                    *)
    (* WHY a term-table executor at all:  a gmap executor dispatching by  *)
    (* `instrs !! v` needs a CONCRETE address v.  With a symbolic base    *)
    (* `p : term_var`, the pc is a term like `p+8` with no concrete       *)
    (* value, so gmap lookup cannot fire.  This term-table executor      *)
    (* instead keys instructions/exits by TERMS and dispatches by         *)
    (* syntactic term-matching (`Term_eqb (peval apc) (peval key)`) —     *)
    (* which works whether the base is a literal (`256+8` folds to        *)
    (* `264`) or a variable (`p+8` matches the key term `p+8`).  It is     *)
    (* the only symbolic executor.                                        *)
    (*                                                                    *)
    (* Follow the chain in this order:                                    *)
    (*   1. SInstrTable/SExitTable, lookup_instr/is_exit — term-keyed tables *)
    (*      and peval-modulo matching (below).                            *)
    (*   2. sexec_cfg_addr / scfg_verification_condition —      *)
    (*      the symbolic executor + VC.                                   *)
    (*   3. itable_rel / etable_rel (applied at w := wlctx Σ)  — "the term *)
    (*      table / exit term mirrors the concrete gmap / exit address at  *)
    (*      valuation ι".  This is the semantic bridge between the two     *)
    (*      worlds.                                                        *)
    (*   4. rexec_cfg_addr  — the gmap concrete executor is refined   *)
    (*      by the term-table symbolic executor UNDER faithfulness.       *)
    (*   5. cexec_triple_addr + refine_guard + rexec_triple_addr  *)
    (*      — the guarded VC refinement: faithfulness is an ASSUMED guard *)
    (*      on the concrete side, discharged end-to-end at the one        *)
    (*      valuation ι = [p ↦ of_N init_addr].                           *)
    (*   6. rcfg_verification_condition  — VC-level refinement,     *)
    (*      the entry point the soundness chain uses.                     *)
    (* The Examples.v side (exit_of_off, itable_faith_of_list,            *)
    (* etable_faith_exit_of_off, gen_contract_param/_rel, concretize_*,   *)
    (* gen_contract_noninterferent_rel) discharges the guard and builds   *)
    (* the base-relative specs; see the reading guide there.              *)
    (* ================================================================ *)

    (* ---------------------------------------------------------------- *)
    (* Table-based executor variants.  Design: instruction dispatch is a  *)
    (* syntactic term-table lookup, `Term_eqb (peval apc) (peval key)`.   *)
    (* No gmap lookup on terms, no offset arithmetic.  Tables are          *)
    (* world-indexed (TYPE-level), since their keys are symbolic terms     *)
    (* that must be persisted across worlds as the executor steps.        *)
    (* ---------------------------------------------------------------- *)


    (* SInstrTable / SExitTable: the symbolic analogues of the gmap `instrs` and *)
    (* exit address -- a table of (address term, instruction) pairs, and  *)
    (* ONE exit term (a list until PLAN-exit-targets.md).  This is the     *)
    (* CONTRACT-LEVEL shape: what table_of_list builds, what itable_rel    *)
    (* relates to the gmap, and what TablesRel.v's faith lemmas discharge. *)
    Definition SInstrTable : TYPE :=
      fun w => list (Term (wctx w) ty_xlenbits * AnnotInstr).

    (* ONE exit term since PLAN-exit-targets.md (it was a list). *)
    Definition SExitTable : TYPE :=
      fun w => Term (wctx w) ty_xlenbits.

    (* SInstrTableW: the EXECUTOR's shape — SInstrTable with a raw instruction
       WORD term added as a middle column.  sexec_cfg_addr runs on this; nothing
       outside this file's Section Symbolic and VerifierRel.v's mirror of it ever
       sees it, which is why table_of_list / Contracts.v / GenContract.v / the
       examples are all untouched by the word threading.

       WHY the word is a COLUMN rather than a parallel address→word table:
       one dispatch point.  A parallel table makes every step do two lookups
       that must agree, forcing a "tables disagree" error case the executor
       cannot rule out and the refinement proof must carry, plus a duplicate
       wtable_rel / persist / subst / faith family alongside itable_rel's.
       Fusing makes disagreement impossible by construction.  (Both shapes were
       implemented; fused is smaller.)

       WHY the word must be carried at all: `encoded_instr` used to be a
       per-step existential in fetch's postcondition, hence a fresh DEMONIC
       variable in wctx on every step, and |wctx| growth is the measured
       dominant cost of loop examples.  It cannot be eliminated in place —
       pure_decode is an uninterpreted Axiom (Machine.v:147) with no
       injectivity, so the word is genuinely not determined by the
       instruction and must be supplied from outside.  The words are
       introduced ONCE for the whole program (sexec_triple_addr below), not
       once per execution step and — since 2026-08-24 — not once per address
       either: there is a SINGLE demonic variable of width word * n and each
       address's word is a bvtake/bvdrop SLICE of it, so a loop re-executing
       the same addresses reuses the same slices every trip.  |Σ| for
       br_divrem is 15 rather than 63 as a result.  PLAN-encoded-instr.md for
       the per-step -> per-address step, PLAN-annotinstr.md's 2026-08-24 log
       for the per-address -> single-variable step. *)
    Definition SInstrTableW : TYPE :=
      fun w => list (Term (wctx w) ty_xlenbits * Term (wctx w) ty_word * AnnotInstr).

    Definition persist_itable {w1 w2} (θ : w1 ⊒ w2) : SInstrTable w1 -> SInstrTable w2 :=
      List.map (fun '(t,i) => (persist__term t θ, i)).
    Definition persist_itableW {w1 w2} (θ : w1 ⊒ w2) : SInstrTableW w1 -> SInstrTableW w2 :=
      List.map (fun '(t,x,i) => (persist__term t θ, persist__term x θ, i)).
    Definition persist_etable {w1 w2} (θ : w1 ⊒ w2) : SExitTable w1 -> SExitTable w2 :=
      fun t => persist__term t θ.

    (* Chunk GC.  Note there is NO justification test of any kind here:    *)
    (* this unconditionally drops every encodes_instr chunk.  That is safe *)
    (* because it fails in the SAFE DIRECTION — dropping leaves the        *)
    (* executor with strictly less, so if a later step needs the chunk its *)
    (* consume_chunk fails and the VC becomes unprovable.  An unjustified  *)
    (* drop costs completeness, never soundness.                          *)
    (*                                                                    *)
    (* Why encodes_instr specifically, and why this is NEEDED rather than  *)
    (* merely nice: encodes_instr is DUPLICABLE (Sig.v), and consuming a   *)
    (* duplicable chunk leaves it in the heap (Chunks.v,                   *)
    (* try_consume_chunk_exact).  So one accumulates per step and never    *)
    (* leaves, each keeping its own "encoded_instr" variable alive in the  *)
    (* heap root — which is exactly what blocks gc_dead_roots below.  The  *)
    (* two GCs are therefore superadditive, not independent wins: this one *)
    (* is what makes "encoded_instr" pass the occurs check at all.         *)
    Definition is_encodes_instr {V : Ty -> Set} (c : GChunk V) : bool :=
      match c with
      | chunk_user encodes_instr _ => true
      | _                          => false
      end.

    Definition gc_heap {Σ} (h : SHeap Σ) : SHeap Σ :=
      List.filter (fun c => negb (is_encodes_instr c)) h.

    Definition chunk_gc {w : World} : SHeapSpec Unit w :=
      fun POST h => POST w acc_refl tt (gc_heap h).

    (* Symbolic mirror of VerifierRel.v's cgc_binds_heap: chunk_gc's bind    *)
    (* rewrites the heap and never moves the world (acc_refl), so binding   *)
    (* it just applies the continuation box unconditionally (T) to the      *)
    (* filtered heap.  Reflexivity because chunk_gc's own acc_refl already  *)
    (* makes SHeapSpec.bind's world bookkeeping collapse away definitionally. *)
    (* USE THIS to eliminate chunk_gc's bind BEFORE letting rsolve near the *)
    (* NEXT bind in the sequence — otherwise the generic RefineCompat/      *)
    (* rsolve machinery treats chunk_gc as if it could move to an arbitrary *)
    (* fresh world, and the resulting (spurious) extra world's accessibility *)
    (* doesn't associate with the rest on the nose (Acc composition isn't   *)
    (* definitionally associative), stalling the proof. *)
    Lemma gc_binds_heap {A w} (f : Box (Impl Unit (SHeapSpec A)) w)
        (Φ : Box (Impl A (Impl (fun w' => SHeap w') (fun w' => 𝕊 w'))) w) (h : SHeap w) :
      SHeapSpec.bind chunk_gc f Φ h = T f tt Φ (gc_heap h).
    Proof. reflexivity. Qed.

    (* ================================================================== *)
    (* Ghost annotations: sexec_ghost interprets ONE annotation,           *)
    (* sexec_ghosts runs an instruction's ghost list in order.             *)
    (*                                                                     *)
    (* Both are ORDINARY SHeapSpec ACTIONS, bound into sexec_cfg_addr's    *)
    (* chain with ⟨θ⟩ _ <- like every other step, and declared with an     *)
    (* implicit {w : World} rather than ⊢ (chunk_gc's shape — see          *)
    (* core-executor-internals for why a niladic ⊢-typed action fails to   *)
    (* elaborate as a bind action).                                        *)
    (*                                                                     *)
    (* THIS FILE PREVIOUSLY USED A Box -> Box TRANSFORMER with a           *)
    (* continuation-nested call site, on the belief that a bound debug     *)
    (* differed from a wrapping one.  It does not: `bind (debug msg (pure  *)
    (* tt)) f` and `debug msg (f …)` are the SAME term, for exactly the    *)
    (* reason gc_binds_heap above holds by reflexivity — `pure` and        *)
    (* `debug` bind at acc_refl, so bind's world bookkeeping collapses     *)
    (* away (checked directly: `reflexivity` closes it in 2 ms).  The      *)
    (* transformer bought nothing and cost readability plus a              *)
    (* guard-checker risk (the recursive call left tail position).          *)
    (*                                                                     *)
    (* What IS true, and is the only real asymmetry: `debug` has no        *)
    (* concrete content — CHeapSpec.debug = fun m => m, the IDENTITY       *)
    (* (theories/Shallow/Monads.v:1112) — whereas call_lemma does.  So on  *)
    (* the RELATIONAL side the debug case cannot go through the ready-made *)
    (* refine_compat_debug (theories/Refinement/Monads.v:1683,1693), which *)
    (* is stated for debug as a transformer.  The lemma case binds on both *)
    (* sides and rsolve dispatches it through ordinary refine_bind (main's *)
    (* BlockVer/PartialVerifier.v closes it with `iApply "IHb"; rsolve`).  *)
    (* Phase 2 therefore needs an INDUCTIVE lemma over an arbitrary ghost  *)
    (* list — see the note on ghost_binds_nil below for why a rewrite in   *)
    (* gc_binds_heap's style cannot substitute for it.                     *)
    (*                                                                     *)
    (* Caveat kept from the reverted attempt (2274a22b), which also used   *)
    (* the action shape: its rexec_ghost hung at compile for 300 s+ and    *)
    (* the root cause was never found.  That risk lives in Phase 2 either  *)
    (* way — the term here is the same under both shapes — so it is not a  *)
    (* reason to distort this definition.                                  *)
    (*                                                                     *)
    (* PHASE 2 OBLIGATION: cexec_cfg_addr must mirror the LEMMA case (not   *)
    (* the debug one).  Nothing needs a new LEnv entry — these invoke       *)
    (* EXISTING lemmas — so there is no soundness debt here, only mirroring. *)
    (*                                                                     *)
    (* FUTURE-PROOFING (checked 2026-08-21, no change needed).  Two further *)
    (* annotation kinds have been discussed, and BOTH fit this signature as *)
    (* it stands — do not widen it for them:                               *)
    (*  - DROP CHUNKS (a user-directed chunk_gc).  Just another action,     *)
    (*    like chunk_gc itself.  Sound for ANY chunk by affineness of iProp *)
    (*    (a fold_right of ∗ can discard a conjunct) — see PLAN-encoded-    *)
    (*    instr.md §11, whose refine_chunk_gc/inst_gc_heap are audited      *)
    (*    Closed under the global context.  So it needs NO LEnv entry and   *)
    (*    no per-use soundness proof; the price is completeness, and it     *)
    (*    fails loudly at the next consume rather than silently.            *)
    (*  - DROP A DEAD LOGICAL VARIABLE.  *** TRIED IN FULL AND CLOSED        *)
    (*    NEGATIVE 2026-08-25.  DO NOT REOPEN WITHOUT READING                *)
    (*    plans/PLAN-lvar-drop.md, which records FIVE verdicts in one day    *)
    (*    and the proved dichotomy that ends them. ***                       *)
    (*                                                                       *)
    (*    The idea is semantically FINE: a variable occurring nowhere in the *)
    (*    present state can never reappear, because every future term is     *)
    (*    built from present ones, and occurs_check                          *)
    (*    (Symbolic/OccursCheck.v:56) decides that on data.  What defeats it *)
    (*    is the MODALITY.  `assuming` (Worlds.v:755) quantifies over the    *)
    (*    FIBRE of an accessibility, and the fibre size IS the freedom the   *)
    (*    accessibility grants.  Shrinking the world needs a substitution    *)
    (*    (acc_subst_right is the only way in), which needs a witness, and   *)
    (*    there are only two kinds:                                          *)
    (*      * a DUMMY value: fibre EMPTY at the generic i, so the hypothesis *)
    (*        is vacuous and the concrete goal is unreachable.               *)
    (*      * the FRESHLY MINTED variable: fibre non-empty, so the crux is   *)
    (*        provable (zz_fresh_witness, Qed) -- but SINGLETON.  zz_pins    *)
    (*        (Qed) shows every fibre element assigns the fresh variable the *)
    (*        value i(x), so the drop consumes exactly the freedom the mint  *)
    (*        created.  It is a RENAME.                                      *)
    (*    A havoc's shallow mirror is a demonic forall w, r |-> w, and       *)
    (*    refining that needs the symbolic side to cover every w.  A pinned  *)
    (*    fibre cannot.  Compare assuming_acc_snoc_right (UnifLogic.v:1248), *)
    (*    where a bare mint gives a genuine forall over ALL values.          *)
    (*                                                                       *)
    (*    SO: within the existing Acc machinery you cannot both shrink Sigma *)
    (*    and grant freedom.  Any fix is a NEW ACCESSIBILITY in Worlds.v     *)
    (*    whose `assuming` is forgetting-based rather than fibre-based --    *)
    (*    a framework change, not a client-side trick, and not something to  *)
    (*    attempt from this file.                                            *)
    (*                                                                       *)
    (*    THE HEURISTIC WORTH KEEPING, for any future question of this kind: *)
    (*    compute the FIBRE of the accessibility first -- empty, singleton   *)
    (*    or full.  All five verdicts on this question would have been       *)
    (*    settled immediately by asking that, and four rounds of reasoning   *)
    (*    settled none of them.                                              *)
    (*                                                                       *)
    (*    Motivation, still valid, and the measured alternative: an          *)
    (*    abstraction lemma shrinks terms but leaves its old binders in      *)
    (*    Sigma (demonicv_prune, Propositions.v:1175, collapses only on      *)
    (*    `block`), and variable count is quadratic in lookup cost           *)
    (*    (diagnostics/lvar-lookup-cost-drivers.md).  What DOES pay, and is  *)
    (*    landed: havoc fewer registers -- 2.66x at n=16, and it reaches     *)
    (*    br_divrem's real 31 trips (diagnostics/havoc-abstraction-          *)
    (*    payoff.md 8).                                                      *)
    (*                                                                       *)
    (*    Keep the contrast with DROP CHUNKS above: discarding a RESOURCE is *)
    (*    sound for any chunk by affineness and fails loudly at the next     *)
    (*    consume, whereas discarding a BINDER is sound only under the       *)
    (*    occurs_check and, without it, silently changes which statement was *)
    (*    proved.  The check is not bookkeeping; it is the proof.            *)
    (* ================================================================== *)
    Definition sexec_ghost (a : Annot) {w : World} : SHeapSpec Unit w :=
      match a with
      | AnnotDebugBreak =>
          debug
            (fun (h0 : SHeap w) =>
               amsg.mk {| debug_asn_pathcondition := wco w
                        ; debug_asn_heap          := h0 |})
            (pure tt)
      | AnnotLemmaInvocation l es =>
          (* PHASE 4 SPIKE (branch issue/annot-havoc-spike): this case is now
             REAL on the symbolic side only.  It was an `error` stub whose
             comment recorded the exact body to write, which is what is
             written here — LEnv QUALIFIED, because MakeExecutor does not
             re-export its Specification argument (Spec.v:720/723) and a bare
             `LEnv` fails under `make` while rocq_compile_file's dune fallback
             accepts it.  `es` lives at the empty program context, so the
             store passed to seval_exps is `[env]`.

             *** THE TWO SIDES ARE DELIBERATELY OUT OF SYNC ON THIS BRANCH. ***
             VerifierRel.v's cexec_ghost still returns `pure tt` and
             Adequacy.v still rewrites with cexec_ghosts_pure, so the HEAVY
             branch (SpecIris → … → Results) does NOT build here.  That is
             intentional and bounded: the spike measures whether a havoc at a
             loop head resets br_divrem's 10.5x/trip term growth, and a dump
             needs no VC proof, no refinement and no adequacy — only the light
             branch (Spec → Verifier → Tables → Contracts → GenContract →
             Example files).  Making the concrete side real without the soundness
             work is the mistake that produced the 2026-08-21 Adequacy blocker
             (a symbolic `error` refines anything; `pure tt` does not).  If
             this spike pays off, Phase 4 proper resyncs both sides:
             cexec_ghost calls CHeapSpec.call_lemma, rexec_ghost uses the
             ready-made refine_compat_call_lemma (Refinement/Monads.v:1875),
             and cexec_ghosts_pure is DELETED in favour of an inductive
             sound_cexec_ghosts built from call_lemma_sound
             (MicroSail/ShallowSoundness.v:91) + lemSemCFGVerif
             (SpecIris.v:364), following iris_rule_stm_lemmak's three-line
             discharge (BinaryInstance.v:196). *)
          call_lemma (RiscvPmpCFGVerifSpec.LEnv l) (seval_exps [env] es)
      | AnnotCLemma k =>
          call_lemma (clem_lemma k) [env]
      end.

    (* Recurses in list order, so the first annotation runs first.  `nil` is
       `pure tt`, whose bind collapses definitionally — see ghost_binds_nil
       below, which is what makes cost-neutrality for unannotated programs a
       checked fact rather than an assertion. *)
    Fixpoint sexec_ghosts (gs : list Annot) {w : World} : SHeapSpec Unit w :=
      match gs with
      | nil      => pure tt
      | a :: gs' => ⟨ θ ⟩ _ <- sexec_ghost a ;; sexec_ghosts gs'
      end.

    (* A SELF-TEST, not machinery — nothing consumes it.  It pins the      *)
    (* migration's central cost claim: an instruction with no ghosts       *)
    (* contributes NOTHING to the term, because binding `sexec_ghosts nil` *)
    (* is definitionally the same as not binding at all.  That is why all  *)
    (* 12 existing examples' VCs are untouched.                            *)
    (*                                                                     *)
    (* Do NOT mistake this for gc_binds_heap's counterpart.  gc_binds_heap *)
    (* works as a rewrite in rexec_cfg_addr because `chunk_gc` is a CLOSED *)
    (* term, so one equation covers every use.  `sexec_ghosts` is applied  *)
    (* to `ai_ghost_before ai` with `ai` an OPAQUE variable coming out of  *)
    (* lookup_instr, so in the refinement proof the ghost list is          *)
    (* ARBITRARY and no finite set of instances can discharge it.  Phase 2 *)
    (* needs an INDUCTIVE relational lemma over `gs` (rexec_ghosts) — the  *)
    (* one that hung at 2274a22b.  Corollary worth stating plainly:        *)
    (* sexec_cfg_addr's shape has changed FOR THE PROOF whether or not any *)
    (* program ever writes a ghost; only the computed VC is unaffected.    *)
    Example ghost_binds_nil {A w} (f : Box (Impl Unit (SHeapSpec A)) w)
        (Φ : Box (Impl A (Impl (fun w' => SHeap w') (fun w' => 𝕊 w'))) w)
        (h : SHeap w) :
      SHeapSpec.bind (sexec_ghosts nil) f Φ h = T f tt Φ h.
    Proof. reflexivity. Qed.

    (* ================================================================== *)
    (* AUTO-OPEN (PLAN-arrv-auto D3).  Before a LOAD/STORE whose address   *)
    (* is the START of a NONEMPTY-looking `arrv` (count not peval'd to 0)  *)
    (* of the access's width, and which has no `ptstomem(_readonly)` cell  *)
    (* yet, run that array's `take_first`.  A PURE scan of                 *)
    (* the heap that only CHOOSES a ghost: what runs is the ordinary CLem  *)
    (* (its premise `n ≠ 0` included), so soundness is take_first's and    *)
    (* the concrete mirror may pick the lemma list angelically.  The scan   *)
    (* reads the address exactly as execute_LOAD/STORE forms it            *)
    (* (`rs1 +ᵇ sext imm`, Machine.v) and compares modulo peval, as         *)
    (* lookup_instr does.  No match: `[]`, whose bind collapses             *)
    (* (ghost_binds_nil), so a program without arrays is unaffected.        *)
    (* ================================================================== *)
    Definition ww_bytes (wd : WordWidth) : nat :=
      match wd with BYTE => 1 | HALF => 2 | WORD => 4 end.

    (* base register, offset, width in bytes *)
    Definition mem_access (i : AST) : option (RegIdx * bv 12 * nat) :=
      match i with
      | LOAD imm rs1 _ _ wd => Some (rs1, imm, ww_bytes wd)
      | STORE imm _ rs1 wd  => Some (rs1, imm, ww_bytes wd)
      | _                   => None
      end.

    (* a cell already open at p: writable or read-only *)
    Definition chunk_cell_at {Σ} (p : Term Σ ty_xlenbits) (c : Chunk Σ) : bool :=
      match c with
      | chunk_user (ptstomem _) ts          => Term_eqb (peval (env.head (env.tail ts))) p
      | chunk_user (ptstomem_readonly _) ts => Term_eqb (peval (env.head (env.tail ts))) p
      | _                                   => false
      end.

    (* an arrv [a; n; e; vs] of width wb starting at p, NOT an empty seed
       (count peval'd to the literal 0).  The cell test is syntactic and can
       miss a cell (peval keeps `s - c` and `s + 0xffffffff * c` apart), and
       an empty array is what typically starts at an already-open cell: a
       done prefix whose end is the cursor.  Its take_first can only fail. *)
    Definition chunk_arrv_at {Σ} (p : Term Σ ty_xlenbits) (wb : nat) (c : Chunk Σ) :
        option (nat * Z * string) :=
      match c with
      | chunk_user (arrv w s t) ts =>
          let a := env.head (env.tail (env.tail (env.tail ts))) in
          let n := env.head (env.tail (env.tail ts)) in
          if andb (andb (Nat.eqb w wb) (Term_eqb (peval a) p))
                  (negb (Term_eqb (peval n) (term_val ty_xlenbits bv.zero)))
          then Some (w, s, t) else None
      | _ => None
      end.

    Fixpoint first_some {A B} (f : A -> option B) (l : list A) : option B :=
      match l with
      | nil       => None
      | cons x l' => match f x with Some y => Some y | None => first_some f l' end
      end.

    (* what auto_open opened: (width, stride, tag, the cell's address) per
       take, newest first.  Executor state (PLAN-arrv-auto D4, Emiel
       "Executor argument"): sexec_cfg_addr carries it like `trans`, and
       auto_close folds back exactly these cells, never one a WRITTEN take
       opened (CheckScalarParamLoop2 leaves those to its post). *)
    Definition SOpened (w : World) : Type :=
      list (nat * Z * string * Term (wctx w) ty_xlenbits).

    Definition persist_opened {w1 w2 : World} (θ : w1 ⊒ w2) (os : SOpened w1) :
        SOpened w2 :=
      List.map (fun e => match e with (k, s, t, p) => (k, s, t, persist__term p θ) end) os.

    (* the take auto_open chooses: its (width, stride, tag) and the address *)
    Definition auto_open_pick {Σ} (i : AST) (h : SHeap Σ) :
        option (nat * Z * string * Term Σ ty_xlenbits) :=
      match mem_access i with
      | Some (rs1, imm, wb) =>
          match reg_convert rs1 with
          | Some r =>
              match find_chunk_ptsreg_precise r h with
              | Some (t, _) =>
                  let p := peval (term_binop bop.bvadd t
                                    (term_val ty_xlenbits (bv.sext imm))) in
                  if List.existsb (chunk_cell_at p) h then None
                  else match first_some (chunk_arrv_at p wb) h with
                       | Some (k, s, tg) => Some (k, s, tg, p)
                       | None   => None
                       end
              | None => None
              end
          | None => None
          end
      | None => None
      end.

    (* chunk_gc's pattern: read the heap, then run what it chose; record it *)
    Definition auto_open (i : AST) {w : World} (os : SOpened w) : SHeapSpec SOpened w :=
      fun Φ h =>
        match auto_open_pick i h with
        | Some (k, s, t, p) =>
            sexec_ghosts [AnnotCLemma (clem_arrv_take_first k s t)]
              (fun w1 θ1 _ h1 => Φ w1 θ1 (persist_opened θ1 (cons (k, s, t, p) os)) h1) h
        | None => Φ w acc_refl os h
        end.

    (* everything before the instruction: the written ghosts, then the
       automatic opens (on the heap the written ghosts left) *)
    Definition sexec_before (ai : AnnotInstr) {w : World} (os : SOpened w) :
        SHeapSpec SOpened w :=
      ⟨ θ ⟩ _ <- sexec_ghosts (ai_ghost_before ai) ;;
      auto_open (ai_instr ai) (persist_opened θ os).

    (* AUTO-CLOSE (PLAN-arrv-auto D4).  Run at a LOOP VC's stop (self = Some,
       sexec_cfg_addr's exit arm), just before the post is consumed: it folds
       back the cells auto_open opened, so the post can state the arrays
       whole.  Like auto_open it is a pure heap scan that only CHOOSES ghosts;
       each one's premises are still proved by the lemma's own consume.
       Per opened (w, s, t, p), newest first, when a writable width-w cell is
       still at p and a tag-t arrv of width w, stride s is based at
       peval (p + s): clem_arrv_count0 on that array if its count pevals to 0
       (the remainder of the last take, whose value the post needs as []),
       then clem_arrv_add_first; the array's base becomes p.  Matching is
       syntactic modulo peval. *)
    (* (w, s, t, base, count pevals to 0) *)
    Definition close_arr (Σ : LCtx) : Type :=
      (nat * Z * string * Term Σ ty_xlenbits * bool)%type.

    Definition chunk_close_arr {Σ} (c : Chunk Σ) : option (close_arr Σ) :=
      match c with
      | chunk_user (arrv w s t) ts =>
          Some (w, s, t, peval (env.head (env.tail (env.tail (env.tail ts)))),
                Term_eqb (peval (env.head (env.tail (env.tail ts))))
                         (term_val ty_xlenbits bv.zero))
      | _ => None
      end.

    Definition chunk_close_cell {Σ} (c : Chunk Σ) : option (nat * Term Σ ty_xlenbits) :=
      match c with
      | chunk_user (ptstomem w) ts => Some (w, peval (env.head (env.tail ts)))
      | _ => None
      end.

    Fixpoint somes {A B} (f : A -> option B) (l : list A) : list B :=
      match l with
      | nil => nil
      | cons x l' => match f x with
                     | Some y => cons y (somes f l')
                     | None => somes f l'
                     end
      end.

    (* fold the opened cell (k, s, t, p) into the array based at p + s *)
    Fixpoint fold_into {Σ} (k : nat) (s : Z) (t : string) (p : Term Σ ty_xlenbits)
        (arrs : list (close_arr Σ)) : option (list CLem * list (close_arr Σ)) :=
      match arrs with
      | nil => None
      | cons (k', s', t', b, z) arrs' =>
          if andb (andb (Nat.eqb k k') (Z.eqb s s'))
                  (andb (String.eqb t t') (Term_eqb (peval (clem_off p s)) b))
          then Some (app (if andb z (Nat.ltb 0 k) then [clem_arrv_count0 k s t] else nil)
                         [clem_arrv_add_first k s t],
                     cons (k, s, t, p, false) arrs')
          else match fold_into k s t p arrs' with
               | Some (ks, r) => Some (ks, cons (k', s', t', b, z) r)
               | None => None
               end
      end.

    Fixpoint close_opened {Σ} (cells : list (nat * Term Σ ty_xlenbits))
        (os : list (nat * Z * string * Term Σ ty_xlenbits)) (arrs : list (close_arr Σ))
        : list CLem :=
      match os with
      | nil => nil
      | cons (k, s, t, p0) os' =>
          let p := peval p0 in
          if List.existsb (fun c => andb (Nat.eqb (fst c) k) (Term_eqb (snd c) p)) cells
          then match fold_into k s t p arrs with
               | Some (ks, arrs') => app ks (close_opened cells os' arrs')
               | None => close_opened cells os' arrs
               end
          else close_opened cells os' arrs
      end.

    (* the heap holds exactly one arrv of width k, stride s, tag t: its
       angelic match cannot branch *)
    Definition close_shape_unique {Σ} (k : nat) (s : Z) (t : string)
        (arrs : list (close_arr Σ)) : bool :=
      Nat.eqb (List.length (List.filter (fun a => match a with
                 | (k', s', t', _, _) =>
                     andb (andb (Nat.eqb k k') (Z.eqb s s')) (String.eqb t t')
                 end) arrs)) 1.

    (* First clem_arrv_count0 on every count-0 array whose shape is unique
       (its value becomes [] before the post is consumed), then the folds.
       A count0 on a same-shape array would open an angelic choice, and an
       equation assumed inside it cannot be substituted into facts assumed
       before it (RsaMemcpy valid_ml_loop in its pre-P3 done-array form:
       `rest = []` stranded below `vs = done ++ rest`, PLAN-arrv-auto
       "D4 RESULT"; the suffix form has no same-shape pair there). *)
    Definition auto_close_lems {Σ} (os : list (nat * Z * string * Term Σ ty_xlenbits))
        (h : SHeap Σ) : list Annot :=
      let arrs := somes chunk_close_arr h in
      let c0 := List.flat_map (fun a => match a with
                  | (k, s, t, _, z) =>
                      if andb (andb z (Nat.ltb 0 k)) (close_shape_unique k s t arrs)
                      then [clem_arrv_count0 k s t] else nil
                  end) arrs in
      let arrs' := List.map (fun a => match a with
                  | (k, s, t, b, z) =>
                      (k, s, t, b, andb z (negb (close_shape_unique k s t arrs))) end) arrs in
      List.map AnnotCLemma
        (app c0 (close_opened (somes chunk_close_cell h) os arrs')).

    Definition auto_close {w : World} (os : SOpened w) : SHeapSpec Unit w :=
      fun Φ h => sexec_ghosts (auto_close_lems os h) Φ h.

    (* lookup_instr / is_exit: syntactic-modulo-peval matching of the     *)
    (* current pc term against the table keys.  `peval` on BOTH sides is  *)
    (* required: solver substitutions leave keys unnormalized             *)
    (* (e.g. `8 ⊕ 256`) while the semantics-produced pc is normalized      *)
    (* (`264`); peval reconciles the two before the syntactic Term_eqb    *)
    (* comparison.  Do not drop either peval call. *)
    (* Returns the word term AND the instruction: one lookup, so the two    *)
    (* can never disagree. *)
    (* NB an entry is ((addr, word), ast), so the key projection needs the   *)
    (* three-place pattern `'(t,_,_)`, not `'(t,_)`. *)
    Definition lookup_instr {w} (tbl : SInstrTableW w)
        (apc : STerm ty_xlenbits w) : option (Term (wctx w) ty_word * AnnotInstr) :=
      option_map (fun '(_,x,i) => (x,i))
        (List.find (fun '(t,_,_) => Term_eqb (peval apc) (peval t)) tbl).
    Definition is_exit {w} (exits : SExitTable w)
        (apc : STerm ty_xlenbits w) : bool :=
      Term_eqb (peval apc) (peval exits).

    (* THE LOOP HEAD (PLAN-loop-rule.md, decision L7): the address a loop VC
       also stops at, i.e. its back edge.  It is the table's FIRST key, the
       contract's placement at offset 0 (table_of_list builds the table in
       order from offset 0), compared exactly as lookup_instr compares keys.
       Read off the table rather than passed separately, so it is persisted
       with the table and needs no relation of its own.  That this first key
       IS the placement for the loop VC's table is a lemma, not a
       convention: Contracts.is_head_table_of_list. *)
    Definition is_head {w} (tbl : SInstrTableW w)
        (apc : STerm ty_xlenbits w) : bool :=
      match tbl with
      | (t,_,_) :: _ => Term_eqb (peval apc) (peval t)
      | nil          => false
      end.

    (* A BLOCK'S CODE IS REALLY IN THE PROGRAM (PLAN-valid-blk-annot.md §1c):
       every instruction of the block's contract sits at its address, from
       `apc` on in steps of 4, in this table.  Checked at the firing site, so
       the soundness proof reads containment off the concrete run instead of
       taking it as a per-program premise (it replaced blocksSoundAt's
       containment conjunct and Adequacy.blk_span_sub).  The k-th
       instruction is looked up at `apc + 4k` (an offset, see below); the
       concrete side still steps `bv.add v 4` as instrs_of_list does, and
       blk_code_in_sound bridges the two.  peval reassociates the key against
       the `off + base` keys table_of_list builds.  No variables are
       allocated. *)
    (* The walk carries a byte OFFSET k and looks up apc + k: the key is
       depth 2 for any block length.  It used to step `apc + 4` per
       instruction, nesting one level each time, and past 64 levels peval's
       ring normal form (qfuel) no longer folds it -- a block longer than 63
       instructions failed its own check (the parametric muladd tail, 159;
       2026-10-01).  `peval` in the recursive call's ARGUMENT instead hung the
       Fixpoint's elaboration, hence the offset. *)
    Fixpoint blk_code_in_at {w} (tbl : SInstrTableW w) (apc : STerm ty_xlenbits w)
        (k : N) (l : list AST) : bool :=
      match l with
      | nil     => true
      | i :: l' =>
          match lookup_instr tbl (term_bvadd apc (term_val ty_xlenbits (bv.of_N k))) with
          | Some (_, ai) =>
              if eq_dec (ai_instr ai) i
              then blk_code_in_at tbl apc (k + 4) l'
              else false
          | None => false
          end
      end.

    Definition blk_code_in {w} (tbl : SInstrTableW w) (apc : STerm ty_xlenbits w)
        (l : list AST) : bool :=
      blk_code_in_at tbl apc 0 l.

    (* --- Self-tests (cheap sanity anchors for lookup_instr / is_exit /   *)
    (* peval; NOT part of the soundness chain). *)
    Section TableLookupSelfTests.
      Let w1 : World := wlctx ([ctx] ▻ "p"∷ty_xlenbits).
      Let p1 : Term (wctx w1) ty_xlenbits := term_var "p".
      Let instrA : AST := RTYPE (bv.of_N 1) (bv.of_N 0) (bv.of_N 2) RISCV_SUB.
      Let instrB : AST := RTYPE (bv.of_N 2) (bv.of_N 1) (bv.of_N 0) RISCV_SUB.
      Let wA : Term (wctx w1) ty_word := term_val ty_word (bv.of_N 11).
      Let wB : Term (wctx w1) ty_word := term_val ty_word (bv.of_N 22).
      Let tbl1 : SInstrTableW w1 :=
        [ (p1, wA, AST_AnnotInstr instrA)
        ; (term_bvadd (term_val ty_xlenbits (bv.of_N 4)) p1, wB, AST_AnnotInstr instrB)
        ]%list.

      (* pc = 4 ⊕ p matches the second table entry, yielding ITS word too. *)
      Example lookup_instr_hit :
        lookup_instr tbl1 (term_bvadd (term_val ty_xlenbits (bv.of_N 4)) p1)
        = Some (wB, AST_AnnotInstr instrB).
      Proof. vm_compute. reflexivity. Qed.

      (* pc = 8 ⊕ p matches no key in tbl1. *)
      Example lookup_instr_miss :
        lookup_instr tbl1 (term_bvadd (term_val ty_xlenbits (bv.of_N 8)) p1) = None.
      Proof. vm_compute. reflexivity. Qed.

      (* peval reconciliation: an unnormalized solver-substituted key     *)
      (* (8 ⊕ 256) and a normalized concrete pc (264) compare equal after *)
      (* peval on both sides. *)
      Example peval_reconcile :
        Term_eqb (peval (term_val ty_xlenbits (bv.of_N 260) : Term (wctx w1) ty_xlenbits))
          (peval (term_bvsub (term_bvadd (term_val ty_xlenbits (bv.of_N 8)) (term_val ty_xlenbits (bv.of_N 256)))  (term_val ty_xlenbits (bv.of_N 4))))
        = true.
      Proof. vm_compute. reflexivity. Qed.

      (* blk_code_in: the code at p is [A; B]; a wrong instruction or one past
         the table's end fails. *)
      Example blk_code_in_hit : blk_code_in tbl1 p1 [instrA; instrB] = true.
      Proof. vm_compute. reflexivity. Qed.
      Example blk_code_in_miss :
        (blk_code_in tbl1 p1 [instrA; instrA], blk_code_in tbl1 p1 [instrA; instrB; instrA])
        = (false, false).
      Proof. vm_compute. reflexivity. Qed.
    End TableLookupSelfTests.

    (* sexec_cfg_addr: the symbolic CFG executor.  Fuel-guarded,       *)
    (* angelic_binary between exit/execute at each step, dispatching via   *)
    (* lookup_instr/is_exit — a syntactic term-table match modulo peval —  *)
    (* instead of a concrete-literal gmap lookup, so apc may stay symbolic  *)
    (* (`term_get_val` does not appear).  tbl/exits are threaded as        *)
    (* ARGUMENTS through the recursion since they are world-dependent,     *)
    (* persisted at each step via persist_itable / persist_etable.          *)
    (* anp: the current nextpc value, threaded rather than re-quantified    *)
    (* per step (exec_instruction_prologue's comment says why).  In every   *)
    (* recursive call it and the pc are the SAME term apc', because the     *)
    (* epilogue establishes pc = nextpc = an after each step; they are      *)
    (* separate parameters only so the FIRST step, which genuinely does not *)
    (* know nextpc, can differ. *)
    (* ================================================================== *)
    (* PHASE 3 (PLAN-dropk.md §6): the dead-logical-variable liveness       *)
    (* computation and the drop loop.                                      *)
    (*                                                                     *)
    (* NOT YET WIRED INTO sexec_cfg_addr — that is Phase 4, and it changes  *)
    (* the VC, which breaks rexec_cfg_addr until Phase 5 re-pairs it.       *)
    (* Everything here is dead code today and the gate is green with it.    *)
    (*                                                                     *)
    (* The plan warned that this needs a DEPENDENT FOLD (each step's type   *)
    (* mentioning the previous step's smaller context).  It does not, and   *)
    (* avoiding it is the whole shape below: rather than computing a SET of *)
    (* dead variables and removing them together, `drop_dead` finds ONE,    *)
    (* drops it as a single step, and RE-SCANS at the new world.  Recursion *)
    (* is on fuel; nothing is dependently folded.                           *)
    (* ================================================================== *)

    (* Enumerate a context with its In-proofs.  Also not a dependent fold:   *)
    (* every proof in the result lives at the one fixed Γ.                   *)
    Fixpoint all_ins (Γ : LCtx) : list (sigT (fun b => (b ∈ Γ)%katamaran)) :=
      match Γ with
      | ctx.nil       => List.nil
      | ctx.snoc Δ b0 =>
          cons (existT b0 ctx.in_zero)
            (List.map (fun p => existT (projT1 p) (ctx.in_succ (projT2 p))) (all_ins Δ))
      end.

    Definition oc_ok {AT} `{OccursCheck AT} {Σ} {b}
        (bIn : (b ∈ Σ)%katamaran) (a : AT Σ) : bool :=
      match occurs_check bIn a with Some _ => true | None => false end.

    (* SHORT-CIRCUITING forallb, and the reason every `&&` in this block is
       spelled as a nested `if`.  `List.forallb` is `f a && forallb f l'`, and
       `&&` is `andb` -- a FUNCTION -- so under the call-by-value `vm_compute`
       BOTH arguments are evaluated and the walk never stops early.  Writing
       the match by hand makes the VM take exactly one branch.  Measured on a
       closed probe: `andb cheap_false slow` 1.416 s vs
       `if cheap_false then slow else false` 0.000 s.  This matters here and
       almost nowhere else, because `var_dead` runs once per LOGICAL VARIABLE
       per drop attempt per step and its roots include the O(K) instruction
       table -- so a non-short-circuiting conjunction re-walks the whole
       program for every candidate even after the variable has been found. *)
    Fixpoint forallb_sc {A} (f : A -> bool) (l : list A) : bool :=
      match l with
      | List.nil       => true
      | List.cons a l' => if f a then forallb_sc f l' else false
      end.

    Lemma forallb_sc_spec {A} (f : A -> bool) (l : list A) :
      forallb_sc f l = List.forallb f l.
    Proof.
      induction l as [|a l' IH]; cbn; [reflexivity|].
      destruct (f a); cbn; [exact IH|reflexivity].
    Qed.

    (* SInstrTableW / SExitTable are bespoke tuple-lists with no OccursCheck
       instance, so the check is spelled out over their TERM columns rather
       than adding instances to theories/.  The AnnotInstr payload is
       world-independent and cannot mention a logical variable. *)
    Definition itableW_free {w : World} {b} (bIn : (b ∈ w)%katamaran)
        (tbl : SInstrTableW w) : bool :=
      forallb_sc (fun e => match e with (t, x, _) =>
                      oc_ok (AT := STerm ty_xlenbits) bIn t
                      && oc_ok (AT := STerm ty_word) bIn x end) tbl.

    Lemma itableW_free_forallb {w : World} {b} (bIn : (b ∈ w)%katamaran)
        (tbl : SInstrTableW w) :
      itableW_free bIn tbl =
      List.forallb (fun e => match e with (t, x, _) =>
                      oc_ok (AT := STerm ty_xlenbits) bIn t
                      && oc_ok (AT := STerm ty_word) bIn x end) tbl.
    Proof. apply forallb_sc_spec. Qed.

    Definition etable_free {w : World} {b} (bIn : (b ∈ w)%katamaran)
        (exits : SExitTable w) : bool :=
      oc_ok (AT := STerm ty_xlenbits) bIn exits.

    (* auto_open's record (D4): only its address column is a term *)
    Definition opened_free {w : World} {b} (bIn : (b ∈ w)%katamaran)
        (os : SOpened w) : bool :=
      forallb_sc (fun e => match e with (_, _, _, p) =>
                      oc_ok (AT := STerm ty_xlenbits) bIn p end) os.

    (* ALL the roots.  `trans` is the one that is easy to forget and the one
       whose omission would be UNSOUND rather than merely incomplete — see
       sexec_cfg_addr's comment below and PLAN-dropk.md §4bis. *)
    Definition var_dead {Σ0 : LCtx} {w : World} {b}
        (bIn : (b ∈ w)%katamaran)
        (trans : Sub Σ0 w) (tbl : SInstrTableW w) (exits : SExitTable w)
        (os : SOpened w) (apc anp : Term (wctx w) ty_xlenbits) (wd : Term (wctx w) ty_word)
        (h : SHeap (wctx w)) : bool :=
      (* ORDER IS DELIBERATE and is half of the fix: cheapest and
         most-likely-to-hit roots first, the O(K) instruction table LAST.  The
         variables this is asked about are havoced registers, whose occurrence
         is in the heap -- so for them the table is now never walked at all.
         `wd` is REDUNDANT-but-true: it is one of the table's word column, so
         itableW_free below already implies it.  It is listed anyway because the
         drop's continuation captures `wd` and so the Factors CARRIER must cover
         it -- and the carrier is read off this conjunction (PLAN-dropk.md §15).
         See forallb_sc above for why these are nested `if`s and not `&&`. *)
      if oc_ok (AT := STerm ty_xlenbits) bIn apc then (
      if oc_ok (AT := STerm ty_xlenbits) bIn anp then (
      if oc_ok (AT := STerm ty_word) bIn wd then (
      if oc_ok (AT := Sub Σ0) bIn trans then (
      if oc_ok (AT := SHeap) bIn h then (
      if oc_ok (AT := PathCondition) bIn (wco w) then (
      if opened_free bIn os then (
      if etable_free bIn exits then
        itableW_free bIn tbl
      else false)
      else false)
      else false)
      else false)
      else false)
      else false)
      else false)
      else false.

    (* Bridge back to the original conjunction, IN THE ORIGINAL ORDER, so that
       VerifierRel.v's wb_bundle can keep peeling it with andb_true_iff. *)
    Lemma var_dead_andb {Σ0 : LCtx} {w : World} {b}
        (bIn : (b ∈ w)%katamaran)
        (trans : Sub Σ0 w) (tbl : SInstrTableW w) (exits : SExitTable w)
        (os : SOpened w)
        (apc anp : Term (wctx w) ty_xlenbits) (wd : Term (wctx w) ty_word)
        (h : SHeap (wctx w)) :
      var_dead bIn trans tbl exits os apc anp wd h =
        (oc_ok (AT := PathCondition) bIn (wco w)
         && oc_ok (AT := SHeap) bIn h
         && oc_ok (AT := Sub Σ0) bIn trans
         && oc_ok (AT := STerm ty_xlenbits) bIn apc
         && oc_ok (AT := STerm ty_xlenbits) bIn anp
         && itableW_free bIn tbl
         && etable_free bIn exits
         && oc_ok (AT := STerm ty_word) bIn wd
         && opened_free bIn os).
    Proof.
      unfold var_dead.
      destruct (oc_ok (AT := STerm ty_xlenbits) bIn apc),
               (oc_ok (AT := STerm ty_xlenbits) bIn anp),
               (oc_ok (AT := STerm ty_word) bIn wd),
               (oc_ok (AT := Sub Σ0) bIn trans),
               (oc_ok (AT := SHeap) bIn h),
               (oc_ok (AT := PathCondition) bIn (wco w)),
               (opened_free bIn os),
               (etable_free bIn exits),
               (itableW_free bIn tbl); reflexivity.
    Qed.

    (* The witness term is needed for the ACCESSIBILITY, not for the tree:
       calling the continuation at the smaller world needs a Sub with an entry
       for every variable, x included.  `ty.inhabit`'s None on
       enum/tuple/union/record therefore still under-approximates — but every
       variable we actually want to drop is a havoced register, i.e. bvec, and
       `inhabit (bvec n) = Some bv.zero`. *)
    Definition drop_candidate (w : World) : Type :=
      sigT (fun b : LVar∷Ty =>
        sigT (fun bIn : (b ∈ w)%katamaran =>
          Term (@ctx.remove _ (wctx w) b bIn) (type b))).

    Definition find_dead {Σ0 : LCtx} {w : World}
        (trans : Sub Σ0 w) (tbl : SInstrTableW w) (exits : SExitTable w)
        (os : SOpened w) (apc anp : Term (wctx w) ty_xlenbits) (wd : Term (wctx w) ty_word)
        (h : SHeap (wctx w))
        : option (drop_candidate w) :=
      List.fold_right
        (fun p acc =>
           match acc with
           | Some _ => acc
           | None =>
               if var_dead (projT2 p) trans tbl exits os apc anp wd h
               then match ty.inhabit (type (projT1 p)) with
                    | Some v => Some (existT (projT1 p)
                                        (existT (projT2 p)
                                           (term_val (type (projT1 p)) v)))
                    | None   => None
                    end
               else None
           end)
        None (all_ins (wctx w)).

    (* One drop per iteration, re-scanning at the new world.  `fuel` bounds the
       number of drops per call; |wctx w| is the natural bound.

       Note `@acc_subst_right` and `@SymProp.dropk` are applied with `@`: both
       have trailing implicits that make their `x` argument maximally inserted,
       so the un-`@`-ed form silently shifts `name b` onto the witness slot. *)
    Fixpoint drop_dead (fuel : nat) {Σ0 : LCtx} {w : World}
        (trans : Sub Σ0 w) (tbl : SInstrTableW w) (exits : SExitTable w)
        (os : SOpened w) (apc anp : Term (wctx w) ty_xlenbits) (wd : Term (wctx w) ty_word)
        {struct fuel} : SHeapSpec Unit w :=
      match fuel with
      | O   => SHeapSpec.pure tt
      | S n =>
          fun POST h =>
            match find_dead trans tbl exits os apc anp wd h with
            | None   => POST w acc_refl tt h
            | Some c =>
                let b   := projT1 c in
                let bIn := projT1 (projT2 c) in
                let t0  := projT2 (projT2 c) in
                match occurs_check bIn h with
                | None    => POST w acc_refl tt h   (* unreachable: find_dead checked it *)
                | Some h' =>
                    (* Convoy match: the drop's forward accessibility needs the
                       occurs-check EQUATION, not just its success, so that it
                       can target `wdrop w x` — the same world `psafe (dropk …)`
                       is defined at.  Using acc_subst_right here would land at
                       `wsubst w x t0`, only propositionally equal, and force a
                       dependent rewrite of a World inside psafe. *)
                    (match occurs_check bIn (wco w) as o
                           return occurs_check bIn (wco w) = o -> 𝕊 (wctx w) with
                     | Some pc' =>
                         fun Hpc =>
                           let om := @acc_drop w (name b) (type b) bIn pc' Hpc t0 in
                           @SymProp.dropk (wctx w) (name b) (type b) bIn
                             (drop_dead n
                                (persist (A := Sub Σ0) trans om)
                                (persist_itableW om tbl) (persist_etable om exits)
                                (persist_opened om os)
                                (persist__term apc om) (persist__term anp om)
                                (persist__term wd om)
                                (four POST om) h')
                     | None => fun _ => POST w acc_refl tt h
                     end) eq_refl
                end
            end
      end.

    (* The A/B knob for the drop, and DELIBERATELY NOT A BOOLEAN FLAG.
       PLAN-chunk-gc.md §2 rejected a flag in this exact code for reasons that
       apply verbatim here — chiefly that flag SKEW is an established failure
       mode (a port left Adequacy.v at `false` while Contracts.v emitted `true`,
       so the fast VC could not reach the adequacy chain at all).

       Fuel is a better knob than a bool on every axis: `drop_dead 0` IS
       `SHeapSpec.pure tt`, which binds at acc_refl and collapses definitionally
       (the ghost_binds_nil precedent), so 0 gives a BYTE-IDENTICAL tree; there
       is ONE code path rather than two, so the refinement is proved once
       instead of per-branch; and being a single Definition with no threading,
       it cannot skew. A/B is two builds, which is what §2 asks for anyway.

       Kept at 0 until the refinement (Phase 5) is re-paired. rexec_cfg_addr
       must handle `drop_dead` for an ARBITRARY fuel, never by reducing this
       constant, or flipping it later would reopen the proof.

       PHASE 7 (2026-08-31): the refinement IS re-paired and the whole chain is
       Qed + gate-green, so the knob is live.  MEASURED at 8 and left at 0:
       the drop FIRES (1/7/4 dropk nodes on Countdown/Cmovznz4/KeyScheduleLoop)
       but peak |Sigma| moves by at most ONE, because the variables it finds
       dead are not on the peak path and no live example calls havoc_regs --
       the +7-dead-lvars-per-trip population it was built for.  Turning it on
       rewrites every VC and needs a full gate run, for one binder on one
       example.  Full write-up, including why SymProp size is the WRONG
       instrument here: diagnostics/dropk-firing-payoff.md. *)
    Definition drop_fuel : nat := 0.

    (* `trans` is THE ACCUMULATED TRANSLATION: the contract context's variables
       as terms over the CURRENT world, i.e. `persist δ1 …` from
       sexec_triple_addr below.  It is threaded and persisted exactly like
       tbl/exits and is otherwise UNUSED — it exists so that the dead-variable
       drop (PLAN-dropk.md) can occurs-check it.

       Why it has to be here rather than inferred later: the outer continuation
       of the executor is `consume ens δ3` with `δ3 = persist δ1 (θ2 ∘ θ3)`, so
       δ1 is the ONLY thing that continuation's ω-dependence factors through
       (PLAN-dropk.md §4bis).  The executor cannot see that continuation, so a
       variable live only in δ1 would look dead against heap/pc/tbl/exits and be
       dropped unsoundly.  Occurs-checking `tbl` is NOT a substitute: a component
       of the translation unused by the table is invisible in
       `subst_itable ζ tbl` yet still present in δ3.  And it must be δ1, not ζ
       alone — δ1 = snoc ζ a2 with a2 the INITIAL pc, which the live `apc` no
       longer covers once the loop advances. *)
    (* ---- SPIKE 2 (PLAN §7 step 2): SEVERAL blocks, in sequence. -----------
       The question this answers is whether a PRODUCED postcondition is
       consumable as the next block's precondition with no hand-written glue --
       the property `tailChain` spends ~90 lines on at the Iris level.

       (Historical: the spike fixed blocks at the EMPTY logic context; a block
       has carried its own context since, split into fixed and entry
       parameters since PLAN-arrv-auto D1.) *)
    (* One block step: instantiate the block's OWN logic context angelically,
       CONSUME its precondition at the entry pc, PRODUCE its postcondition at
       the exit pc, and return that exit pc.

       Instantiating `blk_ctx b` ONCE for both (fixed and entry parameters,
       sexec_block_at) is what lets pre and post SHARE logic variables -- the
       reason the contract's context is a field rather than fixed at [ctx].  With `asn.exist` on both sides instead, consume
       instantiates angelically and produce demonically, so nothing links them.

       "a" is bound to the entry pc and "an" to the contract's exit, exactly as
       sexec_triple_addr binds them, so a block's pre/post are literally a
       segment contract's. *)
    (* minimal_pre / extend_to_minimal_pre live HERE, not in Contracts.v, since
       2026-09-23: sexec_block below must consume the EXTENDED precondition so
       that a block's obligation is exactly what CFG_VC_triple proves, and the
       executor is below Contracts.v.  They sit inside this section rather than
       beside the contract record because the `↦` they use is asn.notations,
       which is only imported here. *)
    (* minimal_pre asserts that we start executing at address 0 in Machine mode.
       We choose an arbitrary list for the pmp entries (pmp is not used in these
       examples). *)
    Definition minimal_pre {Σ} : Assertion Σ :=
      (* asn.exist "_" _ (nextpc ↦ term_var "_")
      ∗ *)cur_privilege ↦ term_val ty_privilege Machine
      (* ∗ asn_pmp_entries (term_list [(term_val ty_pmpcfg_ent default_pmpcfg_ent ,ₜ term_val ty_xlenbits bv.zero) ; *)
      (*                               (term_val ty_pmpcfg_ent default_pmpcfg_ent ,ₜ term_val ty_xlenbits bv.zero)]) *) ∗
            asn.chunk (chunk_user inv_leakage [env])
    .

    Definition extend_to_minimal_pre {Σ} (P : Assertion Σ) : Assertion Σ :=
      P ∗ minimal_pre.

    (* A BLOCK, IN PLACE OF ITS INSTRUCTIONS.

       This is `SHeapSpec.call_contract` (Symbolic/Monads.v:1377) at CFG-block
       granularity: instantiate the block's logic variables angelically,
       CONSUME its precondition, PRODUCE its postcondition, and resume the
       ordinary executor at the block's declared exit.

       Two deliberate differences from `call_contract`, both answers to
       plans/PLAN-executor-composition.md §6.4:
       - NO `assert_eq_nenv`.  A function call matches the callee's parameter
         store against the caller's arguments; a block has no argument list --
         its "arguments" are the machine state, which the precondition already
         describes.
       - the result is not a value but the EXIT PC: the contract's cfg_exit
         under the valuation the consume chose.

       CONSEQUENCE FOR A BLOCK CONTRACT'S PRECONDITION: the logic context is
       instantiated ANGELICALLY here, so the block's own base arrives as an
       unconstrained evar and nothing later in the run can pin it.  The
       precondition must do it -- `asn_pc_eq` against the entry pc, the way
       gen_seg_contract emits it.  Without that the VC still reduces to
       `block`, i.e. no obligation, but with the angelic uninstantiated, and
       solve_param_vc stops with "No applicable tactic" on a goal that is
       true.  Example/ZZBlkReject.v is the worked case.

       The precondition consumed is the EXTENDED one (2026-09-23,
       PLAN-contract-ast Phase 4): a valid contract's VC is stated over
       `extend_to_minimal_pre`, so consuming the bare precondition would leave
       the two shapes one step apart and make every call site bridge it by
       hand.  The postcondition is produced VERBATIM, so it owes minimal_pre
       back -- see GenSegment.v:443. *)
    (* THE BLOCK AT GIVEN FIXED PARAMETERS (PLAN-arrv-auto D1/D5).  Only the
       ENTRY parameters are instantiated angelically; the fixed ones are
       `fx`.  An ordinary firing (sexec_block below) supplies angelic `fx`,
       so it instantiates the whole of `blk_ctx b` angelically exactly as
       before; a loop's SELF-CALL (sexec_cfg_addr's head step) supplies the
       caller's own fixed parameters.  For a block with `blk_entry = [ctx]`
       (every selfBlk) the evars are `env.cat fx []`, i.e. `fx`.
       `evs`: the caller's evars among `fx` (PLAN-consume-scheduler Q1(b)),
       which the consume's scheduler may wait on together with `ent`'s;
       `nil` for a self-call, whose `fx` are the caller's own terms. *)
    Definition sexec_block_at (b : BlkAnnot) {w : World} (evs : SHeapSpec.EvList w) :
      Sub (blk_fixed b) w -> STerm ty_xlenbits w -> SHeapSpec (STerm ty_xlenbits) w :=
      fun fx apc =>
        ⟨ θ1 ⟩ ent <- lift_purespec (SPureSpec.angelic_ctx id (blk_entry b)) ;;
        let evars : Sub (blk_ctx b) _ :=
          env.cat (persist (A := Sub (blk_fixed b)) fx θ1) ent in
        let apc1 := persist__term apc θ1 in
        ⟨ θ2 ⟩ _ <- SHeapSpec.consume_ev (extend_to_minimal_pre (cfg_precondition (blk_contract b)))
                      (SHeapSpec.persist_evs evs θ1 ++ SHeapSpec.evs_of_env ent)
                      evars.["a"∷ty_xlenbits ↦ apc1] ;;
        let evars2 := persist (A := Sub (blk_ctx b)) evars θ2 in
        let apc2 := persist__term apc1 θ2 in
        (* RESUME AT THE CONTRACT'S EXIT (PLAN-exit-targets.md): the exit
           term, instantiated by the valuation the consume just chose.  It
           replaced `apc2 + blk_off b`, which computed the same address a
           second way and needed Hexit to show the two agreed. *)
        let aex  := subst (cfg_exit (blk_contract b)) evars2 in
        ⟨ θ3 ⟩ _ <- produce (cfg_postcondition (blk_contract b))
                      evars2.["a"∷ty_xlenbits ↦ apc2].["an"∷ty_xlenbits ↦ aex] ;;
        pure (persist__term aex θ3).

    (* An ordinary firing: every parameter angelic, the fixed ones first. *)
    Definition sexec_block (b : BlkAnnot) :
      ⊢ STerm ty_xlenbits -> SHeapSpec (STerm ty_xlenbits) :=
      fun w apc =>
        ⟨ θ0 ⟩ fx <- lift_purespec (SPureSpec.angelic_ctx id (blk_fixed b)) ;;
        sexec_block_at b (SHeapSpec.evs_of_env fx) fx (persist__term apc θ0).

    (* The block step behind its containment check: the block's code must BE
       this program's code at apc (blk_code_in, PLAN-valid-blk-annot.md §1c),
       since a block only summarises code that is actually there.  Kept a
       wrapper around sexec_block, rather than an `if` around the whole
       firing-site bind chain, so the step still has the shape
       `bind <block step> k` and rexec_cfg_addr pairs it with ONE lemma
       (rexec_block_chk).  A failed check is `error` before the bind, so the
       VC is the same term either way. *)
    Definition sexec_block_chk {w} (tbl : SInstrTableW w) (b : BlkAnnot)
        (apc : STerm ty_xlenbits w) : SHeapSpec (STerm ty_xlenbits) w :=
      if blk_code_in tbl apc (cfg_instrs (blk_contract b))
      then sexec_block b apc
      else error (fun _ => amsg.mk {| debug_string_pathcondition := wco w;
                                      debug_string_message :=
                                        "sexec_cfg_addr: block code not in program" |}).

    (* THE POST-DROP STEP BODY, HOISTED OUT OF sexec_cfg_addr.
       It is a plain let-hoist — the same chain, in the same order, with the
       persist layers split at the drop instead of accumulated across it — and it
       exists for ONE reason, in the refinement proof rather than the executor:

       `rdrop_dead` needs `Factors (dbundle …) sΦ`, i.e. that drop_dead's
       continuation depends on the drop's accessibility ONLY through the persisted
       bundle.  Written inline, that continuation is `fun w1 θd _ => ⟨the chain⟩`
       and the witness `g` demanded by Factors would have to be a hand-copy of the
       chain living in VerifierRel.v, kept in sync by hand forever.  Hoisted, the
       continuation IS `step_after_drop rec ai (persist tr0 θd) … (four Φ' θd)`,
       so `g` is this very definition and there is nothing to keep in sync.

       Every argument at the call site below is literally `persist <the same thing
       drop_dead was given> θd`.  That is not stylistic: it is what makes Factors'
       witness definitional rather than a proof obligation. *)
    Definition step_after_drop {Σ0 : LCtx}
        (rec : forall w : World, Sub Σ0 w -> SInstrTableW w -> SExitTable w ->
                 SOpened w -> Term (wctx w) ty_xlenbits -> Term (wctx w) ty_xlenbits ->
                 SHeapSpec (STerm ty_xlenbits) w)
        (ai : AnnotInstr) :
      ⊢ Sub Σ0 -> SInstrTableW -> SExitTable -> SOpened -> STerm ty_xlenbits ->
        STerm ty_xlenbits -> STerm ty_word -> SHeapSpec (STerm ty_xlenbits) :=
      fun w trans tbl exits os apc anp wd =>
        ⟨ θ1 ⟩ os1  <- sexec_before ai os ;;
        ⟨ θ2 ⟩ apc' <- sexec_instruction (ai_instr ai)
                         (persist__term apc θ1) (persist__term anp θ1)
                         (persist__term wd  θ1) ;;
        ⟨ θ3 ⟩ _    <- sexec_ghosts (ai_ghost_after ai) ;;
        rec _ (persist (A := Sub Σ0) trans (θ1 ∘ θ2 ∘ θ3))
              (persist_itableW (θ1 ∘ θ2 ∘ θ3) tbl)
              (persist_etable  (θ1 ∘ θ2 ∘ θ3) exits)
              (persist_opened  (θ2 ∘ θ3) os1)
              (persist__term apc' θ3) (persist__term apc' θ3).

    (* `self`  : this is a LOOP VC (PLAN-arrv-auto D5): back at the head,
                 the run CALLS the loop's own block (its fixed parameters
                 pinned to this run's, read through `trans`) and continues
                 at its exit -- the back edge as a non-tail self-call
                 (VeriFast/Tuerk).  Constant for a run.
       `first` : this is the contract's entry step, where neither the exit nor
                 the head does anything special -- the run STARTS at the head. *)
    Fixpoint sexec_cfg_addr {Σ0 : LCtx} (fuel : nat)
        (self : option (SelfCall Σ0)) (first : bool) :
      ⊢ Sub Σ0 -> SInstrTableW -> SExitTable -> SOpened -> STerm ty_xlenbits ->
        STerm ty_xlenbits -> SHeapSpec (STerm ty_xlenbits) :=
      fun w trans tbl exits os apc anp =>
        let emsg (s : string) : SHeapSpec (STerm ty_xlenbits) w :=
          error (fun _ => amsg.mk {| debug_string_pathcondition := wco w;
                                     debug_string_message := s |}) in
        match fuel with
        | O    => emsg "sexec_cfg_addr: out of fuel"
        | S n' =>
            (* A DECLARED EXIT STOPS -- except at the ENTRY step.  There is
               no angelic choice here at all any more.

               This replaced `angelic_binary (if is_exit .. then pure apc else
               emsg ..) (<execute>)` on 2026-09-07.  The replacement is smaller
               in every direction:

               - The old exit ARM WAS DEAD ON EVERY NON-EXIT STEP -- it was
                 `emsg`, which the angelic could never usefully take -- so the
                 old form emitted an `angelic_binary` plus a dead `error` per
                 step of every program.  That is visible as `#abin = #error`
                 exactly in the node census of both muladd arms (586/586 and
                 388/388).  Its message ("exit branch chosen but pc matches no
                 declared exit term") is deleted with it, being unreachable.
               - The old form made cost depend on SLACK FUEL: at an exit-matching
                 pc it built the execute side too, so when the table held an
                 instruction at the exit address the executor ran on until fuel
                 ran out.  Measured on the muladd cut segment (fuel 20, 15
                 instructions executed): 74.2 M words, 8% of that arm's table
                 cost, rising with every unit of fuel an author adds for safety
                 -- while cfgver-new-example tells authors to fuel "with slack".
                 See diagnostics/table-entry-cost.md 3.

               SOUNDNESS.  `cexec_cfg_addr` keeps its unconditional
               `angelic_binary`, deliberately breaking cfgver-refinement's
               "mirror the choice" rule.  That is the sound direction:
               `is_exit_sound` gives `is_exit = true -> v = exit`, one
               way only, so the symbolic side may be strictly MORE decisive.  In
               rexec_cfg_addr the two branches now take `left` / `right` into the
               concrete disjunction instead of `rprop_or`.

               WHY `first` IS NEEDED, and it is not optional.  A loop-body
               segment contract STARTS AND ENDS AT THE SAME ADDRESS: `pbody`
               (and PaddedLoop.v / CountdownComposed.v / TwoLoopsComposed.v, all
               gate-checked) declare `exit_of_off <base> 0` against
               `asn_init_pc <base>`.  Its trace visits that address twice --
               execute the body at step 0, stop at step 2 -- and the pc is the
               same TERM both times, so the pc cannot tell them apart.  Fuel
               cannot either: the executor sees only what remains, never the
               initial value.

               The old `angelic_binary` was silently doing this job by letting
               the prover guess which visit it was on, and that is what cost the
               fuel sensitivity: an angelic choice must CONSTRUCT both branches.
               `first` separates the two jobs -- it answers "which visit is
               this", after which "am I done" is a decision rather than a
               choice, and nothing gets built speculatively.

               Verified empirically: dropping `first` and stopping at any
               declared exit makes `pbody 0` fail with residual
               `v = v + 0xffffffff`, i.e. the postcondition demanded at the
               entry.  Do not "simplify" it away.

               At the entry we always EXECUTE rather than offering a choice: a
               body contract's precondition carries the loop guard, so the body
               must run, and the zero-trip case belongs to the composition
               lemma (myWP2_loop_induction), not to the body contract.

               COMPLETENESS.  A contract can no longer pass THROUGH its own
               declared exit and continue, other than at the entry.  `is_exit`
               is a syntactic `Term_eqb` after `peval`, so this fires only where
               the pc term literally IS a declared exit term -- never on an
               undecided comparison.

               A LOOP VC CALLS ITSELF AT ITS HEAD (PLAN-arrv-auto D5,
               replacing PLAN-loop-rule's stop-at-head of 2026-10-14).  The
               back edge fires the loop's own block -- consume the invariant,
               produce the post -- exactly as an outer program fires it, and
               the run goes on at the block's exit, which stops it.  So the
               loop post is just the post (Contracts.cfg_vc_loop), and code
               after the back edge's return is ordinary code.  Sound by the
               Löb IH of the loop rule (Adequacy.blockSound_of_loop_vc).  The
               fixed parameters are PINNED to this run's (`sc_fix` through
               `trans`), only the entry ones are angelic.  No `blk_code_in`
               check: the block's code is this very table.  `first` is what
               lets the run start at the head. *)
            if andb (negb first) (is_exit exits apc) then
              (* a LOOP VC folds back the cells it opened (D4, auto_close) *)
              match self with
              | Some _ => ⟨ θc ⟩ _ <- auto_close os ;; pure (persist__term apc θc)
              | None   => pure apc
              end
            else
            match (if andb (negb first) (is_head tbl apc) then self else None) with
            | Some sc =>
                ⟨ θb ⟩ apc' <- sexec_block_at (sc_blk sc) nil
                                 (subst (sc_fix sc) trans) apc ;;
                ⟨ θn ⟩ np'  <- demonic (Some "np") _ ;;
                sexec_cfg_addr n' self false
                  (persist (A := Sub Σ0) trans (θb ∘ θn))
                  (persist_itableW (θb ∘ θn) tbl)
                  (persist_etable  (θb ∘ θn) exits)
                  (persist_opened  (θb ∘ θn) os)
                  (persist__term apc' θn) np'
            | None =>
              (match lookup_instr tbl apc with
               | None         => emsg "sexec_cfg_addr: no instruction key matches this pc term"
               | Some (wd, ai) =>
                 (* ---- THE BLOCK HOOK (plans/PLAN-executor-composition.md).
                    Read straight off the payload the lookup already returned:
                    if this instruction carries a block contract, CONSUME its
                    precondition, PRODUCE its postcondition, and resume at
                    its exit instead of executing anything.  `ai_block` is a
                    plain Coq value, not a world-indexed term, so there is no
                    table to persist and nothing for drop_dead to occurs-check.

                    The resumed NEXTPC is DEMONIC, and that is forced.
                    `apc`/`anp` are the pc and nextpc register VALUES, held in
                    terms rather than in the heap: sexec_instruction PRODUCES
                    `pc ↦ a ∗ nextpc ↦ np` at its prologue and CONSUMES
                    `pc ↦ an ∗ nextpc ↦ an` at its epilogue.  The instruction
                    path may pass `apc'` for both only because that epilogue
                    forced the value from the heap.  A block consumes no
                    epilogue, so passing `apc'` would be exactly the "assume
                    nextpc = pc" strengthening that exec_instruction_prologue
                    records as REJECTED.  A demonic variable is as general as
                    an existential, costs one binder per block, and is what
                    keeps blocksSound (Adequacy.v) at `∃ x, nextpc ↦ x` --
                    precisely what sound_scfg_verification_condition_myWP2
                    already concludes, so a segment's own VC discharges the
                    premise with no strengthening.

                    A block is accounted for at the address it starts at, and
                    its exit is reached by the arithmetic rather than by the pc
                    matching a declared exit. *)
                 match ai_block ai with
                 | Some b =>
                     ⟨ θb ⟩ apc' <- sexec_block_chk tbl b apc ;;
                     ⟨ θn ⟩ np'  <- demonic (Some "np") _ ;;
                     sexec_cfg_addr n' self false
                       (persist (A := Sub Σ0) trans (θb ∘ θn))
                       (persist_itableW (θb ∘ θn) tbl)
                       (persist_etable  (θb ∘ θn) exits)
                       (persist_opened  (θb ∘ θn) os)
                       (persist__term apc' θn) np'
                 | None =>
                   (* Ghosts run AFTER chunk_gc, so an AnnotDebugBreak dumps
                      the POST-GC heap — the one the executor actually carries
                      forward.  Given that a leaked encodes_instr chunk was the
                      O(steps²) driver, the filtered heap is the one worth
                      looking at.  Both slots are `nil` for every current
                      program and ghost_binds_nil shows that contributes
                      nothing to the term. *)
                   ⟨ θ0 ⟩ _    <- chunk_gc ;;
                   (* Drop dead logical variables AFTER chunk_gc, so the check
                      sees the post-GC heap — the leaked encodes_instr chunks
                      the GC removes are exactly what used to keep per-trip
                      variables alive in the heap root.  Placed inside this
                      branch rather than before the `match fuel`, so `emsg`
                      stays at world w and only the persist chains lengthen. *)
                   (* The bundle is named ONCE so that drop_dead's arguments and
                      step_after_drop's are visibly the same objects, the latter
                      persisted by θd.  Factors' witness reads straight off that. *)
                   let tr0 := persist (A := Sub Σ0) trans θ0 in
                   let tb0 := persist_itableW θ0 tbl in
                   let ex0 := persist_etable  θ0 exits in
                   let os0 := persist_opened  θ0 os in
                   let pc0 := persist__term apc θ0 in
                   let np0 := persist__term anp θ0 in
                   let wd0 := persist__term wd  θ0 in
                   ⟨ θd ⟩ _    <- drop_dead drop_fuel tr0 tb0 ex0 os0 pc0 np0 wd0 ;;
                   step_after_drop (@sexec_cfg_addr Σ0 n' self false) ai
                     (persist (A := Sub Σ0) tr0 θd)
                     (persist_itableW θd tb0)
                     (persist_etable  θd ex0)
                     (persist_opened  θd os0)
                     (persist__term pc0 θd)
                     (persist__term np0 θd)
                     (persist__term wd0 θd)
                 end
               end)
            end
        end.


    (* ================================================================== *)
    (* CONTINUATION EXTENSIONALITY for the CFGVer executor.                *)
    (*                                                                    *)
    (* This closes the chain that PLAN-dropk.md §16 opened:  PExt/CExt in   *)
    (* theories/Symbolic/Monads.v, SExt + exec_aux + sexec in               *)
    (* theories/MicroSail/SymbolicExecutor.v, and these.  Together they say  *)
    (* the symbolic executor produces the SAME TREE from pointwise-equal     *)
    (* continuations -- which is what lets the drop's premise propagate      *)
    (* through a step WITHOUT functional extensionality.                     *)
    (* ================================================================== *)
    Lemma cext_chunk_gc {w : World} : CExt (chunk_gc (w := w)).
    Proof. intros P1 P2 HP h. unfold chunk_gc. apply HP. Qed.

    Lemma cext_sexec_ghost (a : Annot) {w : World} : CExt (sexec_ghost a (w := w)).
    Proof.
      destruct a.
      - cbn. apply cext_debug, cext_pure.
      - cbn. apply cext_call_lemma.
      - (* AnnotCLemma: a call_lemma.  NO cbn: it would unfold call_lemma at
           the concrete clem_lemma and defeat the apply. *)
        apply cext_call_lemma.
    Qed.

    Lemma cext_sexec_ghosts (gs : list Annot) {w : World} :
      CExt (sexec_ghosts gs (w := w)).
    Proof.
      revert w. induction gs as [|a gs IH]; intros w; cbn.
      - apply cext_pure.
      - apply cext_bind; [apply cext_sexec_ghost|]. intros w1 th1 _. apply IH.
    Qed.

    Lemma cext_auto_open (i : AST) {w : World} (os : SOpened w) :
      CExt (auto_open i os).
    Proof.
      intros P1 P2 HP h. unfold auto_open.
      destruct (auto_open_pick i h) as [[[[k s] t] p]|]; [|apply HP].
      apply cext_sexec_ghosts. intros w1 th1 a1 h1. apply HP.
    Qed.

    Lemma cext_sexec_before (ai : AnnotInstr) {w : World} (os : SOpened w) :
      CExt (sexec_before ai os).
    Proof.
      unfold sexec_before.
      apply cext_bind; [apply cext_sexec_ghosts|]. intros w1 th1 _.
      apply cext_auto_open.
    Qed.

    Lemma cext_auto_close {w : World} (os : SOpened w) : CExt (auto_close os).
    Proof. intros P1 P2 HP h. unfold auto_close. apply cext_sexec_ghosts, HP. Qed.

    (* cext_evalStoreSpec + sext_sexec is the bridge down into the CORE
       executor; without those two this lemma has no way through `sexec`. *)
    Lemma cext_sexec_instruction (i : AST) {w : World}
        (a np : Term (wctx w) ty_xlenbits) (wd : Term (wctx w) ty_word) :
      CExt (sexec_instruction i a np wd).
    Proof.
      unfold sexec_instruction.
      apply cext_bind; [apply cext_produce|]. intros w1 th1 _.
      apply cext_bind; [apply SStoreSpec.cext_evalStoreSpec, sext_sexec|].
      intros w2 th2 _.
      apply cext_bind; [apply cext_angelic|]. intros w3 th3 na.
      apply cext_bind; [apply cext_consume|]. intros w4 th4 _.
      apply cext_pure.
    Qed.

    (* TWO-SIDED convoy elimination: drop_dead's inner match appears on BOTH
       sides of the equation, so the one-sided form cannot be used.  As there,
       `S` being a variable is what makes `destruct S` legal. *)
    Lemma option_convoy_eq {X T : Type} {S : option X}
        (f1 f2 : forall v : X, S = Some v -> T) (g1 g2 : S = None -> T)
        (Hf : forall v (e : S = Some v), f1 v e = f2 v e)
        (Hg : forall e : S = None, g1 e = g2 e) :
      (match S as o return S = o -> T with Some v => f1 v | None => g1 end) eq_refl
      = (match S as o return S = o -> T with Some v => f2 v | None => g2 end) eq_refl.
    Proof.
      revert f1 f2 g1 g2 Hf Hg. generalize (@eq_refl _ S).
      destruct S as [v|]; intros e f1 f2 g1 g2 Hf Hg; [apply Hf | apply Hg].
    Qed.

    (* Two traps in this one, both about the drop's world index:
       - `destruct c as [b [bIn t0]]` FIRST.  Left as `projT1 c`, the goal's
         world index is `ctx.remove … {| name := name (projT1 c); … |}` -- an
         ETA-EXPANDED record -- and the IH's `wctx ?w` cannot be inverted
         against it.
       - even then, `apply IH` cannot infer `?w` from a type index, so the
         target world must be supplied: `refine (IH (@wdrop w (name b) (type b)
         bIn) …)`, with `@` per the standing maximally-inserted-x trap. *)
    Lemma cext_drop_dead {Sg0 : LCtx} (fuel : nat) :
      forall {w : World} (trans : Sub Sg0 w) (tbl : SInstrTableW w)
        (exits : SExitTable w) (os : SOpened w) (apc anp : Term (wctx w) ty_xlenbits)
        (wd : Term (wctx w) ty_word),
        CExt (drop_dead fuel trans tbl exits os apc anp wd).
    Proof.
      induction fuel as [|n IH];
        intros w trans tbl exits os apc anp wd P1 P2 HP h.
      - apply HP.
      - cbn [drop_dead].
        destruct (find_dead trans tbl exits os apc anp wd h) as [c|]; [|apply HP].
        destruct c as [b [bIn t0]]. cbn [projT1 projT2].
        destruct (occurs_check bIn h) as [h'|]; [|apply HP].
        apply option_convoy_eq.
        + intros v e. f_equal.
          refine (IH (@wdrop w (name b) (type b) bIn) _ _ _ _ _ _ _ _ _ _ h').
          intros w' th' a' h''. unfold four. apply HP.
        + intros e. apply HP.
    Qed.

    Lemma cext_step_after_drop {Sg0 : LCtx}
        (rec : forall w : World, Sub Sg0 w -> SInstrTableW w -> SExitTable w ->
                 SOpened w -> Term (wctx w) ty_xlenbits -> Term (wctx w) ty_xlenbits ->
                 SHeapSpec (STerm ty_xlenbits) w)
        (Hrec : forall w trans tbl exits os apc anp,
                  CExt (rec w trans tbl exits os apc anp))
        (ai : AnnotInstr) {w : World}
        (trans : Sub Sg0 w) (tbl : SInstrTableW w) (exits : SExitTable w)
        (os : SOpened w)
        (apc anp : Term (wctx w) ty_xlenbits) (wd : Term (wctx w) ty_word) :
      CExt (step_after_drop rec ai trans tbl exits os apc anp wd).
    Proof.
      unfold step_after_drop.
      apply cext_bind; [apply cext_sexec_before|]. intros w1 th1 os1.
      apply cext_bind; [apply cext_sexec_instruction|]. intros w2 th2 apc'.
      apply cext_bind; [apply cext_sexec_ghosts|]. intros w3 th3 _.
      apply Hrec.
    Qed.

    Lemma cext_sexec_block_at (b : BlkAnnot) {w : World} (evs : SHeapSpec.EvList w)
        (fx : Sub (blk_fixed b) w) (apc : Term (wctx w) ty_xlenbits) :
      CExt (sexec_block_at b evs fx apc).
    Proof.
      unfold sexec_block_at.
      apply cext_bind; [apply cext_lift_purespec, SPureSpec.pext_angelic_ctx|].
      intros w1 th1 ent.
      apply cext_bind; [apply cext_consume_ev|]. intros w2 th2 _.
      apply cext_bind; [apply cext_produce|]. intros w3 th3 _.
      apply cext_pure.
    Qed.

    Lemma cext_sexec_block (b : BlkAnnot) {w : World} (apc : Term (wctx w) ty_xlenbits) :
      CExt (sexec_block b apc).
    Proof.
      unfold sexec_block.
      apply cext_bind; [apply cext_lift_purespec, SPureSpec.pext_angelic_ctx|].
      intros w1 th1 fx. apply cext_sexec_block_at.
    Qed.

    Lemma cext_sexec_block_chk {w : World} (tbl : SInstrTableW w) (b : BlkAnnot)
        (apc : Term (wctx w) ty_xlenbits) :
      CExt (sexec_block_chk tbl b apc).
    Proof.
      unfold sexec_block_chk.
      destruct (blk_code_in tbl apc _); [apply cext_sexec_block|apply cext_error].
    Qed.

    Lemma cext_sexec_cfg_addr {Sg0 : LCtx} (fuel : nat) :
      forall (self : option (SelfCall Sg0)) (first : bool)
        {w : World} (trans : Sub Sg0 w) (tbl : SInstrTableW w)
        (exits : SExitTable w) (os : SOpened w) (apc anp : Term (wctx w) ty_xlenbits),
        CExt (sexec_cfg_addr fuel self first trans tbl exits os apc anp).
    Proof.
      induction fuel as [|n IH]; intros self first w trans tbl exits os apc anp;
        cbn [sexec_cfg_addr].
      - apply cext_error.
      - destruct (andb (negb first) (is_exit exits apc)).
        { destruct self as [sc|]; [|apply cext_pure].
          apply cext_bind; [apply cext_auto_close|]. intros w1 th1 _.
          apply cext_pure. }
        destruct (if andb (negb first) (is_head tbl apc) then self else None)
          as [sc|].
        { apply cext_bind; [apply cext_sexec_block_at|]. intros w1 th1 apc'.
          apply cext_bind; [apply cext_demonic|]. intros w2 th2 np'.
          apply IH. }
        destruct (lookup_instr tbl apc) as [[wd ai]|]; [|apply cext_error].
        destruct (ai_block ai) as [b|].
        { apply cext_bind; [apply cext_sexec_block_chk|]. intros w1 th1 apc'.
          apply cext_bind; [apply cext_demonic|]. intros w2 th2 np'.
          apply IH. }
        apply cext_bind; [apply cext_chunk_gc|]. intros w0 th0 _.
        apply cext_bind; [apply cext_drop_dead|]. intros w1 th1 _.
        apply cext_step_after_drop. intros w' trans' tbl' exits' os' apc' anp'.
        apply IH.
    Qed.

    (* sexec_triple_addr / scfg_verification_condition: apply     *)
    (* symbolic execution to verify a Hoare triple for a program.  The     *)
    (* precondition can mention the address a where the program is loaded; *)
    (* the postcondition can additionally mention the address an where the *)
    (* pc points after execution.  scfg_verification_condition runs   *)
    (* sexec_triple_addr inside SHeapSpec.run (no leakcheck), giving a *)
    (* 𝕊 wnil proposition checked by `safeE (postprocess ...)`.  `tbl`/    *)
    (* `exits` are given at the CONTRACT context Σ (plain    *)
    (* lists of Σ-level terms, like `req`/`ens`), and moved into the       *)
    (* current world the same way `req` is: by applying the substitution  *)
    (* `ζ : Sub Σ w` (obtained from `demonic_ctx`'s δ, persisted forward   *)
    (* to the world where `a` lives) to each key term via `subst`. *)
    (* tbl/exits here are SInstrTable/SExitTable at the world wlctx Σ (empty path
       condition over the contract context) -- definitionally the same
       as `list (Term Σ ty_xlenbits * AnnotInstr)` / `list (Term Σ ty_xlenbits)`,
       since wctx (wlctx Σ) reduces to Σ by record projection. *)
    Definition subst_itable {Σ : LCtx} {w : World} (ζ : Sub Σ w)
        (tbl : SInstrTable (wlctx Σ)) : SInstrTable w :=
      List.map (fun '(t,i) => (subst t ζ, i)) tbl.
    Definition subst_etable {Σ : LCtx} {w : World} (ζ : Sub Σ w)
        (exits : SExitTable (wlctx Σ)) : SExitTable w :=
      subst exits ζ.

    (* ---------------------------------------------------------------- *)
    (* The word supplier.  ONE logic variable for the whole program, of   *)
    (* width word * n, with each address's word a SLICE of it — see       *)
    (* SInstrTableW's comment for why the words have to come from outside *)
    (* at all.                                                            *)
    (*                                                                   *)
    (* It used to be one variable PER ADDRESS (n of them).  That is not   *)
    (* wasteful in itself — a word is a pure identity token, and a logic  *)
    (* variable is the cheapest representation of one, since its identity *)
    (* lives in its de Bruijn INDEX and so stays decidable even though    *)
    (* its value is unknown.  What made n of them expensive is that |Σ|   *)
    (* drives lookup cost QUADRATICALLY (diagnostics/lvar-lookup-cost-    *)
    (* drivers.md), and on br_divrem the words were 49 of 63 binders.     *)
    (*                                                                   *)
    (* Slicing keeps the property that made variables work: the LEAF is   *)
    (* still a term_var, compared by index, and the bvtake/bvdrop         *)
    (* wrappers carry concrete nat indices that uop.tel_eq_dec settles.   *)
    (* So Term_eqb on two slices of the same variable is `true`, and on   *)
    (* different slices `false` — measured before writing this.  Every    *)
    (* attempt to make a word a term_val of a Coq-level value instead     *)
    (* FAILED, and not for a shallow reason: eq_dec on an opaque `bv`     *)
    (* exhausts memory under vm_compute (Bitvector.v's eqdec_bv builds an *)
    (* equality PROOF via bin_inj), and no reduction strategy can decide  *)
    (* equality of an opaque value at all.  Do not retry that.            *)
    (*                                                                   *)
    (* NO LOSS OF GENERALITY: ∀ W : bv (word*n) and ∀ w_0..w_{n-1} : bv   *)
    (* word are in bijection under slicing.                               *)
    (*                                                                   *)
    (* Shape copied from GenContract.v's mem_class_width /                *)
    (* gen_mem_cells_class, which does exactly this for memory cells.     *)
    (* words_width (S n) must stay DEFINITIONALLY `word + words_width n`  *)
    (* or the slices do not typecheck against uop.bvtake/bvdrop's         *)
    (* `bvec (m + k)` index — the same trap GenContract.v flags.          *)
    (*                                                                   *)
    (* n = 0 gives a width-0 binding rather than no binding.  Deliberate: *)
    (* it keeps words_ctx a single uniform shape, and an empty program    *)
    (* cannot occur.                                                      *)
    (* ---------------------------------------------------------------- *)
    Fixpoint words_width (n : nat) : nat :=
      match n with
      | O    => 0
      | S n' => word + words_width n'
      end.

    Definition words_ctx (n : nat) : LCtx :=
      [ctx] ▻ ("w"∷ty.bvec (words_width n)).

    (* Peel the n words off the class variable, word bits at a time.
       Generic in the value functor D — so the concrete mirror
       (VerifierRel.v, D := Val) and the symbolic side (D := Term w) still
       share ONE definition and hence one induction when relating them —
       but now PARAMETERISED by D's take/drop, because slicing needs
       operations and those differ per functor (term_unop for Term,
       bv.take/bv.drop for Val). *)
    Fixpoint words_of_slice {D : Ty -> Set}
        (dtake : forall m k, D (ty.bvec (m + k)) -> D (ty.bvec m))
        (ddrop : forall m k, D (ty.bvec (m + k)) -> D (ty.bvec k))
        (n : nat) : D (ty.bvec (words_width n)) -> list (D ty_word) :=
      match n return D (ty.bvec (words_width n)) -> list (D ty_word) with
      | O    => fun _ => nil
      | S n' => fun W =>
          cons (dtake word (words_width n') W)
               (words_of_slice dtake ddrop n' (ddrop word (words_width n') W))
      end.

    Definition words_of_env {D : Ty -> Set}
        (dtake : forall m k, D (ty.bvec (m + k)) -> D (ty.bvec m))
        (ddrop : forall m k, D (ty.bvec (m + k)) -> D (ty.bvec k))
        (n : nat) (E : NamedEnv D (words_ctx n)) : list (D ty_word) :=
      words_of_slice dtake ddrop n (env.head E).

    (* D := Term w.  NOTE `Set Implicit Arguments` is on in this file, so
       `n` is IMPLICIT in both words_of_env and words_of_env_term (it is
       inferable from E) — passing it explicitly is a type error whose
       message points at the wrong argument. *)
    Definition wterm_take {Σ} (m k : nat) (t : Term Σ (ty.bvec (m + k)))
      : Term Σ (ty.bvec m) := term_unop (uop.bvtake m) t.
    Definition wterm_drop {Σ} (m k : nat) (t : Term Σ (ty.bvec (m + k)))
      : Term Σ (ty.bvec k) := term_unop (uop.bvdrop m) t.

    Definition words_of_env_term {w} (n : nat)
        (E : NamedEnv (Term (wctx w)) (words_ctx n))
      : list (Term (wctx w) ty_word) :=
      words_of_env (@wterm_take (wctx w)) (@wterm_drop (wctx w)) E.

    (* Attach the word column.  Lengths always agree at the one call site
       (n := length tbl), so the []-fallback is never taken; if it ever were,
       the table would be short and the executor would fail with "no
       instruction key matches this pc term" — a failed VC, not unsoundness. *)
    Fixpoint zip_words {w} (tbl : SInstrTable w)
        (ws : list (Term (wctx w) ty_word)) : SInstrTableW w :=
      match tbl , ws with
      | cons (t,i) tbl' , cons x ws' => cons (t, x, i) (zip_words tbl' ws')
      | _ , _ => nil
      end.

    (* The one demonic_ctx call covers Σ AND the SINGLE wide word variable;
       δw is split back apart with env.drop / env.take.  The words are
       introduced HERE, before the execution loop, so nothing about them
       depends on the trip count — and since 2026-08-24 they cost ONE binder
       for the whole program rather than one per instruction. *)
    (* `self` : run as a LOOP VC (PLAN-arrv-auto D5): back at the head the
       run calls the loop's own block, see sexec_cfg_addr. *)
    Definition sexec_triple_addr {Σ : LCtx}
      (self : option (SelfCall (Σ ▻ ("a"::ty_xlenbits))))
      (req : Assertion (Σ ▻ ("a"::ty_xlenbits)))
      (tbl : SInstrTable (wlctx Σ)) (exits : SExitTable (wlctx Σ))
      (fuel : nat)
      (ens : Assertion (Σ ▻ ("a"::ty_xlenbits) ▻ ("an"::ty_xlenbits))) :
      ⊢ SHeapSpec Unit :=
      fun w =>
        let n := length tbl in
        ⟨ θ0 ⟩ δw <- demonic_ctx id (Σ ▻▻ words_ctx n) ;;
        let δ   := env.drop (words_ctx n) δw in
        let ws0 := words_of_env_term (env.take (words_ctx n) δw) in
        ⟨ θ1 ⟩ a <- demonic (Some "a") _ ;;
        (* The ONLY nextpc variable in the whole run.  The first step cannot
           know the incoming nextpc value, so it is quantified here — ONCE,
           rather than once per step as exec_instruction_prologue used to do.
           create_resources (Adequacy.v) already provides the matching
           `∃ v, nextpc ↦ᵣ v`, so ImplPre does not change. *)
        ⟨ θ1'⟩ np <- demonic (Some "np") _ ;;
        let δ1 := env.snoc (persist (A := Sub Σ) δ (θ1 ∘ θ1')) _ (persist__term a θ1') in
        ⟨ θ2 ⟩ _ <- produce req δ1 ;;
        let a2 := persist__term a (θ1' ∘ θ2) in
        let ζ := persist (A := Sub Σ) δ (θ1 ∘ θ1' ∘ θ2) in
        let ws := List.map (fun x => persist__term x (θ1 ∘ θ1' ∘ θ2)) ws0 in
        ⟨ θ3 ⟩ na <- sexec_cfg_addr fuel self true
                       (persist (A := Sub (Σ ▻ ("a"::ty_xlenbits))) δ1 θ2)
                       (zip_words (subst_itable ζ tbl) ws)
                       (subst_etable ζ exits) nil a2 (persist__term np θ2) ;;
        let δ3 := persist δ1 (θ2 ∘ θ3) in
        consume ens δ3.["an"∷ty_xlenbits ↦ na].

    (* scfg_verification_condition: runs sexec_triple_addr inside *)
    (* SHeapSpec.run; same wnil shape, no leakcheck. *)
    (* THE STANDALONE BLOCK ENTRY POINTS USED TO LIVE HERE AND ARE DELETED --
       sexec_triple_addr_bt / scfg_verification_condition_bt, and (2026-09-23,
       PLAN-contract-ast Phase 5) sexec_blocks, sexec_triple_addr_blk / _blks
       and scfg_verification_condition_blk / _blks.  They existed only to
       thread blocks into the executor separately -- first as their own table,
       then as arguments to a parallel triple.  With the contract in the
       AnnotInstr payload the ORDINARY sexec_triple_addr already carries
       blocks: they ride in `tbl` like any other part of an instruction.  So
       no second VC entry point, and no second triple-level refinement, is
       needed at all.  Their three spikes (ZZBlkSpike / ZZBlkChain / ZZBlkMid)
       went with them; the falsification arm worth keeping was ported to
       Example/ZZBlkReject.v, which runs it through `cfg_vc`. *)

    Definition scfg_verification_condition {Σ : LCtx}
      (req : Assertion (Σ ▻ "a"∷ty_xlenbits))
      (* Use the ALIASES, never a spelled-out tuple: a literal type here
         silently fails to track a new table column (this signature missed
         both the word column and the AnnotInstr migration that way). *)
      (tbl : SInstrTable (wlctx Σ))
      (exits : SExitTable (wlctx Σ)) (fuel : nat)
      (ens : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits)) : ⊢ 𝕊 :=
      fun w =>
        SHeapSpec.run (sexec_triple_addr None req tbl exits fuel ens (w := w)).

    (* THE LOOP VC's run (PLAN-arrv-auto D5, replacing PLAN-loop-rule's
       stop-at-head): the same, over the context of the loop's block `b`,
       and calling `b` itself back at the head with its fixed parameters
       pinned to THIS run's own (the left part of `blk_ctx b`, under the
       "a" binder).  `ens` is just the post -- Contracts.cfg_vc_loop. *)
    Definition self_of_blk (b : BlkAnnot) :
      SelfCall (blk_ctx b ▻ "a"∷ty_xlenbits) :=
      MkSelfCall b (subst (sub_cat_left (blk_entry b)) sub_wk1).

    Definition scfg_loop_verification_condition (b : BlkAnnot)
      (req : Assertion (blk_ctx b ▻ "a"∷ty_xlenbits))
      (tbl : SInstrTable (wlctx (blk_ctx b)))
      (exits : SExitTable (wlctx (blk_ctx b))) (fuel : nat)
      (ens : Assertion (blk_ctx b ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits)) : ⊢ 𝕊 :=
      fun w =>
        SHeapSpec.run (sexec_triple_addr (Some (self_of_blk b))
                         req tbl exits fuel ens (w := w)).

  End Symbolic.

End CFGVerificationDerived.
