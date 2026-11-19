(******************************************************************************)
(*  GenSegment.v -- the contract generator for MID-PROGRAM SEGMENTS (cuts).   *)
(*                                                                            *)
(*  The older `gen_contract_rel` family (GenContract.v; removed 2026-11-19,   *)
(*  PLAN-cleanup Phase 4, archived in .claude/archive/cleanup-older-generator- *)
(*  family-2026-11-19.md; whole programs now use `gen_prog_contract` below)    *)
(*  generated a contract for a                                                 *)
(*  WHOLE program: entry at offset 0, exit one past the last instruction, and  *)
(*  `asn_no_post`.  A compositional proof needs something different in four    *)
(*  ways, and before this file every cut open-coded all four:                  *)
(*                                                                            *)
(*    1. Sigma has EXTRA LOGIC VARIABLES (a loop counter, data pointers), so   *)
(*       the hardwired `["p"]` context of gen_pre_rel does not fit.            *)
(*    2. Entry is at a byte offset HEAD inside the program, so the placement   *)
(*       and pc-eq terms are `p +b of_N head`, not `p`.                        *)
(*    3. Exits are EXPLICIT branch targets, not "one past the end".            *)
(*    4. There is a REAL postcondition -- the cut -- plus segment-specific     *)
(*       precondition logic (the counter, the guard, the memory window).       *)
(*                                                                            *)
(*  Measured duplication this removes (muladd family, 2026-09-09): 21 copies  *)
(*  of the register-assertion builder, 22 of its fold_right wrapper, and 31    *)
(*  byte-identical `vm_compute; solve_vc; solve_symbase_fetch` proofs.         *)
(*                                                                            *)
(*  THE ONE STRUCTURAL FIX WORTH KNOWING.  `gen_reg_asn_rel` (removed) was     *)
(*  fixed at                                                                   *)
(*  `["p"] > "a"`, so a cut copied it -- and then copied it AGAIN for the      *)
(*  `> "an"` post-context, because an Assertion is indexed by its context and  *)
(*  does not weaken.  Two copies with identical bodies are CONVERTIBLE BUT NOT *)
(*  SYNTACTICALLY EQUAL, and iFrame matches syntactically; that is the wall    *)
(*  that produced the misleading "No applicable tactic" in both hand-written   *)
(*  loops.  `gen_regs_at` below takes the base as a TERM PARAMETER and is      *)
(*  Sigma-generic, so ONE definition serves the pre- AND the post-context:     *)
(*  same head constant, so a single `cbn [gen_reg_asn_at]` reduces both sides. *)
(*  Passing the base as a term (rather than requiring `"p" ∈ Sigma` and        *)
(*  carrying ctx.In proofs) is deliberate -- it needs no dependent plumbing    *)
(*  and the caller writes `term_var "p"`, exactly as today.                    *)
(******************************************************************************)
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

(* ========================================================================== *)
(* 1. Sigma-GENERIC ASSERTION BUILDERS                                         *)
(* ========================================================================== *)

(* Moved here from GenContract.v (deleted 2026-11-19, PLAN-cleanup Phase 4):
   the register builders over a concrete reg_spec (gen_implpre in EndToEnd.v
   and GenProg.v use them) and the base-relative spec types.

   reg_spec (Noninterference.v): (register, val_spec)
     Known v → register holds concrete value v
     Public  → register holds an existential, secLeak'd (SyncVal)
     Secret  → register holds an existential *)
Definition gen_reg_asn {Σ} (s : reg_spec) : Assertion Σ :=
  let '(r, sp) := s in
  match sp with
  | Known v => r ↦ᵣ term_val ty_xlenbits v
  | Public  => asn.exist "v" ty_xlenbits (r ↦ᵣ term_var "v" ∗ secLeakvar "v")
  | Secret  => asn.exist "v" ty_xlenbits (r ↦ᵣ term_var "v")
  end.

Definition gen_pre {Σ} (specs : list reg_spec) : Assertion Σ :=
  List.fold_right (fun s acc => gen_reg_asn s ∗ acc) ⊤ specs.

(* The KNOWN value of a base-relative spec (PLAN-spec-layer D10): a val_spec
   over param_val, so Secret/Public are the existential cases and Known
   carries one of these. *)
Inductive param_val : Type :=
| PVConst (v : Val ty_xlenbits)    (* base-independent constant *)
| PVBaseOff (k : N).               (* base p + k *)

Definition reg_spec_rel : Type := gpr * val_spec param_val.
Definition mem_spec_rel : Type := N * val_spec param_val.   (* address = p + k *)

(* A register assertion over a base-relative spec, with the base as a
   parameter and no fixed context. *)
Definition gen_reg_asn_at {Σ : LCtx} (base : Term Σ ty_xlenbits)
    (s : reg_spec_rel) : Assertion Σ :=
  let '(r, sp) := s in
  match sp with
  | Public => asn.exist "v" ty_xlenbits (r ↦ᵣ term_var "v" ∗ secLeakvar "v")
  | Secret => asn.exist "v" ty_xlenbits (r ↦ᵣ term_var "v")
  | Known (PVConst v) => r ↦ᵣ term_val ty_xlenbits v
  | Known (PVBaseOff k) =>
      r ↦ᵣ term_binop bop.bvadd base (term_val ty_xlenbits (bv.of_N k))
  end.

Definition gen_regs_at {Σ : LCtx} (base : Term Σ ty_xlenbits)
    (specs : list reg_spec_rel) : Assertion Σ :=
  List.fold_right (fun s acc => gen_reg_asn_at base s ∗ acc) ⊤ specs.

(* NO memory-block builder here, deliberately.  Writing one Sigma-generically
   needs the base term WEAKENED under the `asn.exist "mv"` binder (the fixed-
   context gen_mem_asn_rel (removed) dodged this by re-resolving `term_var "p"` inline),
   and the only weakening to hand is `subst _ sub_wk1`, which diagnostics
   record as a Theta(|Sigma|^2) cost driver and which would put a non-
   transparent wrapper around every address for iFrame to trip over.
   More to the point: NEITHER worked precedent needs it.  Segment G touches no
   memory at all, and the sliding two-cell window of muladd's br_i31_sub loop
   has addresses that are LOGIC VARIABLES, not base-plus-literal, so it states
   its cells in extra_pre.  Generalising from zero examples is how the previous
   round of this machinery went wrong; when a segment with a fixed base-
   relative memory block actually appears, add the builder then. *)

(* ========================================================================== *)
(* 2b. BOUNDS                                                                  *)
(* ========================================================================== *)

(* Every compositional lemma was threading THREE bounds by hand -- 12 + 9 + 3
   = 24 hypothesis re-declarations across ~14 lemmas:
     Hrep : bv.bin (bv.of_N ia) + 4 * |instrs| < bv.exp2 xlenbits
     Hlen : bv.unsigned (bv.of_N ia) + Z.of_N bound <= Z.of_N lenAddr
     Hmax : bv.bin (bv.of_N ia) + bound <= maxAddr
   They are NOT independent.  maxAddr = minAddr + lenAddr and minAddr = 0, so
   Hmax and Hlen are the SAME fact in N and in Z; and Hrep follows from either
   plus lenAddr_rep, as long as the segment fits inside `bound`.

   So the caller supplies ONE fact -- the natural one, on the raw ia -- and the
   three forms each lemma happens to want are projections. *)
(* The CANONICAL segment address.  Two spellings of the same thing were in use
   -- `bv.add (bv.of_N ia) (bv.of_N off)`, what `inst place iota` produces
   since a placement is `p +b of_N head`, and `bv.of_N (ia + off)`, what
   the old seg_exitCond compared against (30 and 24 occurrences).  Any proof meeting
   both paid a bv.of_N_add rewrite; seg_addr_add is now the ONE conversion. *)
Definition seg_addr (ia off : N) : bv xlenbits := @bv.of_N xlenbits (ia + off).

Lemma seg_addr_add (ia off : N) :
  seg_addr ia off = bv.add (@bv.of_N xlenbits ia) (@bv.of_N xlenbits off).
Proof. unfold seg_addr. now rewrite bv.of_N_add. Qed.

Definition seg_fits_memory (ia bound : N) : Prop := (ia + bound <= lenAddr)%N.

(* ia is representable, so bv.of_N does not truncate it. *)
Lemma seg_fits_bin (ia bound : N) (H : seg_fits_memory ia bound) :
  bv.bin (@bv.of_N xlenbits ia) = ia.
Proof. apply bv.bin_of_N_small. pose proof lenAddr_rep. unfold seg_fits_memory in H. lia. Qed.

(* ---- pc ALGEBRA -----------------------------------------------------------
   Segment addresses are written TWO ways across the hand-written proofs:
   `bv.add (bv.of_N ia) (bv.of_N off)` (what `inst place iota` produces, since
   a placement term is `p +b of_N head`) and `bv.of_N (ia + off)` (what the
   old seg_exitCond compared against).  30 and 24 occurrences respectively, and
   every proof that meets both pays a bv.of_N_add rewrite to reconcile them.
   `seg_addr` is the canonical form; `seg_addr_add` is the one conversion, so a
   call site never has to think about which spelling it is holding. *)

(* ========================================================================== *)
(* 2b. CANONICAL ASSERTION ORDER (PLAN-order-free-consume, T2)                 *)
(* ========================================================================== *)

(* `asn_canon a` is `a` with its ∗-conjuncts in ONE fixed order, so that how a
   contract author happened to order them cannot change what the executor does
   with it.  The executor's consume and produce walk ∗ left to right, which
   makes order matter: a pure conjunct asserted before the chunk that pins its
   variable meets an unknown evar.  Every generated segment contract states its
   pre and post through this function (gen_seg_contract_at below).

   How it works: `flat` turns the assertion into a telescope (`Tele`): leading
   ∃ binders, then a flat list of atoms.  ∃ is hoisted out of ∗ only, never out
   of an `or`.  An `or` is a single atom whose two branches are canonicalised
   on their own.  `isort` then sorts the atoms STABLY by class, and `rebuild`
   puts back the ∃s and a right-nested ∗ chain.

   The class of a pure atom depends on whether it mentions an ∃ binder of
   the assertion (`fm_bound`; `rebuild_k` counts the binders).  An atom over
   an existential goes AFTER the chunks: in a CONSUME the existential is an
   angelic evar that only a chunk match (or a bare equation) pins, and a
   formula asserted before that is asserted about an unknown
   (`VY = y1 ++ y2` ahead of the arrays holding y1, y2: RsaMontymulOuter
   valid_mmb, PLAN-order-free-consume §9).  The classes:
     0  secLeak over free variables only;
     1  an equation with a bare variable on one side (propeq, or relop eq),
        over free variables only; or a PIN `x = t` with x a bare ∃-bound
        variable and t free of bound variables (`is_pin`): in a consume it
        instantiates the evar x, so the chunk matches after it see x's value
        (`c0 = 0` in RsaMontymul's mmt/mmq posts);
     2  chunks, `or`, pattern matches;
     3  secLeak mentioning an ∃-bound variable;
     4  a bare-variable equation mentioning an ∃-bound variable, other than
        a pin;
     5  other pure formulas, and debug.
   Within each group secLeak precedes the equations, so that when an
   equation is assumed the variables stated public are already known
   public: the solver's S2 (pick_pref, core-solver) decides at that moment
   which variable to eliminate, and must eliminate the one NOT stated public
   (a total `T = k + c` loses T, not k).
   Stable: atoms of the same class keep the author's order.

   An assertion containing a `pattern_match` is returned unchanged (`has_pm`).
   Moving a conjunct past a match on its own variable changes what it means
   (cfgver-contracts, "pattern match exception").

   Soundness: `asn_canon_interp`, `interpret (asn_canon a) ι ⊣⊢ interpret a ι`.
   The proof only uses that ∗ is a commutative monoid and that ∃ distributes
   over ∗ (bi.sep_exist_l/r), so canonicalising never changes what a contract
   MEANS.  Readers of a generated contract therefore start with
   `rewrite asn_canon_interp` and then reason about the order as written. *)

#[local] Existing Instance asn.sub_assertion.
Module Canon.
  Local Open Scope list_scope.
  Inductive Tele (Σ : LCtx) : Type :=
  | tnil (l : list (Assertion Σ))
  | tex (x : LVar) (τ : Ty) (t : Tele (Σ ▻ x∷τ)).
  Arguments tnil {Σ} l.
  Arguments tex {Σ} x τ t.

  Fixpoint tsubst {Σ1} (t : Tele Σ1) {Σ2} (ζ : Sub Σ1 Σ2) {struct t} : Tele Σ2 :=
    match t with
    | tnil l => tnil (List.map (fun a => subst a ζ) l)
    | tex x τ t => tex x τ (tsubst t (sub_up1 ζ))
    end.

  Fixpoint tapp_l {Σ} (t : Tele Σ) : list (Assertion Σ) -> Tele Σ :=
    match t with
    | tnil l' => fun l => tnil (l ++ l')
    | tex x τ t => fun l => tex x τ (tapp_l t (List.map (fun a => subst a sub_wk1) l))
    end.

  Fixpoint tsep {Σ} (t1 : Tele Σ) : Tele Σ -> Tele Σ :=
    match t1 with
    | tnil l => fun t2 => tapp_l t2 l
    | tex x τ t1 => fun t2 => tex x τ (tsep t1 (tsubst t2 sub_wk1))
    end.

  Definition is_var {Σ σ} (t : Term Σ σ) : bool :=
    match t with term_var _ => true | _ => false end.

  (* Does a term / formula mention one of the k innermost variables, i.e.
     one of the ∃ binders hoisted so far?  Syntactic and conservative: a
     tuple, record, user predicate or `formula_prop` counts as mentioning
     one (it is then placed later, which is the safe side). *)
  Fixpoint tm_bound (k : nat) {Σ σ} (t : Term Σ σ) : bool :=
    match t with
    | @term_var _ _ _ xIn => Nat.ltb (ctx.in_at xIn) k
    | term_val _ _ => false
    | term_relval _ _ => false
    | term_binop _ t1 t2 => tm_bound k t1 || tm_bound k t2
    | term_unop _ t1 => tm_bound k t1
    | term_union _ _ t1 => tm_bound k t1
    | _ => true
    end.

  Fixpoint fm_bound (k : nat) {Σ} (F : Formula Σ) : bool :=
    match F with
    | formula_bool t => tm_bound k t
    | formula_secLeak t => tm_bound k t
    | formula_relop _ t1 t2 => tm_bound k t1 || tm_bound k t2
    | formula_propeq t1 t2 => tm_bound k t1 || tm_bound k t2
    | formula_true => false
    | formula_false => false
    | formula_and F1 F2 => fm_bound k F1 || fm_bound k F2
    | formula_or F1 F2 => fm_bound k F1 || fm_bound k F2
    | _ => true
    end.

  (* a bare ∃-bound variable *)
  Definition is_bvar (k : nat) {Σ σ} (t : Term Σ σ) : bool :=
    match t with
    | @term_var _ _ _ xIn => Nat.ltb (ctx.in_at xIn) k
    | _ => false
    end.
  (* a PIN: `x = t` or `t = x`, x a bare ∃-bound variable, t mentioning no
     bound variable.  In a consume it instantiates the evar x by
     unification, so it goes EARLY (class 1), before the chunks it helps
     match. *)
  Definition is_pin (k : nat) {Σ σ} (t1 t2 : Term Σ σ) : bool :=
    (is_bvar k t1 && negb (tm_bound k t2)) || (is_bvar k t2 && negb (tm_bound k t1)).

  Definition fcls (k : nat) {Σ} (F : Formula Σ) : nat :=
    let b := fm_bound k F in
    match F with
    | formula_propeq t1 t2 =>
        if is_var t1 || is_var t2 then (if b && negb (is_pin k t1 t2) then 4 else 1) else 5
    | formula_relop o t1 t2 =>
        match o with
        | BinOps.bop.eq =>
            if is_var t1 || is_var t2 then (if b && negb (is_pin k t1 t2) then 4 else 1) else 5
        | _ => 5
        end
    | formula_secLeak _ => if b then 3 else 0
    | _ => 5
    end.

  Definition acls (k : nat) {Σ} (a : Assertion Σ) : nat :=
    match a with
    | asn.formula F => fcls k F
    | asn.chunk _ | asn.chunk_angelic _ | asn.or _ _ | asn.pattern_match _ _ _ => 2
    | _ => 5
    end.

  Fixpoint ins (k : nat) {Σ} (a : Assertion Σ) (l : list (Assertion Σ)) : list (Assertion Σ) :=
    match l with
    | [] => [a]
    | b :: l' => if Nat.leb (acls k a) (acls k b) then a :: l else b :: ins k a l'
    end.

  Fixpoint isort (k : nat) {Σ} (l : list (Assertion Σ)) : list (Assertion Σ) :=
    match l with
    | [] => []
    | a :: l' => ins k a (isort k l')
    end.

  Fixpoint seps {Σ} (l : list (Assertion Σ)) : Assertion Σ :=
    match l with
    | [] => asn.formula formula_true
    | [a] => a
    | a :: l' => asn.sep a (seps l')
    end.

  (* k counts the ∃ binders already passed: the atoms of `tnil l` live in
     Σ ▻ x1 ▻ … ▻ xk, and the last k variables are the bound ones. *)
  Fixpoint rebuild_k (k : nat) {Σ} (t : Tele Σ) : Assertion Σ :=
    match t with
    | tnil l => seps (isort k l)
    | tex x τ t => asn.exist x τ (rebuild_k (S k) t)
    end.
  Definition rebuild {Σ} (t : Tele Σ) : Assertion Σ := rebuild_k 0 t.

  Fixpoint has_pm {Σ} (a : Assertion Σ) : bool :=
    match a with
    | asn.pattern_match _ _ _ => true
    | asn.sep a1 a2 | asn.or a1 a2 => has_pm a1 || has_pm a2
    | asn.exist _ _ a => has_pm a
    | _ => false
    end.

  Fixpoint flat {Σ} (a : Assertion Σ) : Tele Σ :=
    match a with
    | asn.sep a1 a2 => tsep (flat a1) (flat a2)
    | asn.or a1 a2 => tnil [asn.or (rebuild (flat a1)) (rebuild (flat a2))]
    | asn.exist x τ a => tex x τ (flat a)
    | a => tnil [a]
    end.
End Canon.

Definition asn_canon {Σ} (a : Assertion Σ) : Assertion Σ :=
  if Canon.has_pm a then a else Canon.rebuild (Canon.flat a).

Section CanonInterp.
  Import Canon.
  Local Open Scope list_scope.
  Context {PROP : bi} {biA : BiAffine PROP} {PI : PredicateDef PROP}.

  Fixpoint tint {Σ} (t : Tele Σ) (ι : Valuation Σ) : PROP :=
    match t with
    | tnil l => [∗ list] a ∈ l, asn.interpret a ι
    | tex x τ t => bi_exist (fun v : RelVal τ => tint t (env.snoc ι (x∷τ) v))
    end%I.

  Lemma tint_subst {Σ1} (t : Tele Σ1) {Σ2} (ζ : Sub Σ1 Σ2) (ι : Valuation Σ2) :
    tint (tsubst t ζ) ι ⊣⊢ tint t (inst ζ ι).
  Proof.
    revert Σ2 ζ ι; induction t as [Σ l|Σ x τ t IH]; intros Σ2 ζ ι; cbn.
    - rewrite big_sepL_fmap. apply big_sepL_proper; intros.
      apply asn.interpret_subst.
    - apply bi.exist_proper; intros v. rewrite IH. now rewrite inst_sub_up1.
  Qed.

  Lemma tint_app_l {Σ} (t : Tele Σ) (l : list (Assertion Σ)) (ι : Valuation Σ) :
    tint (tapp_l t l) ι ⊣⊢ ([∗ list] a ∈ l, asn.interpret a ι) ∗ tint t ι.
  Proof.
    revert l ι; induction t as [Σ l'|Σ x τ t IH]; intros l ι; cbn.
    - apply big_sepL_app.
    - setoid_rewrite IH. rewrite bi.sep_exist_l. apply bi.exist_proper; intros v.
      f_equiv; [|done]. rewrite big_sepL_fmap. apply big_sepL_proper; intros.
      rewrite asn.interpret_subst. now rewrite inst_sub_wk1.
  Qed.

  Lemma tint_sep {Σ} (t1 t2 : Tele Σ) (ι : Valuation Σ) :
    tint (tsep t1 t2) ι ⊣⊢ tint t1 ι ∗ tint t2 ι.
  Proof.
    revert t2 ι; induction t1 as [Σ l|Σ x τ t1 IH]; intros t2 ι; cbn.
    - apply tint_app_l.
    - setoid_rewrite IH. rewrite bi.sep_exist_r. apply bi.exist_proper; intros v.
      f_equiv; [done|]. rewrite tint_subst. now rewrite inst_sub_wk1.
  Qed.

  Lemma seps_sound {Σ} (l : list (Assertion Σ)) (ι : Valuation Σ) :
    asn.interpret (seps l) ι ⊣⊢ [∗ list] a ∈ l, asn.interpret a ι.
  Proof.
    induction l as [|a l IH]; cbn.
    - apply (anti_symm _); iIntros "H"; [iDestruct "H" as "[_ $]" | iSplit; done].
    - destruct l as [|b l]; cbn.
      + now rewrite right_id.
      + f_equiv. exact IH.
  Qed.

  Lemma ins_perm k {Σ} (a : Assertion Σ) (l : list (Assertion Σ)) : ins k a l ≡ₚ a :: l.
  Proof.
    induction l as [|b l IH]; cbn; [done|].
    destruct Nat.leb; [done|]. rewrite IH. apply perm_swap.
  Qed.

  Lemma isort_perm k {Σ} (l : list (Assertion Σ)) : isort k l ≡ₚ l.
  Proof. induction l as [|a l IH]; cbn; [done|]. now rewrite ins_perm IH. Qed.

  Lemma rebuild_k_sound k {Σ} (t : Tele Σ) (ι : Valuation Σ) :
    asn.interpret (rebuild_k k t) ι ⊣⊢ tint t ι.
  Proof.
    revert k ι; induction t as [Σ l|Σ x τ t IH]; intros k ι; cbn.
    - rewrite seps_sound. apply big_opL_permutation, isort_perm.
    - apply bi.exist_proper; intros v. apply IH.
  Qed.

  Lemma rebuild_sound {Σ} (t : Tele Σ) (ι : Valuation Σ) :
    asn.interpret (rebuild t) ι ⊣⊢ tint t ι.
  Proof. apply rebuild_k_sound. Qed.

  Lemma flat_sound {Σ} (a : Assertion Σ) (ι : Valuation Σ) :
    tint (flat a) ι ⊣⊢ asn.interpret a ι.
  Proof.
    revert ι; induction a; intros ι; cbn; try (now rewrite right_id).
    - rewrite tint_sep. now rewrite IHa1 IHa2.
    - rewrite right_id !rebuild_sound. now rewrite IHa1 IHa2.
    - apply bi.exist_proper; intros v. apply IHa.
  Qed.

  Lemma asn_canon_interp {Σ} (a : Assertion Σ) (ι : Valuation Σ) :
    asn.interpret (asn_canon a) ι ⊣⊢ asn.interpret a ι.
  Proof.
    unfold asn_canon. destruct has_pm; [done|].
    now rewrite rebuild_sound flat_sound.
  Qed.

  (* The form a reader of a segment's precondition meets: the executor
     appends minimal_pre outside the canonical part. *)
  Lemma asn_canon_interp_ext {Σ} (a : Assertion (Σ ▻ "a"∷ty_xlenbits))
      (ι : Valuation (Σ ▻ "a"∷ty_xlenbits)) :
    asn.interpret (extend_to_minimal_pre (asn_canon a)) ι
    ⊣⊢ asn.interpret (extend_to_minimal_pre a) ι.
  Proof. unfold extend_to_minimal_pre. cbn [asn.interpret]. now rewrite asn_canon_interp. Qed.
End CanonInterp.

(* ========================================================================== *)
(* 3. THE SEGMENT CONTRACT GENERATOR                                           *)
(* ========================================================================== *)

(* `base` and `base_a` are THE SAME TERM at two contexts (`term_var "p"` in
   both).  Two arguments rather than one, because an Assertion's context is an
   index: cfg_placement lives at Sigma while the precondition lives at
   Sigma > "a", and a `Term Sigma` does not weaken into `Term (Sigma > "a")`.
   The hand-written segments already paid this cost by writing the pc-eq term
   inline; passing it twice is no worse and keeps every term syntactically
   transparent (no `subst _ sub_wk1` wrappers for iFrame to trip over).

   SELF-CONTAINED (2026-09-25, PLAN-self-contained-segments.md).  A segment's
   contract is stated as if the segment were the whole program: its own code,
   its own code base, its own load address `ia`, exit targets relative to
   ITSELF.  It used to take `head prog skip take` -- a byte offset into, the
   list of, and a slice of the ENCLOSING program -- so decisions of the bigger
   program leaked into every segment's contract and VC.  Where a segment sits
   in a program is now a COMPOSITION fact (GenCompose.contract_run: placement
   plus AST containment), never a field of the segment.  The code bound is derived, `4 * |code|`: every call
   site in the tree already passed exactly that (as loop_code_extent had found
   for the loops). *)
(* The address-space bound on ONE base, as a precondition conjunct.  Factored
   out because gen_seg_contract emits it for the code base while the loop
   invariant has to RE-establish exactly the same conjunct at the back edge:
   two spellings of one formula is how they drift. *)
Definition gen_base_bound {Σ : LCtx} (base : Term Σ ty_xlenbits) (bound : N)
    : Assertion Σ :=
  asn.formula (formula_relop bop.le
     (term_binop bop.plus (term_unop uop.unsigned base)
        (term_val ty.int (Z.of_N bound)))
     (term_val ty.int (Z.of_N lenAddr))).

Definition gen_seg_contract_at {Σ : LCtx}
    (base   : Term Σ ty_xlenbits)
    (base_a : Term (Σ ▻ "a"∷ty_xlenbits) ty_xlenbits)
    (* THE exit, as a term over Σ (PLAN-rsa.md, 2026-10-22).  Usually an
       offset into the segment's own code (gen_seg_contract below); for a
       FUNCTION it is the return address, a variable the precondition binds to
       X1 -- entered from every call site with whatever X1 holds there,
       because sexec_block instantiates Σ angelically and resumes at
       `subst cfg_exit`.  Either way the exit must be a SyncVal under the
       precondition (etable_rel): an offset exit gets that from the placement,
       a variable one from a `secLeak` conjunct the author writes
       (GenCompose.seg_exit_sync_off / seg_exit_sync_pub). *)
    (ex : Term Σ ty_xlenbits)
    (* The segment's own code, as the SPEC (`list AST`): what sits in memory.
       The table is built from the ANNOTATED list `cfg_vc` takes as an
       argument; the two are tied by `strip a = cfg_instrs c` at the
       soundness bridge. *)
    (code : list AST)
    (fl : nat)
    (regs : list reg_spec_rel)
    (extra_pre : Assertion (Σ ▻ "a"∷ty_xlenbits))
    (post : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits))
    : @CFGVerifierContract Σ :=
  @MkCFGVerifierContract Σ
    base
    ex
    (asn_canon
      ( asn_pc_eq base_a
        ∗ gen_base_bound base_a (4 * N.of_nat (length code))
        ∗ extra_pre
        ∗ gen_regs_at base_a regs ))
    code
    fl
    (* minimal_pre is appended HERE rather than left to the caller, so the
       post MIRRORS the pre: CFG_VC_triple already wraps the precondition in
       extend_to_minimal_pre, and the asymmetry was a real bug source.  A post
       that forgets to hand cur_privilege / inv_leakage back consumes them on
       every trip, so the loop body can only ever run ONCE -- which is exactly
       what happened to amBody_post, and it fails late and confusingly. *)
    (asn_canon (post ∗ minimal_pre))%asn.

(* The common case: the exit is an offset `target` RELATIVE to the segment. *)
Definition gen_seg_contract {Σ : LCtx}
    (base   : Term Σ ty_xlenbits)
    (base_a : Term (Σ ▻ "a"∷ty_xlenbits) ty_xlenbits)
    (code : list AST)
    (target : N)                  (* THE exit offset, RELATIVE to the segment *)
    (fl : nat)
    (regs : list reg_spec_rel)
    (extra_pre : Assertion (Σ ▻ "a"∷ty_xlenbits))
    (post : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits))
    : @CFGVerifierContract Σ :=
  gen_seg_contract_at base base_a (exit_of_off base target) code fl regs
    extra_pre post.

(* ---- SEGMENT SPECS: one record per generated block (PLAN-segspec) ---------
   Every generated block used to be built by restating `base` twice -- as a
   term over Σ and again over Σ ▻ "a" -- and the heavy side re-proved, per
   site, that the two agree (Hba), that the base is FIXED (Hfix), and, for a
   function, that the return address is a SyncVal (Hex).  The record names the
   base ONCE, as a variable of the FIXED context with its membership proof
   (LoopSpec C4's move), and derives both terms from that one proof, so all
   three facts are structural: GenCompose.blkValid_of_spec proves them once.

   THE exit of a segment: an offset into its own code, or a variable (a
   function's return address) the precondition makes public.  `ss_contract`
   adds that `secLeak r` conjunct itself; the author does not write it. *)
Inductive SegExit (F E : LCtx) : Type :=
| ExitOff (target : N)
| ExitRet (r : string) (r_in : ctx.In (r∷ty_xlenbits) (F ▻▻ E)).
Arguments ExitOff {F E} target.
Arguments ExitRet {F E} r {r_in}.

(* A block with fixed parameters F and entry parameters E (a `selfBlk` is
   E := [ctx]).  `ss_base_in` lives in F BY TYPE: the placement may depend only
   on the fixed half. *)
Record SegSpec (F E : LCtx) : Type := MkSegSpec
  { ss_base_var : string
  ; ss_base_in  : ctx.In (ss_base_var∷ty_xlenbits) F
  ; ss_exit     : SegExit F E
  ; ss_code     : list AST
  ; ss_fuel     : nat
  ; ss_regs     : list reg_spec_rel
  ; ss_pre      : Assertion (F ▻▻ E ▻ "a"∷ty_xlenbits)
  ; ss_post     : Assertion (F ▻▻ E ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) }.
(* `&`: unify with the expected type BEFORE the arguments, or a `selfBlk`
   literal fails to unify `?F ▻▻ ?E ▻ "a"` with `R ▻ "a"` in `ss_pre`. *)
Arguments MkSegSpec {F E} & ss_base_var {ss_base_in} ss_exit ss_code ss_fuel
  ss_regs ss_pre ss_post.
Arguments ss_base_var {F E} s.
Arguments ss_base_in {F E} s.
Arguments ss_exit {F E} s.
Arguments ss_code {F E} s.
Arguments ss_fuel {F E} s.
Arguments ss_regs {F E} s.
Arguments ss_pre {F E} s.
Arguments ss_post {F E} s.

(* The base over the block context, and the SAME variable one binder further
   out: the two `term_var`s the generator takes, from one membership proof. *)
Definition ss_base {F E} (s : SegSpec F E) : Term (F ▻▻ E) ty_xlenbits :=
  @term_var _ (ss_base_var s) ty_xlenbits (ctx.in_cat_left E (ss_base_in s)).
Definition ss_base_a {F E} (s : SegSpec F E)
    : Term (F ▻▻ E ▻ "a"∷ty_xlenbits) ty_xlenbits :=
  @term_var _ (ss_base_var s) ty_xlenbits
    (ctx.in_succ (ctx.in_cat_left E (ss_base_in s))).

Definition ss_contract {F E} (s : SegSpec F E) : @CFGVerifierContract (F ▻▻ E) :=
  match ss_exit s with
  | ExitOff t => gen_seg_contract (ss_base s) (ss_base_a s) (ss_code s) t
                   (ss_fuel s) (ss_regs s) (ss_pre s) (ss_post s)
  | @ExitRet _ _ r rin =>
      gen_seg_contract_at (ss_base s) (ss_base_a s) (@term_var _ r ty_xlenbits rin)
        (ss_code s) (ss_fuel s) (ss_regs s)
        (asn.sep (asn.formula (formula_secLeak
                                 (@term_var _ r ty_xlenbits (ctx.in_succ rin))))
           (ss_pre s))
        (ss_post s)
  end.

Definition ss_blk {F E} (s : SegSpec F E) : BlkAnnot :=
  {| blk_fixed := F; blk_entry := E; blk_contract := ss_contract s |}.

(* `solve_param_vc` lived here and is GONE: it was character-for-character the
   standard parametric-base discharge, which ~150 other sites wrote out.  One
   spelling now, `solve_param_vc`, defined in Contracts.v beside the tactics
   it calls -- a segment needs nothing a parametric-base contract does not. *)

(* `t + off`, except that a ZERO offset must produce the bare term: the
   contract has to match the term the executor builds, and a register the loop
   does not move is written `r |-> term_var v`, not `r |-> v + 0`. *)
Definition addr_off {Σ : LCtx} (t : Term Σ ty_xlenbits) (off : Val ty_xlenbits)
    : Term Σ ty_xlenbits :=
  if bv.eqb off bv.zero then t
  else term_binop bop.bvadd t (term_val ty_xlenbits off).

(* ========================================================================= *)
(* SELF-CONTAINED register specs: PVVar / PQAt                               *)
(*                                                                           *)
(* `gen_regs_at` applies ONE base term to every `PVBaseOff`, which is right   *)
(* for a whole-program contract (everything is an offset from `p`) and wrong  *)
(* for a SELF-CONTAINED one, where the code base and each data base are       *)
(* separate parameters.  A segment that says "X2 holds the stack base" cannot *)
(* say it with `PVBaseOff` when the base term is the CODE base.               *)
(*                                                                           *)
(* Fix, mirroring `cell_spec` rather than inventing a second idiom: index the *)
(* spec by Sigma and let each entry name its OWN base VARIABLE plus an        *)
(* offset.  The membership proof is implicit and resolved by ctx.resolution   *)
(* at the call site, exactly as `MkCellSpec`'s is.                            *)
(*                                                                           *)
(* `PQAt b k` is "register holds (b + k)"; `PVVar b` is the k=0 sugar.  The   *)
(* old `PVBaseOff k` is the special case `PQAt <the code base var> k`, so     *)
(* nothing is lost and `reg_spec_rel` is untouched -- the whole-program       *)
(* contracts keep working unchanged.                                         *)
(* ========================================================================= *)

(* The KNOWN value of a register (PLAN-spec-layer D10): Secret/Public are
   val_spec's existential cases.  A Known register is public in both runs,
   so a PQAt value is secLeak'd (the pre-D10 form allowed a non-public PQAt;
   no example ever used one). *)
Inductive param_val_q (Σ : LCtx) : Type :=
| PQConst (v : Val ty_xlenbits)
| PQAt (b : string) (bIn : (b∷ty_xlenbits ∈ Σ)%katamaran) (k : N).

Arguments PQConst {Σ} v.
Arguments PQAt {Σ} b bIn k.

(* "this register holds the value of logic variable b" *)
Definition PVVar {Σ : LCtx} (b : string)
    {bIn : (b∷ty_xlenbits ∈ Σ)%katamaran} : param_val_q Σ :=
  @PQAt Σ b bIn 0.

(* "this register holds b + k" *)
Definition PVOff {Σ : LCtx} (b : string)
    {bIn : (b∷ty_xlenbits ∈ Σ)%katamaran} (k : N) : param_val_q Σ :=
  @PQAt Σ b bIn k.

Definition reg_spec_q (Σ : LCtx) : Type := gpr * val_spec (param_val_q Σ).

(* At the PRE context (Σ |> "a"): one ctx.in_succ past the segment's own Σ,
   and a second inside the existential binder -- the same two-level shift
   gen_cells_pre performs, and for the same reason. *)
Definition gen_reg_asn_q {Σ : LCtx} (s : reg_spec_q Σ)
    : Assertion (Σ ▻ "a"∷ty_xlenbits) :=
  let '(r, sp) := s in
  match sp with
  | Public =>
      asn.exist "v" ty_xlenbits
        (let v := @term_var _ "v" _ ctx.in_zero in
         (r ↦ᵣ v ∗ asn.formula (formula_secLeak v))%asn)
  | Secret =>
      asn.exist "v" ty_xlenbits
        (let v := @term_var _ "v" _ ctx.in_zero in (r ↦ᵣ v)%asn)
  | Known (PQConst v) => (r ↦ᵣ term_val ty_xlenbits v)%asn
  | Known (PQAt b bIn k) =>
      (* `addr_off` collapses a ZERO offset, so `PVVar b` yields the bare
         `term_var b` rather than `b + 0`.  Those are equal but not
         SYNTACTICALLY equal, and the difference is enough to fail the VC.
         And the value is secLeak'd: for a whole-program contract the base
         is `p`, whose publicness is established once elsewhere, but a
         self-contained segment's data base is a PARAMETER and nothing else
         says it is public. *)
      let a := addr_off (@term_var _ b _ (ctx.in_succ bIn)) (bv.of_N k) in
      (r ↦ᵣ a ∗ asn.formula (formula_secLeak a))%asn
  end.

Definition gen_regs_q {Σ : LCtx} (specs : list (reg_spec_q Σ))
    : Assertion (Σ ▻ "a"∷ty_xlenbits) :=
  List.fold_right (fun s acc => (gen_reg_asn_q s ∗ acc)%asn) ⊤%asn specs.

(* ========================================================================== *)
(* DATA LAYOUT: cells and arrays, contiguous by construction (2026-10-02)     *)
(* ========================================================================== *)
(* A program's data as an ORDERED list, laid out word by word from an address
   term: a cell (DCell), an array of `count` words (DArr, an `arrv` chunk
   walking up or down, its value a NAMED variable -- PLAN-arrv D12), or an anchor (DAt x: "the next word is at x", a pure
   fact, after which addresses are x-relative so the code's own x-relative
   addresses stay intact).  The counts are TERMS, so one contract states a
   data region whose size is symbolic -- the parametric muladd's limb arrays
   (count M - 2 for M = (31 + b) >> 5).  The trusted statement quotes
   `concretize_data`, which lays the cells out ascending and contiguous from
   one absolute address, so the bridge's HDataAddrs holds by construction
   (concretize_data_addrs); EndToEnd.gen_implpre_data is the ImplPre, once.

   The builder goes in a segment's `extra_pre`; gen_seg_contract is
   unchanged.  An existential cell's address is weakened under its binder
   (subst _ sub_wk1), which the note above warns about for VC cost; it is
   one weakening per such cell, not per step. *)

Inductive arr_dir := ArrUp | ArrDown.

(* The data's terms (cells, counts, anchors, pointers) are over S; an array's
   VALUE is not a term but a NAME (PLAN-arrv D12): each DArr/DBytes owns one
   variable of the VALUE context `data_vctx ds`, which the contract appends
   to its own (R ▻▻ data_vctx data), so no count, address or premise can
   mention a value -- independence by typing (D11) -- and the bridge chooses
   the values after the runs (EndToEnd.data_vals, D9). *)
Inductive data_spec (S : LCtx) : Type :=
| DCell (s : val_spec (Term S ty_xlenbits))
(* `count` words walking up or down, holding the list `v` -- for ArrDown
   listed from the array's start, the TOP word *)
| DArr (pub : bool) (dir : arr_dir) (count : Term S ty_xlenbits) (v : string)
(* `count` BYTES walking up (an `arrv 1`) holding `v`, stored as ⌈count/4⌉
   words: the trusted statement's memory is word-granular, so the bytes past
   `count` in the last word are owned by the statement and dropped by the
   ImplPre.  The next item starts at the next word. *)
| DBytes (pub : bool) (count : Term S ty_xlenbits) (v : string)
| DAt (x : Term S ty_xlenbits)
(* a POINTER: the following cells are at x, wherever that is -- no
   contiguity with what came before.  The statement lays them out at x's
   value; disjointness is the bridge's data_layout_ok premise. *)
| DPtr (x : Term S ty_xlenbits).
Arguments DCell {S} s.
Arguments DArr {S} pub dir count v.
Arguments DBytes {S} pub count v.
Arguments DAt {S} x.
Arguments DPtr {S} x.

(* one value variable per array; the FIRST array is the LAST variable, so a
   recursion over the data peels the context with env.head / env.tail *)
Fixpoint data_vctx {S} (ds : list (data_spec S)) : LCtx :=
  match ds with
  | nil => ctx.nil
  | cons (DArr _ _ _ v) ds => data_vctx ds ▻ v∷clemv_ty 4
  | cons (DBytes _ _ v) ds => data_vctx ds ▻ v∷clemv_ty 1
  | cons _ ds => data_vctx ds
  end.

Definition t_add {Σ} (t : Term Σ ty_xlenbits) (c : Z) : Term Σ ty_xlenbits :=
  term_binop bop.bvadd t (term_val ty_xlenbits (bv.of_Z c)).
Definition t_add4n {Σ} (t n : Term Σ ty_xlenbits) : Term Σ ty_xlenbits :=
  term_binop bop.bvadd t (term_binop bop.bvmul (term_val ty_xlenbits (bv.of_N 4)) n).

(* ⌈c/4⌉, the word count of c bytes: (c + 3) >> 2 *)
Definition t_ceil4 {Σ} (c : Term Σ ty_xlenbits) : Term Σ ty_xlenbits :=
  term_binop bop.shiftr (t_add c 3) (term_val (ty.bvec 5) (bv.of_N 2)).

Definition asn_in_range_at {Σ} (x : Term Σ ty_xlenbits) : Assertion Σ :=
  asn.formula (formula_relop bop.le
    (term_binop bop.plus (term_unop uop.unsigned x) (term_val ty.int 4%Z))
    (term_val ty.int (Z.of_N maxAddr))).

Definition gen_cell_at {Σ} (a : Term Σ ty_xlenbits)
    (s : val_spec (Term Σ ty_xlenbits)) : Assertion Σ :=
  match s with
  | Known t => (a ↦ₘ t ∗ asn.formula (formula_secLeak t))%asn
  | Public =>
      let a' : Term (Σ ▻ "mv"∷ty_xlenbits) ty_xlenbits :=
        subst a (sub_wk1 (b := "mv"∷ty_xlenbits)) in
      asn.exist "mv" ty_xlenbits (a' ↦ₘ term_var "mv" ∗ secLeakvar "mv")%asn
  | Secret =>
      let a' : Term (Σ ▻ "mv"∷ty_xlenbits) ty_xlenbits :=
        subst a (sub_wk1 (b := "mv"∷ty_xlenbits)) in
      asn.exist "mv" ty_xlenbits (a' ↦ₘ term_var "mv")%asn
  end.

(* a public array: its whole value is public (secLeak of a list is
   all-or-nothing, PLAN-arrv §1.2) *)
Definition gen_pub_at {Σ σ} (pub : bool) (A : Assertion Σ) (v : Term Σ σ) : Assertion Σ :=
  if pub then (A ∗ asn.formula (formula_secLeak v))%asn else A.

(* up: words a .. a+4(c-1);  down: the same words, the arrv starting at the
   top.  `t` is the arrv's tag (PLAN-arrv D15: the value's name) *)
Definition gen_arr_at {Σ} (a : Term Σ ty_xlenbits) (pub : bool) (dir : arr_dir)
    (c : Term Σ ty_xlenbits) (t : string) (vs : Term Σ (clemv_ty 4)) : Assertion Σ :=
  gen_pub_at pub
    match dir with
    | ArrUp => clem_arrv 4 4 t a c (t_add4n a c) vs
    | ArrDown => clem_arrv 4 (-4) t (t_add (t_add4n a c) (-4)) c (t_add a (-4)) vs
    end vs.

(* The data at `a`, its S terms read through ζ and its values through ν.  A
   whole program uses ζ/ν = the two halves of R ▻▻ data_vctx data
   (gen_prog_contract); a block points ν at its own variables. *)
Fixpoint gen_data_at {S Σ} (ζ : Sub S Σ) (a : Term Σ ty_xlenbits) (ds : list (data_spec S))
    : Sub (data_vctx ds) Σ -> Assertion Σ :=
  match ds return Sub (data_vctx ds) Σ -> Assertion Σ with
  | nil => fun _ => ⊤%asn
  | cons (DCell sp) ds => fun ν =>
      (gen_cell_at a (val_spec_map (fun t => subst t ζ) sp) ∗ asn_in_range_at a
       ∗ gen_data_at ζ (t_add a 4) ds ν)%asn
  | cons (DArr pub dir c v) ds => fun ν =>
      (gen_arr_at a pub dir (subst c ζ) v (env.head ν)
       ∗ gen_data_at ζ (t_add4n a (subst c ζ)) ds (env.tail ν))%asn
  | cons (DBytes pub c v) ds => fun ν =>
      (gen_pub_at pub (clem_arrv 1 1 v a (subst c ζ) (term_binop bop.bvadd a (subst c ζ)) (env.head ν))
         (env.head ν)
       ∗ gen_data_at ζ (t_add4n a (t_ceil4 (subst c ζ))) ds (env.tail ν))%asn
  | cons (DAt x) ds => fun ν =>
      (asn.formula (formula_propeq (subst x ζ) a) ∗ gen_data_at ζ (subst x ζ) ds ν)%asn
  | cons (DPtr x) ds => fun ν => gen_data_at ζ (subst x ζ) ds ν
  end.

(* ---- the statement side ------------------------------------------------- *)

Definition rv_val (r : RelVal ty_xlenbits) : bv xlenbits := ty.projLeft r.
Definition data_count {Σ} (ι : Valuation Σ) (c : Term Σ ty_xlenbits) : nat :=
  N.to_nat (bv.bin (rv_val (inst (T := fun Σ => Term Σ ty_xlenbits) c ι))).

(* An array's cells: Public or Secret by its flag. *)
Definition pub_spec (pub : bool) : val_spec (Val ty_word) :=
  if pub then Public else Secret.

(* the cells, ascending from the absolute address off *)
Fixpoint concretize_data {Σ} (ι : Valuation Σ) (off : N) (ds : list (data_spec Σ))
    : list mem_cell :=
  match ds with
  | nil => nil
  | cons (DCell sp) ds =>
      cons (off, val_spec_map (fun t => rv_val (inst (T := fun Σ => Term Σ ty_xlenbits) t ι)) sp)
        (concretize_data ι (off + 4) ds)
  | cons (DArr pub _ c _) ds =>
      List.map (fun i => ((off + 4 * N.of_nat i)%N, pub_spec pub))
        (List.seq 0 (data_count ι c))
      ++ concretize_data ι (off + 4 * N.of_nat (data_count ι c)) ds
  | cons (DBytes pub c _) ds =>
      List.map (fun i => ((off + 4 * N.of_nat i)%N, pub_spec pub))
        (List.seq 0 (data_count ι (t_ceil4 c)))
      ++ concretize_data ι (off + 4 * N.of_nat (data_count ι (t_ceil4 c))) ds
  | cons (DAt _) ds => concretize_data ι off ds
  | cons (DPtr x) ds => concretize_data ι (bv.bin (rv_val (inst (T := fun Σ => Term Σ ty_xlenbits) x ι))) ds
  end.

(* What the ImplPre needs of the valuation: every cell in range, a pinned
   value public and sync, a count sync, an anchor at the current address. *)
Fixpoint data_ok {Σ} (ι : Valuation Σ) (off : N) (ds : list (data_spec Σ)) : Prop :=
  match ds with
  | nil => True
  | cons (DCell sp) ds =>
      (off + 4 <= maxAddr)%N
      /\ (match sp with
          | Known t => inst (T := fun Σ => Term Σ ty_xlenbits) t ι = ty.SyncVal (rv_val (inst (T := fun Σ => Term Σ ty_xlenbits) t ι))
          | _ => True end)
      /\ data_ok ι (off + 4) ds
  | cons (DArr pub _ c _) ds =>
      inst (T := fun Σ => Term Σ ty_xlenbits) c ι = ty.SyncVal (rv_val (inst (T := fun Σ => Term Σ ty_xlenbits) c ι))
      /\ (off + 4 * N.of_nat (data_count ι c) <= maxAddr)%N
      /\ data_ok ι (off + 4 * N.of_nat (data_count ι c)) ds
  | cons (DBytes pub c _) ds =>
      inst (T := fun Σ => Term Σ ty_xlenbits) c ι = ty.SyncVal (rv_val (inst (T := fun Σ => Term Σ ty_xlenbits) c ι))
      /\ (off + N.of_nat (data_count ι c) <= maxAddr)%N
      /\ (off + 4 * N.of_nat (data_count ι (t_ceil4 c)) <= maxAddr)%N
      /\ data_ok ι (off + 4 * N.of_nat (data_count ι (t_ceil4 c))) ds
  | cons (DAt x) ds => inst (T := fun Σ => Term Σ ty_xlenbits) x ι = ty.SyncVal (@bv.of_N xlenbits off) /\ data_ok ι off ds
  | cons (DPtr x) ds =>
      inst (T := fun Σ => Term Σ ty_xlenbits) x ι = ty.SyncVal (rv_val (inst (T := fun Σ => Term Σ ty_xlenbits) x ι))
      /\ data_ok ι (bv.bin (rv_val (inst (T := fun Σ => Term Σ ty_xlenbits) x ι))) ds
  end.

(* no pointer: the layout is contiguous from its start *)
Fixpoint data_no_ptr {Σ} (ds : list (data_spec Σ)) : Prop :=
  match ds with
  | nil => True
  | cons (DPtr _) _ => False
  | cons _ ds => data_no_ptr ds
  end.

Lemma lookup_map_seq0 {A} (f : nat -> A) (n i : nat) : (i < n)%nat ->
  List.map f (List.seq 0 n) !! i = Some (f i).
Proof.
  intros H. change (List.map f (List.seq 0 n)) with (f <$> List.seq 0 n).
  rewrite list_lookup_fmap lookup_seq_lt; [reflexivity|exact H].
Qed.

(* HDataAddrs BY CONSTRUCTION, for a pointer-free layout *)
Lemma concretize_data_addrs {Σ} (ι : Valuation Σ) (ds : list (data_spec Σ)) :
  data_no_ptr ds ->
  forall off i s, concretize_data ι off ds !! i = Some s ->
  s.1 = (off + 4 * N.of_nat i)%N.
Proof.
  induction ds as [|d ds IH]; intros Hnp off i s Hi; [discriminate|].
  destruct d as [sp|pub dir c v|pub c v|x|x]; cbn [concretize_data data_no_ptr] in Hi, Hnp;
    [| | | |contradiction].
  all: specialize (IH Hnp).
  - destruct i as [|i]; cbn in Hi.
    + injection Hi as <-. cbn. lia.
    + rewrite (IH _ _ _ Hi). lia.
  - destruct (Nat.lt_ge_cases i (data_count ι c)) as [Hl|Hl].
    + rewrite lookup_app_l in Hi; [|rewrite length_map length_seq; exact Hl].
      rewrite lookup_map_seq0 in Hi; [|exact Hl]. injection Hi as <-. reflexivity.
    + rewrite lookup_app_r in Hi; [|rewrite length_map length_seq; exact Hl].
      rewrite length_map length_seq in Hi.
      rewrite (IH _ _ _ Hi). lia.
  - destruct (Nat.lt_ge_cases i (data_count ι (t_ceil4 c))) as [Hl|Hl].
    + rewrite lookup_app_l in Hi; [|rewrite length_map length_seq; exact Hl].
      rewrite lookup_map_seq0 in Hi; [|exact Hl]. injection Hi as <-. reflexivity.
    + rewrite lookup_app_r in Hi; [|rewrite length_map length_seq; exact Hl].
      rewrite length_map length_seq in Hi.
      rewrite (IH _ _ _ Hi). lia.
  - exact (IH _ _ _ Hi).
Qed.

(* ---- the whole-program generator form (PLAN-general-endtoend.md A3) ----- *)
(* Definitions only; the bridge gen_prog_noninterferent is in GenProg.v
   (heavy branch), so example contracts can use these from the light one. *)
(* the statement's register spec for one reg_spec_q at the valuation *)
Definition concretize_reg_q {Σ} (ι : Valuation Σ) (s : reg_spec_q Σ) : reg_spec :=
  let '(r, sp) := s in
  (r, val_spec_map (fun pv => match pv with
           | PQConst v => v
           | PQAt b bIn k => if bv.eqb (@bv.of_N xlenbits k) bv.zero then rv_val (env.lookup ι bIn)
                             else bv.add (rv_val (env.lookup ι bIn)) (bv.of_N k)
           end) sp).

(* a register naming a logic variable needs that variable public *)
Definition reg_q_sync {Σ} (ι : Valuation Σ) (s : reg_spec_q Σ) : Prop :=
  match s with
  | (_, Known (PQAt b bIn _)) => env.lookup ι bIn = SyncVal (rv_val (env.lookup ι bIn))
  | _ => True
  end.

(* The contract lives at R ▻▻ data_vctx data: the arrays' values are
   contract variables (so the post can name them), the rest is over R.
   regs and facts are over R ▻ "a" and weakened past the values. *)
Definition gen_prog_ζ {R : LCtx} (V : LCtx) : Sub R (R ▻▻ V ▻ "a"∷ty_xlenbits) :=
  subst (sub_cat_left V) sub_wk1.
Definition gen_prog_ν {R : LCtx} (V : LCtx) : Sub V (R ▻▻ V ▻ "a"∷ty_xlenbits) :=
  subst (sub_cat_right V) sub_wk1.

(* The `Subst Assertion` instance lives inside `Module Import asn` and is not
   found from here; unresolved, the definition below does not fail but makes
   coqc's instance search run for >10 min (2026-10-24).  As GenCompose. *)
#[local] Existing Instance asn.sub_assertion.

Definition gen_prog_contract {R : LCtx} (pb : string) (pIn : (pb∷ty_xlenbits ∈ R)%katamaran)
    (regs : list (reg_spec_q R)) (facts : Assertion (R ▻ "a"∷ty_xlenbits)) (doff : N)
    (data : list (data_spec R)) (instrs : list AST) (fuel : nat)
    (post : Assertion (R ▻▻ data_vctx data ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits))
    : @CFGVerifierContract (R ▻▻ data_vctx data) :=
  let V := data_vctx data in
  gen_seg_contract (subst (@term_var R pb _ pIn) (sub_cat_left V))
    (subst (@term_var R pb _ pIn) (gen_prog_ζ V))
    instrs (4 * N.of_nat (length instrs)) fuel []
    (asn.sep (subst (gen_regs_q regs) (sub_up1 (sub_cat_left V)))
       (asn.sep (subst facts (sub_up1 (sub_cat_left V)))
          (gen_data_at (gen_prog_ζ V) (subst (t_add (@term_var R pb _ pIn) (Z.of_N doff)) (gen_prog_ζ V))
             data (gen_prog_ν V)))) post.

