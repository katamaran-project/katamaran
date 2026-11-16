(* Regression tests for the linear-difference solver rules S1 (decide) and
   S2 (isolate the innermost unit variable), PLAN-bv-arith-solver O2, and
   the interval rule S3 (decide from wco ranges), O3.

   Each row runs the real solver entry point `simplify_formula` on one
   formula in a small world and checks the OUTCOME CLASS by `vm_compute`:
   refuted (the path is dead), valid (the formula is dropped), or open (it
   survives, possibly rewritten).  Rows come from the plan's O0 table.

   The NEGATIVE rows are soundness controls: each one is a satisfiable or
   non-entailed formula, and must come out `Open`.  If one turns into
   `Refuted` or `Valid`, a rule decides something it must not -- read that as
   a soundness alarm, never fix it by editing the expected value. *)
From Katamaran Require Import RiscvPmp.CFGVer.Example.Prelude.
Import GenericSolver DList.

Local Notation "a ⊕ b" := (term_binop bop.bvadd a b) (at level 50, left associativity).
Local Notation "a ⊗ b" := (term_binop bop.bvmul a b) (at level 40, left associativity).

(* five public bv variables; [ctx.in_at] counts from the END, so k is 0
   (innermost) and q is 4 *)
Definition ΣT : LCtx :=
  [ctx] ▻ "q"∷ty_xlenbits ▻ "x"∷ty_xlenbits ▻ "c"∷ty_xlenbits ▻ "T"∷ty_xlenbits ▻ "k"∷ty_xlenbits.
Definition tz (z : Z) : Term ΣT ty_xlenbits := term_val ty_xlenbits (bv.of_Z z).
Definition vq : Term ΣT ty_xlenbits := term_var "q".
Definition vx : Term ΣT ty_xlenbits := term_var "x".
Definition vc : Term ΣT ty_xlenbits := term_var "c".
Definition vT : Term ΣT ty_xlenbits := term_var "T".
Definition vk : Term ΣT ty_xlenbits := term_var "k".

Definition wT (C : PathCondition ΣT) : World := {| wctx := ΣT; wco := C |}.

Inductive outcome := Refuted | Valid | Open.
Definition classify {w : World} (d : DList w) : outcome :=
  match DList.run d with
  | None => Refuted
  | Some ctx.nil => Valid
  | Some _ => Open
  end.
(* the variable an S2 rewrite puts on the left: `Some (in_at x)` for a single
   surviving `x = _` *)
Definition iso_lhs {w : World} (d : DList w) : option nat :=
  match DList.run d with
  | Some (ctx.snoc ctx.nil (@formula_propeq _ σ a _)) => term_var_at a
  | _ => None
  end.

Definition sf (C : PathCondition ΣT) (f : Formula ΣT) : DList (wT C) :=
  simplify_formula (w := wT C) f.
Definition peq (a b : Term ΣT ty_xlenbits) : Formula ΣT := formula_propeq a b.
Definition req (a b : Term ΣT ty_xlenbits) : Formula ΣT := formula_relop bop.eq a b.
Definition rneq (a b : Term ΣT ty_xlenbits) : Formula ΣT := formula_relop bop.neq a b.

Definition CD0 : PathCondition ΣT := [ctx] ▻ formula_relop bop.neq vc (tz 0).

(* ---- S1: decide ---- *)
Definition s1_tests :=
  ( classify (sf [ctx] (peq vq (tz 0x180 ⊕ vq)))     (* mmq exit pc, propeq : Refuted *)
  , classify (sf [ctx] (req vq (tz 0x180 ⊕ vq)))     (* same, relop eq      : Refuted *)
  , classify (sf [ctx] (rneq (vx ⊕ tz 4) vx))        (* x + 4 <> x          : Valid *)
  , classify (sf [ctx] (peq (vx ⊕ tz 4) (tz 4 ⊕ vx))) (* commuted           : Valid *)
  , classify (sf [ctx] (req (tz 2 ⊗ vx ⊕ tz 3) (vx ⊕ vx ⊕ tz 3))) (* 2x+3 = x+x+3 : Valid *)
  , classify (sf [ctx] (rneq (vc ⊕ tz (-1) ⊗ vc ⊕ vx) (vx ⊕ tz 5))) (* c-c+x <> x+5 : Valid *)
  ).
Lemma s1_tests_ok : s1_tests = (Refuted, Refuted, Valid, Valid, Valid, Valid).
Proof. vm_compute. reflexivity. Qed.

(* ---- S1 negative controls: must stay Open ---- *)
Definition s1_neg :=
  ( classify (sf CD0 (peq (vT ⊕ vc) (tz 1 ⊕ vT)))    (* D0, only c <> 0 known *)
  , classify (sf CD0 (req (vT ⊕ vc) (tz 1 ⊕ vT)))    (* D0 as a relop *)
  , classify (sf [ctx] (rneq (vT ⊕ vc) (tz 1 ⊕ vT))) (* D0 neq: not entailed either *)
  , classify (sf [ctx] (peq (tz 2 ⊗ vk) (tz 4 ⊗ vx))) (* no unit coefficient *)
  , classify (sf [ctx] (req vk (vk ⊗ vx ⊕ tz 1)))    (* k inside another atom *)
  ).
Lemma s1_neg_ok : s1_neg = (Open, Open, Open, Open, Open).
Proof. vm_compute. reflexivity. Qed.

(* ---- S2: isolate the innermost unit variable, either orientation ---- *)
Definition s2_tests :=
  ( iso_lhs (sf [ctx] (peq vk (vT ⊕ tz (-1) ⊗ vc)))  (* mmq k = T - c   : k (0) *)
  , iso_lhs (sf [ctx] (peq (vT ⊕ tz (-1) ⊗ vc) vk))  (* reversed        : k (0) *)
  , iso_lhs (sf [ctx] (peq vx (vk ⊕ tz 4)))          (* x = k + 4       : k (0) *)
  , iso_lhs (sf [ctx] (peq (tz 2 ⊗ vk) vT))          (* k non-unit      : T (1) *)
  , iso_lhs (sf CD0 (peq (vT ⊕ vc) (tz 1 ⊕ vT)))      (* D0: c = 1       : c (2) *)
  ).
Lemma s2_tests_ok : s2_tests = (Some 0, Some 0, Some 0, Some 1, Some 2).
Proof. vm_compute. reflexivity. Qed.

(* ---- S2 choice: only a variable with NO publicness fact (PLAN-rsa O5) ----
   With k and c known public, `T = k + c` must eliminate T, not the innermost
   k: eliminating a public variable leaves the bare one unsplit by the
   closer's rv_leaf and turns bounds into wrap-around differences (mmq
   361 s -> >750 s).  If every candidate is public S2 falls back to the
   innermost one (2026-11-09, O6: declining left RsaMontymulOuter's mmq-block
   entry `n = L4 + R`, R angelic and already public, unsolved).  ALSO a
   candidate whose rest is a constant: `c = 1` is a pin, not an elimination
   in terms of other variables, so a public c is taken (RsaCcopy's loop
   exit; declining it cost valid_ccl_loop 7.5 s -> 19.2 s).  The [ctx]
   rows are the same equations with no facts: innermost, as before. *)
Definition Ckc : PathCondition ΣT := [ctx] ▻ formula_secLeak vk ▻ formula_secLeak vc.
Definition Call : PathCondition ΣT := Ckc ▻ formula_secLeak vT.
Definition s2_pref_tests :=
  ( iso_lhs (sf Ckc (peq vT (vk ⊕ vc)))             (* k, c public     : T (1) *)
  , iso_lhs (sf [ctx] (peq vT (vk ⊕ vc)))           (* no facts        : k (0) *)
  , iso_lhs (sf Ckc (peq (vx ⊕ vq) (vk ⊕ vc)))      (* x, q non-public : x (3) *)
  , option_map (fun '(a, _) => term_var_at a)
      (lin_iso (fun _ => true) vT (vk ⊕ vc))        (* all public, raw : k (0) *)
  , iso_lhs (sf Call (peq (vk ⊕ vc) (vT ⊕ tz 1)))    (* all public, sf  : k (0) *)
  , option_map (fun '(a, _) => term_var_at a)
      (lin_iso (fun _ => true) (vc ⊕ tz 4) (tz 5))   (* public, rest constant : c (2) *)
  , iso_lhs (sf Ckc (peq (tz 5 ⊕ tz (-1) ⊗ vc ⊕ vk) (tz 4 ⊕ vk)))
                                                     (* RsaCcopy exit, k cancels : c (2) *)
  ).
Lemma s2_pref_tests_ok :
  s2_pref_tests = (Some 1, Some 0, Some 3, Some (Some 0), Some 0, Some (Some 2), Some 2).
Proof. vm_compute. reflexivity. Qed.

(* ---- S2 over a SUBTRACTION: the variable to isolate sits under a bvsub ----
   canon_term prints a negative coefficient as `bvsub`, so the difference of
   `q = T + (k - x)` comes back as a chain like `q -ᵇ T -ᵇ k +ᵇ x`.  Before
   lin_view read QSub/QNeg it took `q -ᵇ T -ᵇ k` as ONE atom, so k was hidden
   and S2 isolated x instead.  That is the RsaCcopy loop-back incident (an
   existential under a bvsub, a universal isolated instead).  The rows are
   checked on the raw lin_iso, so no fallback rule can mask a regression.
   The emitted right-hand side must also be FREE of bvsub/negate, because the
   closers (bv_lin) cannot read them. *)
Local Notation "a ⊖ b" := (term_binop bop.bvsub a b) (at level 50, left associativity).
Fixpoint sub_free (f : nat) (t : Term ΣT ty_xlenbits) : bool :=
  match f with
  | O => true
  | S f => match q_view t with
           | QSub _ _ | QNeg _ => false
           | QAdd a b | QMul a b => sub_free f a && sub_free f b
           | QShl a _ => sub_free f a
           | _ => true
           end
  end.
Definition iso_raw (t1 t2 : Term ΣT ty_xlenbits) : option (option nat * bool) :=
  option_map (fun '(a, b) => (term_var_at a, sub_free 64 b)) (lin_iso (fun _ => false) t1 t2).
Definition s2_sub_tests :=
  ( iso_raw vq (vT ⊕ (vk ⊖ vx))                     (* k only under a bvsub : k (0) *)
  , iso_raw (vx ⊖ vk) (vT ⊖ vc)                     (* both sides bvsub      : k (0) *)
  , iso_raw (tz 0 ⊖ vk) vq                          (* k under a negation    : k (0) *)
  , iso_lhs (sf [ctx] (peq vq (vT ⊕ (vk ⊖ vx))))    (* via simplify_formula  : k (0) *)
  ).
Lemma s2_sub_tests_ok :
  s2_sub_tests = (Some (Some 0, true), Some (Some 0, true), Some (Some 0, true), Some 0).
Proof. vm_compute. reflexivity. Qed.

(* ---- S3: decide by unsigned intervals seeded from the path condition ----
   PLAN-bv-arith-solver O3.  The raw deciders first (rng_eqb / rng_ultb /
   rng_uleb take the path condition explicitly), then the same verdicts
   through simplify_formula, which reaches S3 via try_lin_cancel /
   try_lin_propeq (eq/neq/propeq) and simplify_relop's bvule/bvult arms.
   The `None`/`Open` rows are controls: D0 (only c <> 0 known, so T + c = 1 + T
   is satisfiable) and a WRAP (k + 4c over k <u 2049 with c unbounded may hit
   0 mod 2^32, so the interval must not decide it). *)
Definition Cdead : PathCondition ΣT :=
  [ctx] ▻ formula_relop bop.neq vk (tz 0) ▻ formula_relop bop.bvult vk (tz 2049).
Definition shl2 (t : Term ΣT ty_xlenbits) : Term ΣT ty_xlenbits := term_binop bop.shiftl t (tz 2).
Definition Cgate : PathCondition ΣT :=
  [ctx] ▻ formula_relop bop.bvule (tz 1) vk ▻ formula_relop bop.bvult vk (tz (2^30))
        ▻ formula_relop bop.bvult vc (tz (2^28)).
Definition Cx : PathCondition ΣT := [ctx] ▻ formula_relop bop.bvult vx (tz 10).
Definition rult (a b : Term ΣT ty_xlenbits) : Formula ΣT := formula_relop bop.bvult a b.
Definition rule (a b : Term ΣT ty_xlenbits) : Formula ΣT := formula_relop bop.bvule a b.

Definition s3_raw :=
  ( rng_eqb Cdead vx (shl2 vk ⊕ vx)          (* P0 dead beq      : Some false *)
  , rng_ultb Cdead (tz 63 ⊕ vk) (tz 64)      (* P0 dead bltu     : Some false *)
  , rng_eqb Cgate (vk ⊕ tz 4 ⊗ vc) (tz 0)    (* RsaCcopyGate     : Some false *)
  , rng_eqb CD0 (vT ⊕ vc) (tz 1 ⊕ vT)        (* D0 control       : None *)
  , rng_eqb Cdead (vk ⊕ tz 4 ⊗ vc) (tz 0)    (* wrap control     : None *)
  , (rng_eqb Cx vx (tz 5), rng_ultb Cx vx (tz 10), rng_ultb Cx vx (tz 5),
     rng_uleb Cx vx (tz 9), rng_uleb Cx (tz 10) vx, rng_eqb Cx vx (tz 12)) ).
Lemma s3_raw_ok : s3_raw =
  (Some false, Some false, Some false, None, None,
   (None, Some true, None, Some true, Some false, Some false)).
Proof. vm_compute. reflexivity. Qed.

Definition s3_tests :=
  ( classify (sf Cdead (peq vx (shl2 vk ⊕ vx)))       (* propeq, dead     : Refuted *)
  , classify (sf Cdead (req vx (shl2 vk ⊕ vx)))       (* relop eq, dead   : Refuted *)
  , classify (sf Cdead (rult (tz 63 ⊕ vk) (tz 64)))   (* bvult arm        : Refuted *)
  , classify (sf Cgate (req (vk ⊕ tz 4 ⊗ vc) (tz 0))) (* RsaCcopyGate     : Refuted *)
  , classify (sf Cx (rult vx (tz 10)))                (* bvult entailed   : Valid *)
  , classify (sf Cx (rule vx (tz 9)))                 (* bvule entailed   : Valid *)
  , classify (sf Cx (rule (tz 10) vx))                (* bvule refuted    : Refuted *)
  , classify (sf Cx (rneq vx (tz 12)))                (* neq entailed     : Valid *)
  ).
Lemma s3_tests_ok :
  s3_tests = (Refuted, Refuted, Refuted, Refuted, Valid, Valid, Refuted, Valid).
Proof. vm_compute. reflexivity. Qed.

(* ---- S3 negative controls: must stay Open ---- *)
Definition s3_neg :=
  ( classify (sf Cdead (req (vk ⊕ tz 4 ⊗ vc) (tz 0))) (* wrap: c unbounded *)
  , classify (sf Cx (rult vx (tz 5)))                 (* x <u 10 says nothing about 5 *)
  , classify (sf Cx (rule (tz 3) vx))                 (* nor about 3 <=u x *)
  ).
Lemma s3_neg_ok : s3_neg = (Open, Open, Open).
Proof. vm_compute. reflexivity. Qed.

(* ---- S3 M1-M4: seeds on linear forms (PLAN-bv-arith-solver REVISION
   2026-11-12) ----
   The RsaCcopy suffix-loop shape: X := q - T (the offset), with
     c <> 0,  4 <=u X,  X <u c + q - T,  c <u 0x80000005
   (CM0) and, in CM, also 1 + q <> c + q (so c <> 1).
   M1: a fact on a FORM (c + q, q - T) seeds that form, matched up to an
       offset (1 + q vs c + q is c <> 1) or a sign (-c).
   M2: c <> 0 and c <> 1 trim c's interval to [2, ..].
   M3: X <u c + q - T bounds X by the other side's upper bound (m - 1).
   M4: from X <u c + q - T, 1 + X <u c + q - T holds exactly when no wrap
       occurs (both sides inside [0, m)). *)
Definition vX : Term ΣT ty_xlenbits := vq ⊖ vT.
Definition CM0 : PathCondition ΣT :=
  [ctx] ▻ formula_relop bop.neq vc (tz 0) ▻ rule (tz 4) vX ▻ rult vX (vc ⊕ vq ⊖ vT)
        ▻ rult vc (tz 0x80000005).
Definition CM : PathCondition ΣT := CM0 ▻ formula_relop bop.neq (tz 1 ⊕ vq) (vc ⊕ vq).
(* WRAP: no lower bound on X, so 1 + X may wrap to 0 *)
Definition CMW : PathCondition ΣT :=
  [ctx] ▻ rult vX (vc ⊕ vq ⊖ vT) ▻ rule vX (tz 0xffffffff).

Definition s3m_pos :=
  ( rng_eqb CM (tz 0xffffffff ⊕ vc) (tz 0)         (* M1 offset: c <> 1  : Some false *)
  , rng_uleb CM (tz 4) (tz 1 ⊕ vX)                 (* M3 no wrap         : Some true *)
  , rng_ultb CM (tz 1 ⊕ vX) (vc ⊕ vq ⊖ vT)         (* M4                 : Some true *)
  , rng_eqb CM (tz 1 ⊕ vT) (vc ⊕ vT)               (* M1 offset          : Some false *)
  , rng_eqb CM (tz 2 ⊕ vT) (tz 1 ⊕ (vc ⊕ vT))      (* M1 offset          : Some false *)
  , rng_ultb CM (tz 4) (tz 3 ⊕ vc)                 (* M2 c >= 2          : Some true *)
  ).
Lemma s3m_pos_ok : s3m_pos =
  (Some false, Some true, Some true, Some false, Some false, Some true).
Proof. vm_compute. reflexivity. Qed.

(* controls: without c <> 1 (D0), and without a lower bound on X (WRAP) *)
Definition s3m_d0 :=
  ( rng_eqb CM0 (tz 1 ⊕ vT) (vc ⊕ vT)
  , rng_ultb CM0 (tz 1 ⊕ vX) (vc ⊕ vq ⊖ vT)
  , rng_eqb CM0 (tz 0xffffffff ⊕ vc) (tz 0) ).
Lemma s3m_d0_ok : s3m_d0 = (None, None, None).
Proof. vm_compute. reflexivity. Qed.
Definition s3m_wrap :=
  ( rng_uleb CMW (tz 4) (tz 1 ⊕ vX)
  , rng_eqb CMW (tz 1 ⊕ vX) (tz 0)                 (* X <=u m - 2 by M3  : Some false *)
  , rng_ultb CMW (tz 2 ⊕ vX) (vc ⊕ vq ⊖ vT) ).
Lemma s3m_wrap_ok : s3m_wrap = (None, Some false, None).
Proof. vm_compute. reflexivity. Qed.
(* SIGN: c in [2, 0x80000004], so -c in [m - 0x80000004, m - 2] *)
Definition s3m_sign :=
  ( rng_ultb CM (tz 0 ⊖ vc) (tz 0x7ffffffc)
  , rng_ultb CM (tz 0 ⊖ vc) (tz 0x7ffffffd)
  , rng_uleb CM (tz 0 ⊖ vc) (tz 0xfffffffe)
  , rng_ultb CM (tz 3 ⊕ vc) (tz 4)
  , rng_ultb CM (vc ⊕ vq ⊖ vT) (tz 1 ⊕ vX) ).
Lemma s3m_sign_ok : s3m_sign = (Some false, None, Some true, Some false, None).
Proof. vm_compute. reflexivity. Qed.
(* the same verdicts through simplify_formula *)
Definition s3m_tests :=
  ( classify (sf CM (rult (tz 1 ⊕ vX) (vc ⊕ vq ⊖ vT)))   (* M4         : Valid *)
  , classify (sf CM (req (tz 0xffffffff ⊕ vc) (tz 0)))    (* M1         : Refuted *)
  , classify (sf CM0 (rult (tz 1 ⊕ vX) (vc ⊕ vq ⊖ vT)))  (* D0 control : Open *)
  ).
Lemma s3m_tests_ok : s3m_tests = (Valid, Refuted, Open).
Proof. vm_compute. reflexivity. Qed.
