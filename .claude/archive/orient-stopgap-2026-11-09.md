# Retired 2026-11-09: the "orient bitvector equations" STOPGAP and its lint

Retired because S2 now chooses the variable to eliminate itself (`pick_pref`, Solver.v, PLAN-bv-arith-solver O5): Outer's `x_state` compiles with the natural `n = u + cx` (commit 2f6ad925), and the lint only flagged harmless equations. Emiel: "delete the stopgap and all the associated bloat".

## From `.claude/skills/cfgver-contracts/SKILL.md` (lines 372-406)

### Orient bitvector equations: the EXISTENTIAL bare, never the parameter

**STOPGAP, until PLAN-rsa O5(a) lands** (`issue/solver-o5`, 2026-11-05): the
solver's isolation rule `try_isolate_inner` should pick the existential
itself; it fails only because its `secLeakT s` guard is checked before the
contract's later conjuncts make `s` public. Once O5(a) is merged, check
whether this rule and the `param_eliminated` lint can be retired.

A demonic `x = t` (a post produced at a block, a loop invariant assumed)
SUBSTITUTES its bare side. If that side is a context PARAMETER and `t` a
compound term over existentials (`n = u + cx`, `T = k + c`), the parameter
is replaced by a sum everywhere downstream, with two consequences seen on
montymul's outer body (PLAN-rsa 3c, 2026-11-05):

- a block whose context variable is fixed by an equation over that
  parameter (`T = L4 + R` at the mmq block) gets a sum where `assert_vareq`
  needs a variable, so R stays an unsolved evar;
- an existential's publicness reaches the caller only as `secLeak (k + c)`:
  the solver's `try_isolate` takes ONE equation hop, so `secLeak k` is not
  derived, even though framing should carry it.

Write it as `cx = n + (-1)·u` / `k = T + (-1)·c`: the existential is
substituted, the parameter stays a variable. **List** value equations are
the opposite case: `VY = rev yd ++ yr` SHOULD substitute the parameter, which
is what lets an array's value chain through consecutive blocks. Lint
(draft in `Example/Rsa/RsaMontymulOuter.v`, bound for `InvLint.v`):

```coq
Example foo_param_lint : param_eliminated foo_inv = [] := eq_refl.
```

The solver could do this itself (orient a var-eq toward the existential, or
close `secLeak` over a chain of equations). That is a planned item in
PLAN-rsa.md, so until it lands the orientation is the contract author's job.


## From `case_study/RiscvPmp/CFGVer/Example/Rsa/RsaMontymulOuter.v` (lines 356-412)

```coq
(* ---- lint 2 (DRAFT, 2026-11-05; move to Example/InvLint.v at the next
   rebuild of its users): a BITVECTOR equation must not eliminate a
   parameter.  `n = u + cx` with n a context variable and u, cx existentials
   makes the solver substitute n := u + cx; every later equation over n then
   has a sum where a variable was, so a block context variable fixed by such
   an equation (mmq's R, by `T = L4 + R`) is never solved, and an
   existential's publicness reaches the caller only as `secLeak (u + cx)`,
   which the solver does not isolate.  Orient it with the existential bare:
   `cx = n - u`.  Flagged: a bare non-existential side whose other side is
   COMPOUND and mentions an existential (var = var is harmless either way).
   LIST equations are exempt: there substituting the parameter (`VY = rev yd
   ++ yr`) is what lets the value chain through blocks. *)
Fixpoint term_vars {Σ σ} (t : Term Σ σ) : list LVar :=
  match t with
  | term_var x => [x]
  | term_binop _ t1 t2 => term_vars t1 ++ term_vars t2
  | term_unop _ t1 => term_vars t1
  | _ => []
  end.

Definition elim_side {Σ σ} (ex : list LVar) (t1 t2 : Term Σ σ) : list LVar :=
  match t1, t2 with
  | term_var _, term_var _ => []
  | term_var x, _ =>
      if existsb (String.eqb x) ex then []
      else if existsb (fun y => existsb (String.eqb y) ex) (term_vars t2) then [x] else []
  | _, _ => []
  end.

Definition ty_is_bv (σ : Ty) : bool := match σ with ty.bvec _ => true | _ => false end.

Fixpoint asn_param_elim {Σ} (ex : list LVar) (a : Assertion Σ) : list LVar :=
  match a with
  | asn.formula (@formula_propeq _ σ t1 t2) =>
      if ty_is_bv σ then List.app (elim_side ex t1 t2) (elim_side ex t2 t1) else []
  | asn.sep a1 a2 | asn.or a1 a2 => List.app (asn_param_elim ex a1) (asn_param_elim ex a2)
  | asn.exist _ _ a' => asn_param_elim ex a'
  | _ => []
  end.

Definition param_eliminated {Σ} (a : Assertion Σ) : list LVar :=
  asn_param_elim (asn_exists a) a.

(* a DIAGNOSTIC, not a check (Emiel 2026-11-09): a syntactic `param = …`
   is harmless now that S2 picks the variable to eliminate (pick_pref), so
   the lint only reports which equations COULD eliminate a parameter *)
Compute
  ( param_eliminated mmq_inv, param_eliminated mmq_post
  , param_eliminated mmt_inv, param_eliminated mmt_post
  , param_eliminated mmb_pre, param_eliminated mmb_post ).

(* negative control: the pre-2026-11-05 orientations are flagged *)
Example mm_param_lint_neg :
  param_eliminated (Σ := ["n"∷ty_xlenbits])
    (asn.exist "u" ty_xlenbits (asn.exist "cx" ty_xlenbits
       (asn.formula (formula_propeq (term_var "n")
          (term_binop bop.bvadd (term_var "u") (term_var "cx")))))) = ["n"] := eq_refl.
```
