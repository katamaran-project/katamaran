(* ========================================================================= *)
(* Example/InvLint.v -- DRAFT (2026-11-05): a mechanical check that every     *)
(* existential of an invariant / post can be FOUND by the VC's matching.      *)
(*                                                                            *)
(* At a loop's back edge (and at a segment's exit) the VC consumes the        *)
(* invariant angelically: each `asn.exist x` becomes an evar, and the only    *)
(* things that instantiate one are                                           *)
(*   - matching a chunk (register value, an arrv's base/count/end/value)      *)
(*     whose argument is x ITSELF, and                                        *)
(*   - an asserted equation `x = t` (solve_evars / mb_eq_evar).               *)
(* An x that occurs only under an operator (4*x + R, e - 4*x, ...) is never   *)
(* instantiated: every leaf mentioning it fails, after the closers have all   *)
(* been tried.  Found on montymul's 4-unrolled loop, whose invariant counted  *)
(* trips j with 4j + R limbs to go: killed at 11 GB, and it would have failed *)
(* anyway.  The rule: every existential occurs BARE where the matcher looks;  *)
(* everything else is stated in terms of those.                               *)
(*                                                                            *)
(* `unbare_exists a` lists the existentials of `a` that never do.  Usage,     *)
(* next to the contract:                                                      *)
(*     Example foo_inv_lint : unbare_exists foo_inv = [] := eq_refl.          *)
(* Necessary, not sufficient: a bare occurrence in a chunk the heap never     *)
(* matches does not help.  By NAME (string), so it assumes the invariant's    *)
(* existentials are not shadowed; pattern_match is not looked into.          *)
(* ========================================================================= *)
From Katamaran Require Import RiscvPmp.CFGVer.Example.Prelude.

Definition term_bare {Σ σ} (t : Term Σ σ) : list LVar :=
  match t with term_var x => [x] | _ => [] end.

Fixpoint env_bare {Σ Δ} (ts : Env (Term Σ) Δ) : list LVar :=
  match ts with
  | env.nil => []
  | env.snoc ts' _ t => term_bare t ++ env_bare ts'
  end.

Fixpoint chunk_bare {Σ} (c : Chunk Σ) : list LVar :=
  match c with
  | chunk_user _ ts => env_bare ts
  | chunk_ptsreg _ t => term_bare t
  | chunk_conj c1 c2 | chunk_wand c1 c2 => chunk_bare c1 ++ chunk_bare c2
  end.

(* an asserted equation with a bare side defines that variable *)
Definition formula_bare {Σ} (f : Formula Σ) : list LVar :=
  match f with formula_propeq t1 t2 => term_bare t1 ++ term_bare t2 | _ => [] end.

Fixpoint asn_bare {Σ} (a : Assertion Σ) : list LVar :=
  match a with
  | asn.formula f => formula_bare f
  | asn.chunk c | asn.chunk_angelic c => chunk_bare c
  | asn.sep a1 a2 | asn.or a1 a2 => asn_bare a1 ++ asn_bare a2
  | asn.exist _ _ a' => asn_bare a'
  | _ => []
  end.

Fixpoint asn_exists {Σ} (a : Assertion Σ) : list LVar :=
  match a with
  | asn.sep a1 a2 | asn.or a1 a2 => asn_exists a1 ++ asn_exists a2
  | asn.exist x _ a' => x :: asn_exists a'
  | _ => []
  end.

Definition unbare_exists {Σ} (a : Assertion Σ) : list LVar :=
  let b := asn_bare a in
  List.filter (fun x => negb (existsb (String.eqb x) b)) (asn_exists a).
