(* ZZ probe (PLAN-consume-scheduler Phase 2): the secLeak hoist on D0.
   (1) the real d0Rec (sentinel);
   (2) the pre with `secLeakvar c ∗ secLeakvar k` written AFTER `N = k + c`,
       NOT canonicalised: the hoist should make it close;
   (3) the same with the secLeaks inside `asn.or (…) false`, which the hoist
       does not cross: the old order, expected to fail (the old Phase 2
       failure), to inspect the leaf rv_leaf cannot close. *)
From Katamaran Require Import RiscvPmp.CFGVer.Example.Prelude.
From Katamaran Require Import RiscvPmp.CFGVer.GenSegment.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamLoopD.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamClose.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamLoopD0.

Definition d0_inv_late (pubs : Assertion (d0Ctx ▻ "a"∷ty_xlenbits ▻ "c"∷ty_xlenbits ▻ "k"∷ty_xlenbits)
  -> Assertion (d0Ctx ▻ "a"∷ty_xlenbits ▻ "c"∷ty_xlenbits ▻ "k"∷ty_xlenbits))
  : Assertion (d0Ctx ▻ "a"∷ty_xlenbits) :=
  ( T0 ↦ᵣ term_var "t0" ∗ secLeakvar "t0"
    ∗ asn.exist "c" ty_xlenbits (asn.exist "k" ty_xlenbits (
      asn_arr_angelic 4 (-4) "vx" (d0_at (term_var "t0") (term_var "c") (-4)) (term_var "c")
        (t_off (term_var "t0") (-4))
    ∗ T1 ↦ᵣ d0_at (term_var "t0") (term_var "c") 0
    ∗ asn.exist "v2" ty_xlenbits (T2 ↦ᵣ term_var "v2")
    ∗ asn.exist "v3" ty_xlenbits (T3 ↦ᵣ term_var "v3")
    ∗ asn.exist "w" ty_xlenbits
        (asn.chunk_angelic (chunk_user (ptstomem bytes_per_word)
           [d0_at (term_var "t0") (term_var "c") 0; term_var "w"]))
    ∗ asn_in_range (d0_at (term_var "t0") (term_var "c") 0)
    ∗ asn_arr_angelic 4 4 "Dx" (d0_at (term_var "t0") (term_var "c") 4) (term_var "k") (term_var "T")
    ∗ asn.formula (formula_relop bop.neq (term_var "c") (term_val ty_xlenbits bv.zero))
    ∗ asn.formula (formula_relop bop.bvult (term_var "c")
        (term_val ty_xlenbits (bv.of_N 0x40000000)))
    ∗ asn.formula (formula_propeq (term_var "N")
        (term_binop bop.bvadd (term_var "k") (term_var "c")))
    (* LATE: after the equation *)
    ∗ pubs (secLeakvar "c" ∗ secLeakvar "k") )) )%asn.

(* gen_seg_contract_at's pre and post WITHOUT asn_canon *)
Definition d0RecRaw pubs : @CFGVerifierContract d0Ctx :=
  let c := d0Rec in
  MkCFGVerifierContract (cfg_placement c) (cfg_exit c)
    ( asn_pc_eq (ss_base_a d0Spec)
      ∗ gen_base_bound (ss_base_a d0Spec) (4 * N.of_nat (length d0_instrs))
      ∗ d0_inv_late pubs
      ∗ gen_regs_at (ss_base_a d0Spec) [] )%asn
    (cfg_instrs c) (cfg_fuel c)
    (d0_post ∗ minimal_pre)%asn.

Lemma zz_d0_canon : cfg_vc_loop (selfBlk d0Rec) d0_annot.
Proof. Time solve_mb_vc. Qed.

Lemma zz_d0_late : cfg_vc_loop (selfBlk (d0RecRaw (fun a => a))) d0_annot.
Proof. Time solve_mb_vc. Qed.

Lemma zz_d0_late_or :
  cfg_vc_loop (selfBlk (d0RecRaw (fun a => asn.or a (asn.formula formula_false)))) d0_annot.
Proof. Fail Time solve_mb_vc. Abort.
