# clem_arrv_lockstep (removed 2026-11-16, PLAN-arrv-auto P4)

Removed: no user left after P3 (auto-open/close + suffix-form loops). Emiel "Full P4". Verbatim at be425609.

## Verifier.v:140-142 (constructor)
```coq
  | clem_arrv_count0 (w : nat) (s : Z) (t : string)
  (* arrv a1 n e1 v1 ∗ arrv a2 n e2 v2 ∗ a1=e1 ⊢ both ∗ ⌜a2 = e2⌝ *)
  | clem_arrv_lockstep (w : nat) (s : Z) (t1 t2 : string)
```

## Verifier.v:311-321 (clem_lemma arm)
```coq
  | clem_arrv_lockstep w s t1 t2 =>
      MkLemma [ctx]
        ["a1"∷ty_xlenbits; "n"∷ty_xlenbits; "e1"∷ty_xlenbits; "v1"∷clemv_ty w;
         "a2"∷ty_xlenbits; "e2"∷ty_xlenbits; "v2"∷clemv_ty w] [env]
        (asn.sep (clem_arrv w s t1 (term_var "a1") (term_var "n") (term_var "e1") (term_var "v1"))
           (asn.sep (clem_arrv w s t2 (term_var "a2") (term_var "n") (term_var "e2") (term_var "v2"))
              (asn.formula (formula_relop bop.eq (term_var "a1") (term_var "e1")))))
        (asn.sep (clem_arrv w s t1 (term_var "a1") (term_var "n") (term_var "e1") (term_var "v1"))
           (asn.sep (clem_arrv w s t2 (term_var "a2") (term_var "n") (term_var "e2") (term_var "v2"))
              (asn.formula (formula_relop bop.eq (term_var "a2") (term_var "e2")))))
  | clem_arrv_drop w s t =>
```

## SpecIris.v:815-825 (interp_arrv_lockstep)
```coq
    Lemma interp_arrv_lockstep `{sailGS2 Σ} (w : nat) (s : Z) (a1 n e1 a2 e2 : bv xlenbits) v1 v2 :
      a1 = e1 ->
      interp_arrv w s (SV a1) (SV n) (SV e1) v1 ∗ interp_arrv w s (SV a2) (SV n) (SV e2) v2
      ⊢@{iPropI Σ} ⌜a2 = e2⌝.
    Proof.
      intros Ha. rewrite !interp_arrv_SV; unfold interp_arrv_body. iIntros "[(%He1 & _) (%He2 & _)]". iPureIntro.
      subst e1 e2. assert (Hz : bv.mul (bv.of_Z s) n = bv.zero).
      { transitivity (bv.add (bv.add a1 (bv.mul (bv.of_Z s) n)) (bv.negate a1)); [ring|].
        rewrite -He1. ring. }
      rewrite Hz. symmetry. ring.
    Qed.
```

## SpecIris.v:969-980 (soundness)
```coq
    Lemma clem_arrv_lockstep_sound `{sailGS2 Σ} (w : nat) (s : Z) (t1 t2 : string) :
      ValidLemma (clem_lemma (clem_arrv_lockstep w s t1 t2)).
    Proof.
      intros ι. destruct_syminstance ι.
      destruct a1 as [a1 a1']; destruct n as [n n']; destruct e1 as [e1 e1'];
        destruct a2 as [a2 a2']; destruct e2 as [e2 e2'];
        cbn -[interp_arrv].
      iIntros "[H1 [H2 [%Heq _]]]". arrv_sync "H1". arrv_sync "H2". pdup.
      iAssert ⌜a2 = e2⌝%I as %He2.
      { iApply (interp_arrv_lockstep with "[$H1 $H2]"). exact Heq. }
      iFrame "H1 H2". iSplit; [|done]. iPureIntro. split; exact He2.
    Qed.
```
