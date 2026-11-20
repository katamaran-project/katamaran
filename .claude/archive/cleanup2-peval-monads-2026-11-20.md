# PLAN-cleanup-2 D5/D4 archive (2026-11-20)

## D5: theories/Symbolic/PartialEvaluation.v, original proofs replaced by `bool_binop_sound`

```coq
    Lemma peval_and_sound (t1 t2 : Term Σ ty.bool) :
      peval_and t1 t2 ≡ term_binop bop.and t1 t2.
    Proof with lsolve.
      depelim t1.
      - depelim t2... apply peval_and_val_sound.
      - cbn. rewrite term_and_comm. apply peval_and_val_sound.
      - depelim t2... apply peval_and_val_sound.
      - depelim t2... apply peval_and_val_sound.
      - depelim t2... apply peval_and_val_sound.
    Qed.

    Lemma peval_or_sound (t1 t2 : Term Σ ty.bool) :
      peval_or t1 t2 ≡ term_binop bop.or t1 t2.
    Proof with lsolve.
      depelim t1.
      - depelim t2...
        apply peval_or_val_sound.
      - rewrite term_or_comm. apply peval_or_val_sound.
      - depelim t2... apply peval_or_val_sound.
      - depelim t2... apply peval_or_val_sound.
      - depelim t2... apply peval_or_val_sound.
    Qed.
```

`peval_plus_sound` / `peval_minus_sound` already shared `int_binop_close`; unchanged.

## D4 (partial): theories/Refinement/Monads.v, consume scheduler

Replaced by `#[local] Ltac assert_formula_weaken` at 5 sites (inside `{ … }`):

```coq
unfold CHeapSpec.assert_formula, CHeapSpec.lift_purespec, CPureSpec.assert_formula, CPureSpec.assert_pathcondition. cbn. tauto.
```

`refine_consume'`, chunk / chunk_angelic arms, replaced by `consume_chunk_arm`:

```coq
      - (* chunk *)
        unfold SHeapSpec.bind.
        iApply (@refine_heapspec_weaken _ _ _ RUnit _ (CHeapSpec.consume_chunk (inst c ι)) _
                  (fun u h1 => ctx_and cag /\ cΦ u h1) with "[] [Hag HΦ] Hh").
        { apply CHeapSpec.consume_chunk_and_l. }
        { iApply HeapSpec.refine_consume_chunk_angelic. rsolve. }
        iIntros (w1 θ1) "!> %u %su _ %h1 %sh1 Hh1". destruct u.
        iPoseProof (refine_four with "HΦ") as "HΦ".
        iApply (@refine_rescan _ _ _ _ (cΦ tt) with "[Hag] HΦ Hh1"). now iApply agrel_persist.
      - (* chunk_angelic *)
        unfold SHeapSpec.bind.
        iApply (@refine_heapspec_weaken _ _ _ RUnit _ (CHeapSpec.consume_chunk (inst c ι)) _
                  (fun u h1 => ctx_and cag /\ cΦ u h1) with "[] [Hag HΦ] Hh").
        { apply CHeapSpec.consume_chunk_and_l. }
        { iApply HeapSpec.refine_consume_chunk_angelic. rsolve. }
        iIntros (w1 θ1) "!> %u %su _ %h1 %sh1 Hh1". destruct u.
        iPoseProof (refine_four with "HΦ") as "HΦ".
        iApply (@refine_rescan _ _ _ _ (cΦ tt) with "[Hag] HΦ Hh1"). now iApply agrel_persist.
```

`refine_consume'`, or arm, the two symmetric copies, replaced by `consume_or_arm`:

```coq
        + iApply (refine_pins_first asn1 ι ζ _ _ _ _ (fun h => CHeapSpec.consume asn1 ι cΦ h)
                    with "Hι Hag [HΦ] Hh").
          iIntros (w1 θ1) "!> %cag1 %r Hag1 %h1 %sh1 Hh1".
          destruct r as [evs1 ag1]. cbn [RSat RAgOut snd].
          iPoseProof (refine_four with "HΦ") as "HΦ'".
          iApply (IHasn1 with "[] Hag1 HΦ' Hh1"). rsolve.
        + iApply (refine_pins_first asn2 ι ζ _ _ _ _ (fun h => CHeapSpec.consume asn2 ι cΦ h)
                    with "Hι Hag [HΦ] Hh").
          iIntros (w1 θ1) "!> %cag1 %r Hag1 %h1 %sh1 Hh1".
          destruct r as [evs1 ag1]. cbn [RSat RAgOut snd].
          iPoseProof (refine_four with "HΦ") as "HΦ'".
          iApply (IHasn2 with "[] Hag1 HΦ' Hh1"). rsolve.
```
