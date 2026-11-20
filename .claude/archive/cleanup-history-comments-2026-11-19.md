# History comments moved out of the CFGVer framework files (2026-11-19)

PLAN-cleanup Phase 3, Emiel's decision 1 (fold in Phase 2 step 2). Verbatim,
line ranges at commit `9f35d3fa`. Kept in place: comments that explain the
current code. Small in-place edits (not blocks) are listed at the end.

## `Verifier.v` 1624-1642: sexec_cfg_addr comment: the 2026-09-07 replacement of the angelic exit and measurements of the old form

```coq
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
```

## `VerifierRel.v` 230-240: "used to live here" note for the deleted cexec_ghosts_pure

```coq
    (* cexec_ghosts_pure USED TO LIVE HERE and is DELETED, on purpose.  It
       said `cexec_ghosts gs = pure tt` — true only while every ghost was
       concretely the identity, which the real call_lemma above ends.  Its one
       user, sound_exec_cfg_addr_myWP2 (Adequacy.v), absorbed the two ghost
       binds by rewriting with it; that is now done by sound_cexec_ghosts
       there, an induction over the ghost list resting on call_lemma_sound
       (MicroSail/ShallowSoundness.v) and lemSemCFGVerif (SpecIris.v).  This is
       the Phase 4 soundness obligation PLAN-annotinstr.md said would land
       here, and it lands there instead — the shallow layer has no access to
       the Iris instance, so the obligation cannot be discharged in this
       section at all. *)
```

## `SpecIris.v` 193-213: commented-out mmio_write_sound

```coq
  (* Lemma mmio_write_sound `{!sailGS Σ} `(H: restrict_bytes bytes) : *)
  (*   TValidContractForeign (@RiscvPmpCFGVerifSpec.sep_contract_mmio_write _ H) (mmio_write H). *)
  (* Proof. *)
  (*   intros Γ es δ ι Heq. destruct_syminstance ι. cbn in *. *)
  (*   iIntros "([%Hmmio _] & #Hinv & [-> ->])". iApply semTWP_foreign. *)
  (*   iIntros (? ?) "[Hregs [% (Hmem & %Hmap & Htr)]]". *)
  (*   iInv "Hinv" as (t) " [>Htrf >%Hpred]" "Hclose". *)
  (*   iDestruct (trace.trace_full_frag_eq with "Htr Htrf") as "%Heqt". subst t. *)
  (*   iMod (trace.trace_update _ _ (cons _ _) with "[$Htr $Htrf]") as "[Htr Htrf]". *)
  (*   iMod ("Hclose" with "[Htrf]") as "_". *)
  (*   {(* Instantiate evars *) *)
  (*     iExists _; iFrame. iPureIntro. *)
  (*     apply mmio_pred_cons; [|eauto]. *)
  (*     constructor. } *)
  (*   iMod (fupd_mask_subseteq empty) as "Hclose"; auto. iModIntro. *)
  (*   iIntros (res ? ? Hf). rewrite Heq in Hf. cbn in Hf. inversion Hf; subst. *)
  (*   iMod "Hclose" as "_". rewrite semTWP_val. *)
  (*   destruct bytes; first contradiction. *)
  (*   unfold mem_inv, fun_write_mmio; cbn. *)
  (*   now iFrame "Hregs Hmem Htr". *)
  (* Qed. *)
```

## `SpecIris.v` 239-270: commented-out within_mmio_sound

```coq
  (* Lemma within_mmio_sound `{!sailGS Σ} `(H: restrict_bytes bytes): *)
  (*   TValidContractForeign (RiscvPmpCFGVerifSpec.sep_contract_within_mmio H) (RiscvPmpProgram.within_mmio H). *)
  (* Proof. *)
  (*   intros Γ es δ ι Heq. destruct_syminstance ι. cbn in *. *)
  (*   iIntros "Hpre". iApply semTWP_foreign. *)
  (*   iIntros (? ?) "(Hregs & Hmem)". *)
  (*   iMod (fupd_mask_subseteq empty) as "Hclose"; auto. iModIntro. *)
  (*   iIntros (? ? ? Hf). rewrite Heq in Hf. cbn in Hf. inversion Hf; subst. *)
  (*   rewrite semTWP_val. iMod "Hclose" as "_". iFrame "Hregs Hmem". *)
  (*   repeat iModIntro. *)
  (*   rewrite /fun_within_mmio bool_decide_and. *)
  (*   destruct inv; cbn; iDestruct "Hpre" as "([%Hlft _] & [%Hrght _])". *)
  (*   - iPureIntro; repeat split; auto. *)
  (*     rewrite -bool_decide_and bool_decide_true //. *)
  (*     split; [auto| solve_bv]. *)
  (*   - iPureIntro; repeat split; auto. *)
  (*     assert (bool_decide (withinMMIO paddr bytes) = false) as ->. *)
  (*     { rewrite bool_decide_eq_false. *)
  (*       destruct bytes; first easy. *)
  (*       assert (paddr ∈ liveAddrs)%stdpp. *)
  (*       { apply bv.in_seqBv. *)
  (*         - change (bv.of_N minAddr) with (@bv.zero xlenbits); cbn. (* TODO: add simplifying `xlenbits` to solve_bv *) solve_bv. *)
  (*         - rewrite N2Z.inj_add in Hrght. *)
  (*           change minAddr with 0%N in *; cbn in *. *)
  (*           assert (bv.unsigned paddr < Z.of_N lenAddr)%Z by Lia.lia. cbn. *)
  (*           cbv [bv.ult]. now zify. (* `solve_bv` fails because knowledge of concrete `minAddr`, `lenAddr` needed *)} *)
  (*       intros HFalse; cbn in HFalse. *)
  (*       assert (paddr ∈ mmioAddrs)%stdpp by (destruct bytes; intuition). *)
  (*       eapply mmio_ram_False; eauto. *)
  (*     } *)
  (*     auto. *)
  (* Qed. *)
```

## `SpecIris.v` 306-307: commented-out unary foreignSemCFGVerif

```coq
  (* Lemma foreignSemCFGVerif `{sailGS Σ} : ForeignSem. *)
  (* Proof. apply (TForeignSem_ForeignSem TforeignSemCFGVerif). Qed. *)
```

## `SpecIris.v` 342-351: commented-out close_mmio_write_sound

```coq
  (* Lemma close_mmio_write_sound `{sailGS Σ} (imm : bv 12) (width : WordWidth): *)
  (*   ValidLemma (RiscvPmpCFGVerifSpec.lemma_close_mmio_write imm width). *)
  (* Proof. *)
  (*   intros ι; destruct_syminstance ι; cbn. *)
  (*   iIntros "([<- _] & [-> _])". *)
  (*   unfold interp_mmio_checked_write. *)
  (*   iPureIntro. *)
  (*   split; auto. *)
  (*   destruct width; now compute. *)
  (* Qed. *)
```

## `SpecIris.v` 1429-1436: commented-out TcontractsSound (the TODO below it stays)

```coq
  (* Lemma TcontractsSound `{sailGS Σ} : ⊢ TValidContractEnvSem RiscvPmpCFGVerifSpec.CEnv. *)
  (* Proof. *)
  (*   apply (tsound TforeignSemCFGVerif lemSemCFGVerif). *)
  (*   intros Γ τ f c Heq. *)
  (*   pose proof (RiscvPmpSpecVerif.ValidContracts f Heq) as [fuel Hvc]. *)
  (*   eapply shallow_vcgen_fuel_soundness, symbolic_vcgen_fuel_soundness. *)
  (*   eauto. *)
  (* Qed. *)
```

## `Adequacy.v` 325-379: commented-out old (non-strong) adequacy_gen_RiscVNStepsExitCond

```coq
  (*   Lemma adequacy_gen_RiscVNStepsExitCond l exitCond {γ11 γ12 γ21 γ22} {μ11 μ12 μ21 μ22} *)
  (*   (φ : Prop) : *)
  (*   ⟨ γ11, μ11 ⟩ -l( exitCond , l )->* ⟨ γ12, μ12 ⟩ -> *)
  (*   ⟨ γ21, μ21 ⟩ -l( exitCond , l )->* ⟨ γ22, μ22 ⟩ -> *)
  (*   (forall `{sailGS2 Σ}, *)
  (*       mem_res2 μ11 μ21 ∗ own_regstore2 γ11 γ21 ⊢ *)
  (*         |={⊤}=> myWP2_loop *)
  (*                   (∃ a, pc ↦ᵣ a ∗ *)
  (*                      ⌜ exitCond (ty.projLeft a) ∨ exitCond (ty.projRight a) ⌝) *)
  (*       ∗ (mem_inv2 _ μ12 μ22 ={⊤,∅}=∗ ⌜φ⌝) *)
  (*   )%I -> φ. *)
  (* Proof. *)
  (*   intros Heval1 Heval2 Hwp. *)
  (*   refine (uPred.pure_soundness _ *)
  (*             (step_fupdN_soundness_gen (Σ := sailΣ2) _ HasLc (list_sum_plus_one l) (list_sum_plus_one l) _)). *)
  (*   iIntros (Hinv) "Hcred'". *)
  (*   iMod (create_resources Hinv γ11 γ21 μ11 μ21) as (regs1 regs2 memG) "(Hmem & Rmem & Hregs & Rregs)". *)
  (*   pose (sG := @SailGS2 sailΣ2 Hinv (SailRegGS2 (SailRegGS (@reg_pre_inG2_left _ (@subG_sailGpreS _ _)) regs1) (SailRegGS (@reg_pre_inG2_right _ (@subG_sailGpreS _ _)) regs2)) memG). *)
  (*   specialize (Hwp _ sG). *)
  (*   iPoseProof (Hwp with "[$Rmem $Rregs]") as "Hwp2". *)
  (*   clear Hwp. *)
  (*   iStopProof. *)
  (*   revert Heval1 Heval2. *)
  (*   revert γ11 μ11 γ21 μ21. *)
  (*   induction l; iIntros (γ11 μ11 γ21 μ21 Heval1 Heval2) "(Hcred & Hmem & Hregs & Hwp2)". *)
  (*   - inversion Heval1. inversion Heval2. subst. *)
  (*     iMod "Hwp2" as "[_ Hcont]". *)
  (*     iMod ("Hcont" with "Hmem") as "%Hφ". *)
  (*     cbn. done. *)
  (*   - inversion Heval1 as [ | ? ? γ1 ? μ1 ? nEC1 Hstep1 Hevaln1]. clear Heval1. *)
  (*     inversion Heval2 as [ | ? ? γ2 ? μ2 ? nEC2 Hstep2 Hevaln2]. clear Heval2. subst. *)
  (*     specialize (IHl _ _ _ _ Hevaln1 Hevaln2). *)
  (*     rewrite fixpoint_myWP2_loop_eq. *)
  (*     unfold myWP2_loop_fix. *)
  (*     iMod "Hwp2" as "([H | Hwp2] & Hφ)". *)
  (*     + iDestruct "H" as (a') "(Hpc & %ECs)". *)
  (*       unfold reg_pointsTo2. *)
  (*       iPoseProof (reg_valid2 with "[$Hregs] [$Hpc]") as "(%eq1 & %eq2)". *)
  (*       rewrite eq1 in nEC1. rewrite eq2 in nEC2. tauto. *)
  (*     + iPoseProof (semWP2_preservation Hstep1 Hstep2 with "[$Hmem $Hregs]") as "Hwp". *)
  (*       iSpecialize ("Hwp" with "Hwp2"). *)
  (*       iMod "Hwp". *)
  (*       change (list_sum_plus_one (a :: l)) with (a + 1 + list_sum_plus_one l). *)
  (*       iAssert (|={∅}▷=>^a |={∅}=>  |={∅}▷=> |={∅}▷=>^(list_sum_plus_one l) ⌜φ⌝)%I with "[-]" as "H"; last first. *)
  (*       { do 2 rewrite step_fupdN_add. destruct a. done. by iApply step_fupdN_S_fupd. } *)
  (*       iApply (step_fupdN_wand with "Hwp"). *)
  (*       iIntros ">(Hmem & Hregs & Hwp)". *)
  (*       rewrite semWP2_val. *)
  (*       iMod "Hwp" as "Hwp". *)
  (*       rewrite (into_sep_lc_add (a + 1) (list_sum_plus_one l)). *)
  (*       rewrite (into_sep_lc_add a 1). *)
  (*       iDestruct "Hcred" as "[[Hcreda Hcred1] Hcredl]". *)
  (*       iMod (lc_fupd_elim_later with "Hcred1 Hwp") as "Hwp". *)
  (*       now iMod (IHl with "[$Hmem $Hcredl $Hregs $Hwp $Hφ]") as "IHl". *)
  (* Qed. *)
```

## `Adequacy.v` 1032-1036: commented-out pcOutOfInstrs_WP2_loop

```coq
  (* Definition pcOutOfInstrs_WP2_loop `{sailGS2 Σ} instrs := *)
  (*   myWP2_loop *)
  (*   (∃ γ0 γ3 : RegStore, own_regstore2 γ0 γ3 ∗ *)
  (*                          ⌜pcOutOfInstrs (bv.of_N init_addr) instrs (read_register γ0 pc) *)
  (*                        ∨ pcOutOfInstrs (bv.of_N init_addr) instrs (read_register γ3 pc)⌝)%I. *)
```

## `VerifierRel.v` in-place edit: rexec_block_at comment: dead ends tried, and the probe it was developed in

Before:

```coq
refine_inst_persist's shape.

       TWO DEAD ENDS, both of which look right.  `rewrite <- forgetting_repₚ`
       fires on NOTHING -- `ℛ⟦RInst⟧` is not syntactically `repₚ`, so it
       silently no-ops and the goals come back byte-identical.  And
       refine_inst_persist cannot be applied directly: its conclusion is a bare
       ℛ, not a `forgetting` of one.

       Developed in Example/ZZBlkProbe.v -- pet OOMs at 7.6 GB opening THIS
       file at any position, so the goals are unreadable in place. *)
```

After:

```coq
refine_inst_persist's shape. *)
```

## `VerifierRel.v` in-place edit: superseded first version of the ptsto_instrs_w_agree comment

Before:

```coq
    (* Extending the word map at an address the instruction map does not
       mention leaves ownership unchanged.  Needed by intro_ptsto_instrs, whose
       induction peels one instruction off `instrs` while the word map grows by
       one insert: the tail's entries must be unaffected by the head's key. *)

```

After:

```coq

```

## `VerifierRel.v` in-place edit: ptsto_instrs_w_split comment: verification-log sentence

Before:

```coq
the block's postcondition.  §2c
       listed this as "expected to be easy but unverified"; it is three
       tactics, verified 2026-09-23. *)
```

After:

```coq
the block's postcondition. *)
```

## `Adequacy.v` in-place edit: sound_exec_cfg_addr_myWP2 premise comment: when the conjunct was removed and re-threaded

Before:

```coq
           (* RE-THREADED 2026-09-03; commit 2b6c7753 removed exactly this
              conjunct ("keep post in hypothesis for maximal generality, remove
              asn.interpret post from the continuation").  It is the exit
              assertion,
```

After:

```coq
           (* This conjunct is the exit
              assertion,
```

## `Adequacy.v` in-place edit: the fifth conjunct used to be dropped

Before:

```coq
      (* The fifth conjunct used to be DROPPED (`& _`).  It is
         `∃ h'
```

After:

```coq
      (* The fifth conjunct is
         `∃ h'
```

