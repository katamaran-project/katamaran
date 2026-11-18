# PLAN-cleanup Phase 2: dead declarations removed from the framework files

Archived verbatim 2026-11-18. Source: the 15 framework files of case_study/RiscvPmp/CFGVer/ at commit c3ec08b0 (line ranges below are of that commit; recover any block with `git show c3ec08b0:<file>`). Selected by tools/reach.py, each name grepped. Orphan comments directly above a dead declaration are included in its block.

## case_study/RiscvPmp/CFGVer/Adequacy.v

### lines 289-290 (pcOutOfInstrs)

```coq
  Definition pcOutOfInstrs (start : Val ty_word) (instrs : list AST) (pc : Val ty_xlenbits) : Prop :=
      bv.ult pc start \/ bv.uge pc (start + bv.of_N (4 * N.of_nat (length instrs))).
```

### lines 292-293 (pcBehindInstrs)

```coq
  Definition pcBehindInstrs (start : Val ty_word) (instrs : list AST) (pc : Val ty_xlenbits) : Prop :=
    pc  = (start + bv_instrsize * bv.of_nat (length instrs))%bv.
```

### lines 296-301 (pcBehindInstrs_app)

```coq
  Definition pcBehindInstrs_app (start : Val ty_word) (instr : AST) (instrs : list AST) (pc : Val ty_xlenbits) : pcBehindInstrs start (instr :: instrs) pc <-> pcBehindInstrs (start + bv_instrsize)%bv instrs pc.
  Proof.
    unfold pcBehindInstrs.
    split; intro H; rewrite H;
      cbn; rewrite bv.of_nat_S; ring.
  Qed.
```

### lines 305-314 (reg2_change)

```coq
    Lemma reg2_change `{sailGS2 Σ} {γ1 γ2 γ1' γ2'} :
      own_regstore2 γ1 γ2 ∗ regs_inv2 γ1' γ2' ⊢
        ⌜ read_register γ1 pc = read_register γ1' pc /\ read_register γ2 pc = read_register γ2' pc ⌝.
    Proof.
      iIntros "(HownRegstore & Hinv)".
      unfold own_regstore2; cbn.
      iDestruct "HownRegstore" as "(Hpc & _)".
      iPoseProof (reg_valid2 with "Hinv Hpc") as "(%eq1 & %eq2)".
      cbn in *. rewrite eq1 eq2. done.
    Qed.
```

### lines 319-327 (list_sum_plus_one_app)

```coq
    Lemma list_sum_plus_one_app : ∀ l1 l2 : list nat, list_sum_plus_one (l1 ++ l2) = list_sum_plus_one l1 + list_sum_plus_one l2.
    Proof.
      unfold list_sum_plus_one.
      induction l1.
      - auto.
      - cbn in *. intro l2. rewrite IHl1. induction l2.
        + lia.
        + cbn. lia.
    Qed.
```

### lines 329-330 (memory_in_sync)

```coq
    Definition memory_in_sync (μ1 μ2 : Memory) (la : list Addr) :=
      Forall (fun a => (memory_ram μ1) a = (memory_ram μ2) a) la.
```

### lines 332-339 (mem_sync_app)

```coq
    Lemma mem_sync_app μ1 μ2 a la1 :
      memory_in_sync μ1 μ2 (a :: la1) <-> (memory_ram μ1) a = (memory_ram μ2) a /\ memory_in_sync μ1 μ2 la1.
    Proof.
      unfold memory_in_sync.
      split.
      - intro H. by inversion H.
      - intros (h & H). by constructor.
    Qed.
```

### lines 446-487 (semWP2_lockstep)

```coq
    Lemma semWP2_lockstep `{sailGS2 Σ} {s1 s2}
      {γ1 μ1 δ1 γ1' μ1' n}
      {γ2 μ2 δ2}
      {Q}
      (Hsteps1 : NSteps γ1 μ1 δ1 s1 γ1' μ1' [env] (stm_val ty.unit ()) n) :
      mem_inv2 _ μ1 μ2 ∗
        regs_inv2 γ1 γ2 ∗
        semWP2 δ1 δ2 s1 s2 Q ⊢
        |={⊤,∅}=> |={∅}▷=>^n ⌜ ∃ γ2' μ2', NSteps γ2 μ2 δ2 s2 γ2' μ2' [env] (stm_val ty.unit tt) n ⌝.
    Proof.
      revert s1 s2 γ1 γ1' δ1 μ1 μ1' γ2 δ2 μ2 Hsteps1 Q.
      induction n.
      - intros s1 s2 γ1 γ1' δ1 μ1 μ1' γ2 δ2 μ2 Hsteps1 Q.
        iIntros "(Hmem & Hregs & Hwp)".
        inversion Hsteps1. subst.
        rewrite semWP2_unfold. cbn.
          destruct s2; cbn; iMod "Hwp"; auto.
          iApply fupd_mask_intro; first set_solver. iIntros "Hclose". iPureIntro.
          do 2 eexists. destruct v. env.destroy δ2. constructor.
      - intros s1 s2 γ1 γ1' δ1 μ1 μ1' γ2 δ2 μ2 Hsteps1 Q.
        iIntros "(Hmem & Hregs & Hwp)".
        inversion Hsteps1. subst.
        destruct (stm_to_val s2) as [[v2|m2]|] eqn:Hs2.
        + rewrite semWP2_unfold. rewrite (stm_val_stuck H1). rewrite Hs2. cbn.
          iMod "Hwp". done.
        + rewrite semWP2_unfold. rewrite (stm_val_stuck H1). rewrite Hs2. cbn.
          iMod "Hwp". done.
        + destruct (progress s2) as [Hfinal2 | Hprog2].
          * destruct s2; cbn in *; try contradiction; congruence.
          * specialize (Hprog2 γ2 μ2 δ2) as (γ' & μ' & δ' & s' & Hstep2).
            iPoseProof (semWP2_step H1 Hstep2 with "[$Hregs $Hmem $Hwp]") as "Hwp".
            iMod "Hwp". iModIntro. iMod "Hwp". do 2 iModIntro. do 2 iMod "Hwp".
            iDestruct "Hwp" as "(Hregs & Hmem & Hwp)".
            iMod (IHn s0 s' γ0 γ1' δ0 μ0 μ1' γ' δ' μ' H6 Q
                   with "[$Hmem $Hregs $Hwp]") as "IH".
            iModIntro.
            iApply (step_fupdN_mono with "IH").
            iPureIntro.
            intros (γ2'' & μ2'' & HNSteps).
            eexists γ2'', μ2''.
            exact (nstep_trans Hstep2 HNSteps).
    Qed.
```

### lines 489-500 (strip_step_fupdN_pure)

```coq
    Lemma strip_step_fupdN_pure `{sailGS2 Σ} (n : nat) (φ : Prop) :
      £ n -∗ (|={∅}▷=>^n ⌜φ⌝) -∗ |={∅}=> ⌜φ⌝.
    Proof.
      induction n as [|k IHk]; simpl.
      - iIntros "_ H". iModIntro. iExact "H".
      - iIntros "Hcred H".
        iDestruct "Hcred" as "[H1 Hk]".
        iMod "H" as "H".
        iMod (lc_fupd_elim_later with "H1 H") as "H".
        iMod "H" as "H".
        iApply (IHk with "Hk H").
    Qed.
```

### lines 502-516 (semWP2_lockstep_plain)

```coq
    Lemma semWP2_lockstep_plain `{sailGS2 Σ} {s1 s2}
      {γ1 μ1 δ1 γ1' μ1' n}
      {γ2 μ2 δ2}
      {Q}
      (Hsteps1 : NSteps γ1 μ1 δ1 s1 γ1' μ1' [env] (stm_val ty.unit ()) n) :
      £ n ∗ mem_inv2 _ μ1 μ2 ∗
        regs_inv2 γ1 γ2 ∗
        semWP2 δ1 δ2 s1 s2 Q ⊢
        |={⊤,∅}=> ⌜ ∃ γ2' μ2', NSteps γ2 μ2 δ2 s2 γ2' μ2' [env] (stm_val ty.unit tt) n ⌝.
    Proof.
      iIntros "(Hcred & Hmem & Hregs & Hwp)".
      iPoseProof (semWP2_lockstep Hsteps1 with "[$Hmem $Hregs $Hwp]") as "H".
      iMod "H" as "H".
      iApply (strip_step_fupdN_pure with "Hcred H").
    Qed.
```

### lines 518-552 (semWP2_preservation')

```coq
    Lemma semWP2_preservation' `{sailGS2 Σ} n {s11 s21} {γ11 γ12 γ21 γ22} {μ11 μ12 μ21 μ22}
    {δ11 δ21}
    {Q}  :
    NSteps γ11 μ11 δ11 s11 γ12 μ12 [env] (stm_val ty.unit ()) n ->
      Steps γ21 μ21 δ21 s21 γ22 μ22 [env] (stm_val ty.unit ()) ->
    mem_inv2 _ μ11 μ21 ∗ regs_inv2 γ11 γ21 -∗
      semWP2 δ11 δ21 s11 s21 Q
    ={⊤,∅}=∗ |={∅}▷=>^(n) |={∅,⊤}=> mem_inv2 _ μ12 μ22 ∗ regs_inv2 γ12 γ22 ∗
                                      semWP2 [env] [env] (stm_val ty.unit ()) (stm_val ty.unit ()) Q.
  Proof.
    revert s11 s21 μ11 μ21 γ11 γ21 μ12 μ22 γ12 γ22 δ11 δ21 Q.
    induction n as [|n IH]=> s11 s21 μ11 μ21 γ11 γ21 μ12 μ22 γ12 γ22 δ11 δ21 Q /=.
    { intros steps1 steps2.
      inversion steps1. inversion steps2; subst; iIntros "(Hmem & Hregs)"; iIntros "Hwp".
      - iFrame.
        by iApply fupd_mask_subseteq.
      - rewrite {1}semWP2_unfold. cbn.
        destruct s21; cbn; iMod "Hwp"; auto.
        + iApply fupd_mask_intro; first set_solver. iIntros "Hclose". iMod "Hclose".
          inversion H4.
    }
    iIntros (steps1 steps2) "(Hmem & Hregs)".
    iIntros " Hwp".
    inversion steps1 as [ | ? γ1 ? μ1 ? ? ? ? ? Hstep1 Hevaln1]. subst.
    inversion steps2; subst.
    { rewrite {1}semWP2_unfold. cbn. 
      destruct s11; cbn; iMod "Hwp"; auto.
      all: inversion Hstep1.
    }
    iPoseProof (semWP2_step Hstep1 H0 with "[$Hmem $Hregs $Hwp]") as "Hwp".
    iMod "Hwp". iModIntro. iMod "Hwp". do 2 iModIntro. do 2 iMod "Hwp".
    iDestruct "Hwp" as "(Hregs & Hmem & Hwp)".
    specialize (IH _ _ _ _ _ _ _ _ _ _ _ _ Q Hevaln1 H1).
    by iApply (IH with "[$Hmem $Hregs]").
  Qed.
```

### lines 554-612 (adequacy_gen_RiscVNStepsExitCond)

```coq
      Lemma adequacy_gen_RiscVNStepsExitCond n exitCond {γ11 γ12 γ21 γ22} {μ11 μ12 μ21 μ22}
    (φ : Prop) :
    ⟨ γ11, μ11 ⟩ -( exitCond , n )->* ⟨ γ12, μ12 ⟩ ->
    ⟨ γ21, μ21 ⟩ -( exitCond , n )->* ⟨ γ22, μ22 ⟩ ->
    (forall `{sailGS2 Σ},
        mem_res2 μ11 μ21 ∗ own_regstore2 γ11 γ21 ⊢
          |={⊤}=> myWP2_loop (∃ v, pc ↦ᵣ SyncVal v ∗ ⌜exitCond v⌝)
        ∗ (mem_inv2 _ μ12 μ22 ={⊤,∅}=∗ ⌜φ⌝)
    )%I -> φ.
  Proof.
    intros Heval1 Heval2 Hwp.
    apply nsteps_to_lsteps in Heval1.
    destruct Heval1 as (l1 & Hl1 & Heval1).
    refine (uPred.pure_soundness _
              (step_fupdN_soundness_gen (Σ := sailΣ2) _ HasLc (list_sum_plus_one l1) (list_sum_plus_one l1) _)).
    iIntros (Hinv) "Hcred'".
    iMod (create_resources Hinv γ11 γ21 μ11 μ21) as (regs1 regs2 memG) "(Hmem & Rmem & Hregs & Rregs)".
    pose (sG := @SailGS2 sailΣ2 Hinv (SailRegGS2 (SailRegGS (@reg_pre_inG2_left _ (@subG_sailGpreS _ _)) regs1) (SailRegGS (@reg_pre_inG2_right _ (@subG_sailGpreS _ _)) regs2)) memG).
    specialize (Hwp _ sG).
    iPoseProof (Hwp with "[$Rmem $Rregs]") as "Hwp2".
    clear Hwp.
    iStopProof.
    revert Heval1 Heval2.
    revert γ11 μ11 γ21 μ21 n Hl1.
    induction l1; iIntros (γ11 μ11 γ21 μ21 n Hl1 Heval1 Heval2) "(Hcred & Hmem & Hregs & Hwp2)".
    - inversion Heval1. cbn in Hl1. subst.
      inversion Heval2. subst.
      iMod "Hwp2" as "[_ Hcont]".
      iMod ("Hcont" with "Hmem") as "%Hφ".
      cbn. done.
    - inversion Heval1 as [ | ? ? γ1 ? μ1 ? nEC1 Hstep1 Hevaln1]. clear Heval1. subst.
      inversion Heval2. subst. clear Heval2.
      rename H1 into Hstep2. rename H4 into Hevaln2. rename H0 into nEC2.
      specialize (IHl1 _ _ _ _ _ eq_refl Hevaln1 Hevaln2).
      rewrite fixpoint_myWP2_loop_eq.
      unfold myWP2_loop_fix, step_then.
      iMod "Hwp2" as "([H | Hwp2] & Hφ)".
      + iDestruct "H" as (v) "(Hpc & %Hec)".
        unfold reg_pointsTo2.
        iPoseProof (reg_valid2 with "[$Hregs] [$Hpc]") as "(%eq1 & _)".
        rewrite eq1 in nEC1. tauto.
      + iDestruct "Hwp2" as "(%v & Hpc & Hwand)".
        iPoseProof ("Hwand" with "Hpc") as "Hwp2".
        iPoseProof (semWP2_preservation' Hstep1 Hstep2 with "[$Hmem $Hregs]") as "Hwp".
        iSpecialize ("Hwp" with "Hwp2").
        iMod "Hwp".
        change (list_sum_plus_one (a :: l1)) with (a + 1 + list_sum_plus_one l1).
        iAssert (|={∅}▷=>^a |={∅}=>  |={∅}▷=> |={∅}▷=>^(list_sum_plus_one l1) ⌜φ⌝)%I with "[-]" as "H"; last first.
        { do 2 rewrite step_fupdN_add. destruct a. done. by iApply step_fupdN_S_fupd. }
        iApply (step_fupdN_wand with "Hwp").
        iIntros ">(Hmem & Hregs & Hwp)".
        rewrite semWP2_val.
        iMod "Hwp" as "Hwp".
        rewrite (into_sep_lc_add (a + 1) (list_sum_plus_one l1)).
        rewrite (into_sep_lc_add a 1).
        iDestruct "Hcred" as "[[Hcreda Hcred1] Hcredl]".
        iMod (lc_fupd_elim_later with "Hcred1 Hwp") as "Hwp".
        now iMod (IHl1 with "[$Hmem $Hcredl $Hregs $Hwp $Hφ]") as "IHl".        
  Qed.
```

### lines 777-780 (interp_pstsTo_sync_is_nonsync)

```coq
  Lemma interp_pstsTo_sync_is_nonsync `{sailGS2 Σ} r v : interp_ptsto r (NonSyncVal v v) ∗-∗ interp_ptsto r (SyncVal v).
  Proof.
    unfold interp_ptsto. auto.
  Qed.
```

### lines 1002-1040 (instrsMemory)

```coq
  Lemma instrsMemory `{sailGS2 Σ} {μ1 μ2 : Memory} (start : N) ws instrs :
    (start + 4 * N.of_nat (length instrs) < lenAddr)%N ->
    mem_has_instrs μ1 (bv.of_N start) ws instrs ->
    mem_has_instrs μ2 (bv.of_N start) ws instrs ->
    @mem_res2_without_leak _ sailGS2_memGS μ1 μ2 ⊢ |={⊤}=>
      ptsto_instrs (instrs_of_list (bv.of_N start) instrs).
  Proof.
    iIntros (Hrep Hinit1 Hinit2) "Hmem".
    unfold mem_res2_without_leak, IrisInstance.RiscvPmpIrisAdeqParameters.mem_res_without_leak.
    replace liveAddrs with
      (bv.seqBv (n := 32) (bv.of_N minAddr) start ++
         bv.seqBv (n := 32) (bv.of_N start) (4 * N.of_nat (length instrs)) ++
         bv.seqBv (n := 32) (bv.of_N start + bv.of_N (4 * N.of_nat (length instrs)))
                  (lenAddr - start - 4 * N.of_nat (length instrs))).
    2: {
      assert (Heq : (bv.of_N minAddr + bv.of_N start : bv 32)%bv = bv.of_N start).
      { rewrite bv.of_N_add. f_equal. }
      rewrite <- Heq.
      rewrite <- !bv.seqBv_app.
      apply f_equal. lia.
    }
    iDestruct "Hmem" as "[[[Hbefore1 [Hinst1 Hrest1]] Htr1] [[Hbefore2 [Hinst2 Hrest2]] Htr2]]".
    iModIntro.
    (* ptsto_instrs is now ∃ words over the word-indexed form; the witness is
       the word list mem_has_instrs already supplies. *)
    iExists (words_of_list (bv.of_N start) ws).
    iApply (intro_ptsto_instrs (μ1 := μ1) (μ2 := μ2)); eauto.
    { match goal with
      | |- (_ + bv.bin ?a < _)%N =>
          assert (Hb : (bv.bin a <= start)%N) by apply bv.bin_of_N_decr
      end.
      (* The gmap import activates a Zify rewrite of bv.bin (bv.of_N _) into
         _ mod 2^word; the huge modulus makes lia's certificate search fail,
         so make the atom opaque first. *)
      set (B := bv.bin (bv.of_N start)) in *; clearbody B. lia. }
    (* `all:` rather than a bare `auto`: the explicit iModIntro above leaves one
       fewer goal than the implicit modality handling did. *)
    iFrame. all: auto.
  Qed.
```

### lines 1290-1307 (instrsAndDataMemory)

```coq
  (* The contiguous layout (data words at start + 4·|instrs| + 4·i), as a
     corollary of instrsAndDataMemory_at. *)
  Lemma instrsAndDataMemory `{sailGS2 Σ} {μ1 μ2 : Memory} (start : N) ws_instrs data_specs instrs :
    (start + 4 * N.of_nat (length instrs) +
     4 * N.of_nat (length data_specs) < lenAddr)%N →
    mem_has_instrs μ1 (bv.of_N start) ws_instrs instrs →
    mem_has_instrs μ2 (bv.of_N start) ws_instrs instrs →
    (∀ i spec, data_specs !! i = Some spec →
      spec.1 = (start + 4 * N.of_nat (length instrs)
                + 4 * N.of_nat i)%N) →
    @mem_res2_without_leak _ sailGS2_memGS μ1 μ2 ⊢ |={⊤}=>
      ptsto_instrs (instrs_of_list (bv.of_N start) instrs) ∗
      interp_mem_with_memory μ1 μ2 data_specs.
  Proof.
    intros Hlen HMem1 HMem2 HDataAddrs.
    eapply instrsAndDataMemory_at; [lia|exact HMem1|exact HMem2|].
    apply contig_data_layout; assumption.
  Qed.
```

### lines 1315-1319 (pcOutOfInstrs_WP2_loop)

```coq
  Definition pcOutOfInstrs_WP2_loop `{sailGS2 Σ} instrs :=
    myWP2_loop
      (∃ a, pc ↦ᵣ a ∗
                             ⌜pcOutOfInstrs (bv.of_N init_addr) instrs (ty.projLeft a)
                           ∨ pcOutOfInstrs (bv.of_N init_addr) instrs (ty.projRight a)⌝)%I.
```

### lines 1324-1328 (pcBehindInstrs_WP2_loop)

```coq
  Definition pcBehindInstrs_WP2_loop `{sailGS2 Σ} start instrs :=
    myWP2_loop
      (∃ γ0 γ3 : RegStore, own_regstore2 γ0 γ3 ∗
                             ⌜pcBehindInstrs start instrs (read_register γ0 pc)
                           ∨ pcBehindInstrs start instrs (read_register γ3 pc)⌝)%I.
```

### lines 2091-2140 (sound_scfg_verification_condition_myWP2_w)

```coq
    Lemma sound_scfg_verification_condition_myWP2_w {Γ pre post instrs cexit fuel}
        (words : bv xlenbits -> bv word)
        (* the ALIASES, never a spelled-out tuple.  This is now the SIXTH
           signature caught with a literal `list (Term _ ty_xlenbits * AST)` in
           it (five in VerifierRel.v), and every one of them silently failed to
           track BOTH table columns added since — the word column and then
           AnnotInstr.  The type error always surfaces far from the cause. *)
        {tbl : SInstrTable (wlctx Γ)}
        {exits : SExitTable (wlctx Γ)}
        (Hverif : safeE (Contracts.cfg_postprocess (
            scfg_verification_condition
              pre tbl exits fuel post wnil)))
        (ι : Valuation Γ) (ExitCond : iProp Σ)
        (Hif : itable_rel (w := wlctx Γ) instrs tbl ι)
        (Hef : etable_rel (w := wlctx Γ) cexit exits ι) :
      (* The block premise.  Blocks ride in `instrs` and hence in `tbl`, so
         this is the ONLY thing they add at this level. *)
      ⊢ blocksSound words instrs -∗
        ∀ a : RelVal ty_xlenbits,
          asn.interpret pre (ι.["a"∷ty_xlenbits ↦ a]) ∗ ⌜secLeak a⌝ ∗
          pc ↦ᵣ a ∗ (∃ v, nextpc ↦ᵣ v) ∗
          ptsto_instrs_w words (ai_instr <$> instrs) -∗
          (∀ an,
             ⌜∃ v, an = SyncVal v ∧ exit_hit cexit v = true⌝ ∗
             pc ↦ᵣ an ∗ (∃ v, nextpc ↦ᵣ v) ∗
             ptsto_instrs_w words (ai_instr <$> instrs) ∗
             (* the exit assertion — see sound_cexec_triple_addr_myWP2 *)
             asn.interpret post (ι.["a"∷ty_xlenbits ↦ a].["an"∷ty_xlenbits ↦ an]) -∗
             ExitCond) -∗
          myWP2_step ExitCond.
    Proof.
      assert (Htrip : forall wds : bv xlenbits -> bv word,
                 cexec_triple_addr None pre instrs wds
                   cexit fuel post tbl exits (λ _ _, True) []).
      { intros wds.
        apply (safeE_safe env.nil), cfg_postprocess_sound in Hverif.
        (* the world pinned: cfg_postprocess is stated at [ctx], from which
           `apply` cannot recover wnil (MicroSail's symbolic_vcgen_fuel_soundness
           does the same) *)
        apply (LogicalSoundness.psafe_safe (w := wnil)) in Hverif; [|done].
        revert Hverif.
        apply rcfg_verification_condition.
        - easy.
        - constructor. }
      iIntros "#Hbs" (a) "Hpre Hk".
      iPoseProof (sound_cexec_triple_addr_myWP2_w words ExitCond Hif Hef Htrip with "Hbs")
        as "Hrun".
      iApply ("Hrun" $! a with "[] Hpre Hk").
      iModIntro. cbn [cself_of option_map selfSound]. done.
    Qed.
```

### lines 2440-2446 (annotsValid_of_none)

```coq
(* A program with no block annotations: every example written as a plain
   list of ASTs (with Verifier.ai_block_none_of_AST). *)
Lemma annotsValid_of_none (l : list AnnotInstr) :
  List.Forall (fun ai => ai_block ai = None) l -> annotsValid l.
Proof.
  apply List.Forall_impl. intros ai H b Hb. rewrite H in Hb. discriminate.
Qed.
```

## case_study/RiscvPmp/CFGVer/Contracts.v

### lines 829-834 (unfold_asn_regidx_pts)

```coq
    Ltac unfold_asn_regidx_pts :=
      match goal with
      | |- context[asn.interpret (asn_regidx_pts ?r ?v) ?ι] =>
          change (asn.interpret (asn_regidx_pts ?r ?v) ?ι) with
          (lptsreg r (inst_term v ι))
      end.
```

### lines 845-846 (asn_next_pc_eq)

```coq
    Definition asn_next_pc_eq {Σ} (t : Term (Σ ▻ "an" :: ty_xlenbits) ty_xlenbits) : Assertion (Σ ▻ "an" :: ty_xlenbits) :=
      term_var "an" = t.
```

## case_study/RiscvPmp/CFGVer/EndToEnd.v

### lines 1835-1841 (words_at_app)

```coq
  Lemma words_at_app (a : N) (l1 l2 : list (val_spec (Val ty_word))) :
    words_at a (l1 ++ l2) = words_at a l1 ++ words_at (a + 4 * N.of_nat (length l1)) l2.
  Proof.
    revert a. induction l1 as [|w l1 IH]; intros a; cbn [app words_at length].
    - f_equal. lia.
    - rewrite IH. f_equal. f_equal. f_equal. lia.
  Qed.
```

### lines 1952-1980 (gen_contract_noninterferent_u_simple)

```coq
  (* Kept as an ALIAS of gen_contract_noninterferent_u: since
     PLAN-exit-targets.md there is no exit to specialise, so the two say the
     same thing. *)
  Lemma gen_contract_noninterferent_u_simple
      (reg_specs : list reg_spec_rel)
      (word_data : list mem_spec_rel)
      (byte_data : list mem_spec_rel)
      (instrs : list AST) (bound : N) (fuel : nat) (init_addr : N)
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
    ni_cells init_addr instrs (init_addr + 4 * N.of_nat (length instrs))
      (map (concretize_reg init_addr) reg_specs)
      (map (concretize_mem init_addr) (word_data ++ byte_data)).
  Proof.
    exact (gen_contract_noninterferent_u HND HDataAddrs Hlen Hbound valid_contract).
  Qed.
```

### lines 1982-2044 (gen_contract_noninterferent_rel)

```coq
  (* The UNCLASSED bridge, over gen_contract_rel (one existential per memory
     cell).  Deleted 2026-08-18 as callerless (59492f5f), RESTORED 2026-09-29
     for the flat muladd with loop blocks (Example/ZZMuladdBlk.v): classing
     would turn its secret cells into slices of one wide variable, while the
     loop blocks' entry ghosts build their arrays from individual cells.
     Proof = _u's with the memory half through the concretize rewrite, which
     IS available unclassed (gen_mem_pre_rel_concretize + gen_implpre_mem). *)
  Lemma gen_contract_noninterferent_rel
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
      (valid_contract : ValidCFGVerifierContract
          (gen_contract_rel reg_specs mem_specs instrs bound fuel)) :
    ni_cells init_addr instrs (init_addr + 4 * N.of_nat (length instrs))
      (map (concretize_reg init_addr) reg_specs)
      (map (concretize_mem init_addr) mem_specs).
  Proof.
    intros γ1 γ2 μ1 μ2 ws Hmem1 Hmem2 HpubReg HpubMem
      HInitReg1 HInitReg2 HInitMem1 HInitMem2
      γ1curpriv γ2curpriv γ1pc γ2pc Htrace n γ1' μ1' steps1.
    assert (HexitFaith : etable_rel (w := wlctx ["p"∷ty_xlenbits])
      (ty.SyncVal (bv.of_N (init_addr + 4 * N.of_nat (length instrs))))
      (exit_of_off (term_var "p") (4 * N.of_nat (length instrs)))
      ([env].["p"∷ty_xlenbits ↦ SyncVal (bv.of_N init_addr)])).
    { rewrite <- bv.of_N_add. now apply etable_faith_exit_of_off. }
    eapply (@cfg_instrs_endToEnd_with_memory γ1 γ2 γ1' μ1 μ2 μ1'
      instrs (init_addr + 4 * N.of_nat (length instrs)) n ws
      ["p"∷ty_xlenbits] ([env].["p"∷ty_xlenbits ↦ SyncVal (bv.of_N init_addr)])
      (gen_public_regs (map (concretize_reg init_addr) reg_specs)) HpubReg
      ((map (concretize_mem init_addr) mem_specs)) HpubMem
      (gen_contract_rel reg_specs mem_specs instrs bound fuel)
      valid_contract eq_refl
      init_addr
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
    rewrite gen_mem_pre_rel_concretize.
    iApply (gen_implpre_mem (map (concretize_mem init_addr) mem_specs) _ HInitMem1 HInitMem2).
    iExact "Hmemdata".
  Qed.
```

## case_study/RiscvPmp/CFGVer/GenCompose.v

### lines 216-244 (contract_run_w)

```coq
  (* The same with a FIXED instruction-word map, as the composition lemmas
     below thread it. *)
  Lemma contract_run_w {R : LCtx} (c : @CFGVerifierContract R)
      (Hc : ValidCFGVerifierContract c) (words : bv xlenbits -> bv word)
      (ι : Valuation R) (pbase : bv xlenbits) (P : gmap (bv xlenbits) AST)
      (cexit : RelVal ty_xlenbits) (ExitCond : iProp Σ)
      (Hplace : inst (T := fun Σ => Term Σ ty_xlenbits) (cfg_placement c) ι = SyncVal pbase)
      (Hfit : (bv.bin pbase + 4 * N.of_nat (length (cfg_instrs c)) < bv.exp2 xlenbits)%N)
      (Hin : instrs_of_list pbase (cfg_instrs c) ⊆ P)
      (Hef : etable_rel (w := wlctx R) cexit (cfg_exit c) ι) :
    ⊢ ∀ a : RelVal ty_xlenbits,
        asn.interpret (extend_to_minimal_pre (cfg_precondition c)) (ι.["a"∷ty_xlenbits ↦ a]) ∗
        ⌜secLeak a⌝ ∗ pc ↦ᵣ a ∗ (∃ v, nextpc ↦ᵣ v) ∗
        ptsto_instrs_w words P -∗
        (∀ an,
           ⌜∃ v, an = SyncVal v ∧ exit_hit cexit v = true⌝ ∗
           pc ↦ᵣ an ∗ (∃ v, nextpc ↦ᵣ v) ∗
           ptsto_instrs_w words P ∗
           asn.interpret (cfg_postcondition c) (ι.["a"∷ty_xlenbits ↦ a].["an"∷ty_xlenbits ↦ an]) -∗
           ExitCond) -∗
        myWP2_loop ExitCond.
  Proof.
    destruct (contract_setup c Hc ι pbase P Hplace Hfit Hin) as (annot & M & Hv & HM & Hif & Hbs).
    subst P.
    iPoseProof (Hbs words) as "#Hb".
    iIntros (a) "Hpre Hk". iApply myWP2_step_loop.
    iApply (sound_scfg_verification_condition_myWP2_w words Hv ExitCond Hif Hef
              with "Hb Hpre Hk").
  Qed.
```

### lines 246-254 (seg_entry)

```coq
  (* The resources the soundness bridge CONSUMES at entry. *)
  Definition seg_entry {R : LCtx} (words : bv xlenbits -> bv word) (c : @CFGVerifierContract R) (iota : Valuation R)
      (a : bv xlenbits) (L : list AST) (cbase : bv xlenbits) : iProp Σ :=
    ( asn.interpret (extend_to_minimal_pre (cfg_precondition c))
        (iota.["a"∷ty_xlenbits ↦ SyncVal a])
      ∗ pc ↦ᵣ SyncVal a
      ∗ (bi_exist (fun v => nextpc ↦ᵣ v))
      ∗ ptsto_instrs_w words
          (instrs_of_list cbase L) )%I.
```

### lines 256-269 (seg_exit)

```coq
  (* ...and the ones it HANDS BACK at the exit.  `cexit` is the concrete exit
     address (the contract's exit term at iota, see seg_run's Hef); since
     PLAN-exit-targets.md the pc that comes back IS it, so the old `match an`
     over an exit condition is a plain equation. *)
  Definition seg_exit {R : LCtx} (words : bv xlenbits -> bv word) (c : @CFGVerifierContract R) (iota : Valuation R)
      (a : bv xlenbits) (L : list AST) (cbase : bv xlenbits)
      (cexit an : RelVal ty_xlenbits) : iProp Σ :=
    ( ⌜an = cexit⌝
      ∗ pc ↦ᵣ an
      ∗ (bi_exist (fun v => nextpc ↦ᵣ v))
      ∗ ptsto_instrs_w words
          (instrs_of_list cbase L)
      ∗ asn.interpret (cfg_postcondition c)
          ((iota.["a"∷ty_xlenbits ↦ SyncVal a]).["an"∷ty_xlenbits ↦ an]) )%I.
```

### lines 271-313 (seg_run)

```coq
  (* ONE segment execution, with an explicit FRAME.
     `Fr` is what the contract never sees: it is not selected by the soundness
     bridge's `with "[...]"` selector, so it survives untouched into the
     continuation.  That is the entire framing mechanism, and making it a
     parameter is what lets a segment be dropped into the middle of a chain
     without restating the registers and memory it does not touch.

     `a` is a plain bitvector, hence always SyncVal, hence always public -- so
     the bridge's `secLeak a` side condition is discharged here once and never
     appears at a call site.

     Argument ORDER is load-bearing: Pre/Post are implicit (inferred from the
     conclusion) and everything the caller must choose is explicit and early,
     because only IMPLICIT arguments can be passed by name. *)
  Lemma seg_run {R : LCtx} (words : bv xlenbits -> bv word) (c : @CFGVerifierContract R) (iota : Valuation R)
    (a : bv xlenbits) (L : list AST) (cbase : bv xlenbits) (Fr : iProp Σ)
    (cexit : RelVal ty_xlenbits)
    {Pre Post : iProp Σ}
    (* the contract is valid (sealed), placed at pbase, and its code IS the
       program's code there -- nothing annotation-level (Phase 4) *)
    (Hc : ValidCFGVerifierContract c)
    (pbase : bv xlenbits)
    (Hplace : inst (T := fun Σ => Term Σ ty_xlenbits) (cfg_placement c) iota = SyncVal pbase)
    (Hfit : (bv.bin pbase + 4 * N.of_nat (length (cfg_instrs c)) < bv.exp2 xlenbits)%N)
    (Hin : instrs_of_list pbase (cfg_instrs c) ⊆ instrs_of_list cbase L)
    (Hef : etable_rel (w := wlctx R)
             cexit (cfg_exit c) iota)
    (HPre  : Pre -∗ Fr ∗ seg_entry words c iota a L cbase)
    (HPost : forall an, Fr ∗ seg_exit words c iota a L cbase cexit an -∗ Post) :
    Pre -∗ myWP2_loop Post.
  Proof.
    iIntros "HP".
    iDestruct (HPre with "HP") as "(HF & Hpre & Hpc & Hnpc & Hinstrs)".
    iPoseProof (contract_run_w c Hc words iota pbase (instrs_of_list cbase L) cexit Post
                  Hplace Hfit Hin Hef) as "Hrun".
    iApply ("Hrun" $! (SyncVal a) with "[Hpre Hpc Hnpc Hinstrs]").
    (* `secLeak (SyncVal a)` is `a = a` (relval-pair): iFrame leaves it. *)
    - iFrame. iPureIntro. reflexivity.
    - iIntros (an) "(%Hex & Hpc & Hnpc & Hinstrs & Hpost)".
      iApply HPost. iFrame. iPureIntro.
      destruct Hex as (x & -> & Hex).
      now apply exit_hit_spec in Hex.
  Qed.
```

### lines 492-517 (blockFaithful_of_seg)

```coq
  (* the offset case, whose exit premise the placement discharges *)
  Lemma blockFaithful_of_seg {R : LCtx}
      (base : Term R ty_xlenbits) (base_a : Term (R ▻ "a"∷ty_xlenbits) ty_xlenbits)
      (code : list AST)
      (target : N) (fl : nat) (regs : list reg_spec_rel)
      (extra_pre : Assertion (R ▻ "a"∷ty_xlenbits))
      (post : Assertion (R ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits))
      (v : bv xlenbits) (ab : list AnnotInstr)
      (Hba : forall iota : Valuation R,
               inst (T := fun Σ => Term Σ ty_xlenbits) base_a
                 (iota.["a"∷ty_xlenbits ↦ ty.SyncVal v])
               = inst (T := fun Σ => Term Σ ty_xlenbits) base iota)
      (Hab : strip ab = code) :
    ⊢ blockFaithful ab v
        (selfBlk (gen_seg_contract base base_a code target fl regs
                    extra_pre post))
        (table_of_list (cfg_placement (gen_seg_contract base base_a code
                          target fl regs extra_pre post)) 0 ab).
  Proof.
    apply (blockFaithful_of_seg_at base base_a (exit_of_off base target) code fl regs
             extra_pre post v ab Hba); [|exact Hab].
    intros iota. iIntros "Hpre".
    iDestruct (seg_pre_placement base base_a (exit_of_off base target) code fl regs
                 extra_pre post iota v (Hba iota) with "Hpre") as "%Hp".
    iPureIntro. exact (seg_exit_sync_off base target iota v Hp).
  Qed.
```

### lines 556-570 (seg_exit_state)

```coq
  (* ---- THE EXIT STATE AT A KNOWN ADDRESS ----------------------------------
     Every contract has exactly ONE exit (PLAN-exit-targets.md), so a
     generated segment's exit pc is `seg_addr ia t` outright and the caller
     never sees the `forall an` or a SyncVal-vs-NonSyncVal split.  (This used
     to need `Hec : cfg_exitCond c = seg_exitCond ia [t]` to pin the pc; the
     exit relation Hef now pins it by itself.) *)
  Definition seg_exit_state {R : LCtx} (words : bv xlenbits -> bv word) (c : @CFGVerifierContract R) (iota : Valuation R)
      (a : bv xlenbits) (L : list AST) (cbase : bv xlenbits)
      (v : bv xlenbits) : iProp Σ :=
    ( pc ↦ᵣ SyncVal v
      ∗ (bi_exist (fun u => nextpc ↦ᵣ u))
      ∗ ptsto_instrs_w words
          (instrs_of_list cbase L)
      ∗ asn.interpret (cfg_postcondition c)
          ((iota.["a"∷ty_xlenbits ↦ SyncVal a]).["an"∷ty_xlenbits ↦ SyncVal v]) )%I.
```

### lines 572-593 (seg_run_single_exit)

```coq
  Lemma seg_run_single_exit {R : LCtx} (words : bv xlenbits -> bv word) (c : @CFGVerifierContract R) (iota : Valuation R)
    (a : bv xlenbits) (L : list AST) (cbase : bv xlenbits) (Fr : iProp Σ)
    (ia t : N)
    {Pre Post : iProp Σ}
    (* the contract is valid (sealed), placed at pbase, and its code IS the
       program's code there -- nothing annotation-level (Phase 4) *)
    (Hc : ValidCFGVerifierContract c)
    (pbase : bv xlenbits)
    (Hplace : inst (T := fun Σ => Term Σ ty_xlenbits) (cfg_placement c) iota = SyncVal pbase)
    (Hfit : (bv.bin pbase + 4 * N.of_nat (length (cfg_instrs c)) < bv.exp2 xlenbits)%N)
    (Hin : instrs_of_list pbase (cfg_instrs c) ⊆ instrs_of_list cbase L)
    (Hef : etable_rel (w := wlctx R)
             (ty.SyncVal (seg_addr ia t)) (cfg_exit c) iota)
    (HPre  : Pre -∗ Fr ∗ seg_entry words c iota a L cbase)
    (HPost : Fr ∗ seg_exit_state words c iota a L cbase (seg_addr ia t) -∗ Post) :
    Pre -∗ myWP2_loop Post.
  Proof.
    apply (seg_run words c iota a L cbase Fr (ty.SyncVal (seg_addr ia t))
             Hc pbase Hplace Hfit Hin Hef HPre).
    iIntros (an) "(HF & -> & Hpc & Hnpc & Hinstrs & Hpost)".
    iApply HPost. unfold seg_exit_state. iFrame.
  Qed.
```

### lines 600-615 (seg_then)

```coq
  (* SEQUENTIAL composition: run one segment, then continue.  This is the
     shape the STRAIGHT-LINE cuts need -- nine of muladd's fourteen segments,
     i.e. most of the remaining work -- and it is what the hand-written tail
     spelled out per link as linkN / linkFN.  Trivial on top of
     myWP2_loop_bind, but it is exactly the kind of five-line wrapper that
     otherwise gets re-derived at every call site (which is how the 21 copies
     of the register builder happened). *)
  Lemma seg_then (Pre Mid Post : iProp Σ)
    (H1 : Pre -∗ myWP2_loop Mid)
    (H2 : Mid -∗ myWP2_loop Post) :
    Pre -∗ myWP2_loop Post.
  Proof.
    iIntros "H". iApply (myWP2_loop_bind Mid Post with "[] [H]").
    - iApply H2.
    - iApply H1. iExact "H".
  Qed.
```

### lines 617-630 (myWP2_loop_mono)

```coq
  (* MONOTONICITY.  This did not exist, and its absence was recorded as a
     design constraint -- "myWP2_loop has no monotonicity lemma, so a per-trip
     lemma must take Post as a PARAMETER and reach the trip-indexed invariant
     from inside the step".  That was wrong: `myWP2_loop` is a monad in its
     ExitCond, `exitCondImpliesMyWP2_loop` is its unit and `myWP2_loop_bind`
     its bind, and mono is the two-line corollary.  A per-trip lemma can now
     say what it means -- `Inv (m+1) -∗ myWP2_loop (Inv m)` -- and be weakened
     afterwards. *)
  Lemma myWP2_loop_mono (P Q : iProp Σ) (H : P -∗ Q) :
    myWP2_loop P -∗ myWP2_loop Q.
  Proof.
    iApply myWP2_loop_bind. iIntros "HP".
    iApply exitCondImpliesMyWP2_loop. iApply H. iExact "HP".
  Qed.
```

### lines 636-653 (seg_loop)

```coq
  (* myWP2_loop_induction, packaged so the loop's EXIT can hand off to an
     arbitrary continuation instead of terminating the proof.  That is the
     difference between a loop lemma usable mid-function and one usable only
     for the last segment: muladd's hand-written `am_loop` hardwired its
     conclusion to the final segment's exit condition and so could not be
     reused for a loop with anything after it. *)
  Lemma seg_loop (Inv : nat -> iProp Σ) (Out Post : iProp Σ)
    (Hstep : forall n, Inv (S n) -∗ myWP2_loop (Inv n))
    (Hexit : Inv 0 -∗ myWP2_loop Out)
    (Hcont : Out -∗ myWP2_loop Post) :
    forall n, Inv n -∗ myWP2_loop Post.
  Proof.
    apply (myWP2_loop_induction Inv Post).
    - exact Hstep.
    - iIntros "H". iApply (myWP2_loop_bind Out Post with "[] [H]").
      + iApply Hcont.
      + iApply Hexit. iExact "H".
  Qed.
```

### lines 659-692 (asn_regidx_pts_inst)

```coq
  (* A cut hands the next segment a postcondition interpreted at the valuation
     the PREVIOUS segment ran under -- extended with "an", and generally with a
     different counter -- while the next segment's precondition wants its own
     valuation.  MEASURED 2026-09-10, on segment G's body cut: `iFrame` DOES
     match the generated register block (0.6 s) and `minimal_pre` (0.8 s)
     across that change on its own, because for those the two iProps are
     convertible.  So do NOT reach for a lemma there; the earlier claim that
     iFrame refuses them was wrong, and the two lemmas written for it
     (`gen_regs_at_inst`, `minimal_pre_inst`) were deleted unused.

     What iFrame genuinely CANNOT cross is a register whose VALUE changed --
     the thing a segment is for.  That is this lemma, and its premise is
     exactly the arithmetic the segment did.

     PREFER NOT TO NEED IT (2026-09-11).  A postcondition that BINDS a fresh
     variable and states the change as a PURE equation --
     `asn.exist "k2" (T4 |-> term_var "k2" ∗ formula (k2 = dvdec k) ∗ …)` --
     keeps the spatial half DATA, so it frames like any other cut, and reduces
     the arithmetic to `destruct`/`subst`/`rewrite` on a hypothesis. Measured on
     segment G: the `asn_regidx_pts_inst` rewrite and BOTH written-out
     valuations disappear (ZZMladDvLoop2.v 202 -> 196), the VC still discharges,
     and this lemma is now referenced by NO call site. Keep it as the fallback
     for a post that cannot be restructured; reach for the fresh variable
     first. *)
  Lemma asn_regidx_pts_inst {R1 R2 : LCtx} (r : RegIdx)
    (t1 : Term R1 ty_xlenbits) (t2 : Term R2 ty_xlenbits)
    (i1 : Valuation R1) (i2 : Valuation R2)
    (H : inst (T := fun Σ => Term Σ ty_xlenbits) t1 i1
         = inst (T := fun Σ => Term Σ ty_xlenbits) t2 i2) :
    asn.interpret (asn_regidx_pts r t1) i1 ⊣⊢ asn.interpret (asn_regidx_pts r t2) i2.
  Proof.
    unfold asn_regidx_pts.
    destruct (reg_convert r); cbn; [rewrite H |]; reflexivity.
  Qed.
```

### lines 708-737 (loop_invariant)

```coq
  (* THE LOOP INVARIANT.  Generated: the counter pinned at `ls_at n` (via the
     caller's valuation family), the frame, and the four ambient resources
     every segment carries.

     `iotaf` is a FAMILY of valuations, one per trip: the context is the
     loop's own, so only the caller knows how its variables move.  For a
     counted loop with a fixed footprint only the counter changes; for a loop
     walking a pointer, the pointer's variable moves too, and THAT is how a
     sliding footprint is expressed -- the contract stays trip-independent
     (it is verified once and used at every trip), while the invariant
     instantiates the moving variables per trip.

     `Fr` is what the loop never touches, and it is opaque.

     `P` is a pure side condition carried per trip.  It is NOT decoration:
     a counter's no-wrap bound (`ls_at n + 1 < 2^32`) holds only below 2^32,
     while seg_loop's step is quantified over ALL n, so without somewhere to
     put it the step is unprovable.  The hand-written dvInvN carried exactly
     this.  The caller also supplies P (S n) -> P n, which is immediate for a
     bound that shrinks with the counter. *)
  Definition loop_invariant {R : LCtx} (ls : LoopSpec R)
      (iotaf : nat -> Valuation R) (q : bv xlenbits)
      (Fr : nat -> iProp Σ) (Instrs : iProp Σ) (P : nat -> Prop) (n : nat)
      : iProp Σ :=
    ( bi_pure (P n)
      ∗ asn.interpret (gen_loop_at_head ls)
        ((iotaf n).["a"∷ty_xlenbits ↦ ty.SyncVal q])
      ∗ Fr n ∗ pc ↦ᵣ ty.SyncVal q
      ∗ (bi_exist (fun v => nextpc ↦ᵣ v))
      ∗ Instrs )%I.
```

### lines 741-754 (loop_instr_block)

```coq
  (* ---- THE LOOP'S OWN CODE ------------------------------------------------

     A loop owns ITS OWN instructions and nothing else (2026-09-25,
     PLAN-self-contained-segments.md).  This used to be the whole HOST
     program's instruction block, and a `LoopPlace` record (host base, host
     extent, head = host base + 4*first_instr, two (since deleted)
     seg_placement_ok facts)
     said where the host had put the loop.  None of that is the loop's
     business: the only placement fact a loop still needs is that its own
     code fits in memory (`Hfit` below), and handing instruction ownership
     over at a cut is the caller's -- see loop_enter_from_seg's span swap. *)
  Definition loop_instr_block {R : LCtx} (words : bv xlenbits -> bv word) (ls : LoopSpec R) : iProp Σ :=
    ptsto_instrs_w words
      (instrs_of_list (@bv.of_N xlenbits (loop_head_addr ls)) (strip (loop_code ls))).
```

### lines 756-840 (loop_one_trip)

```coq
  (* ---- ONE TRIP, EITHER KIND (A3) ----------------------------------------

     loop_body_trip and loop_final_trip used to be two ~40-line lemmas differing only in
     the guard, the target, the valuation and the continuation -- everything
     else, including the two faith arguments and the whole HPre bullet, was
     duplicated verbatim.  Since A3 made a loop's contract an ordinary
     gen_seg_contract, they are ONE lemma parameterised by exactly those four
     things, and both are corollaries below.

     What the caller supplies is the loop's own content:
       Hpl : the valuation pins the code base (reflexivity in practice, since
             a caller's iota maps "q" to a literal).  The "a"-context version
             is no longer a second premise -- C4 made it follow by
             inst_loop_base_pre;
       Hg  : the branch decision holds at this trip -- one arithmetic fact;
       HOut: what to do with the segment's exit state. *)
  Lemma loop_one_trip {R : LCtx} (words : bv xlenbits -> bv word) (ls : LoopSpec R)
      (* the loop's own code fits in memory -- the ONLY placement fact left *)
      (Hfit : seg_fits_memory (loop_head_addr ls) (loop_code_extent ls))
      (g : Term (R ▻ "a"∷ty_xlenbits) ty_xlenbits -> Formula (R ▻ "a"∷ty_xlenbits))
      (target : N)
      (post : Assertion (R ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits))
      (i : Valuation R) (F Out : iProp Σ)
      (* the loop's contract is valid (sealed, PLAN-valid-blk-annot Phase 4) *)
      (Hc  : ValidCFGVerifierContract (gen_loop_contract ls g target post))
      (Hpl : inst (T := fun Σ => Term Σ ty_xlenbits) (loop_base ls) i
             = ty.SyncVal (@bv.of_N xlenbits (loop_head_addr ls)))
      (Hg  : instprop (g (counter_after_step (loop_counter_step ls) (loop_counter_pre ls)))
               (i.["a"∷ty_xlenbits ↦ ty.SyncVal (@bv.of_N xlenbits (loop_head_addr ls))]))
      (HOut : F ∗ seg_exit_state words (gen_loop_contract ls g target post) i
                    (@bv.of_N xlenbits (loop_head_addr ls)) (strip (loop_code ls))
                    (@bv.of_N xlenbits (loop_head_addr ls))
                    (seg_addr (loop_head_addr ls) target)
              -∗ Out) :
    asn.interpret (gen_loop_at_head ls)
      (i.["a"∷ty_xlenbits ↦ ty.SyncVal (@bv.of_N xlenbits (loop_head_addr ls))])
    ∗ F ∗ pc ↦ᵣ ty.SyncVal (@bv.of_N xlenbits (loop_head_addr ls))
    ∗ (bi_exist (fun v => nextpc ↦ᵣ v))
    ∗ loop_instr_block words ls
    -∗ myWP2_loop Out.
  Proof.
    (* The loop's own code, at its own head: the placement is the bare code
       base, so Hpl IS the placement fact and containment is reflexivity. *)
    assert (Hfit' : (bv.bin (@bv.of_N xlenbits (loop_head_addr ls))
                     + 4 * N.of_nat (length (strip (loop_code ls))) < bv.exp2 xlenbits)%N).
    { rewrite strip_length.
      refine (seg_fits_rep _ (loop_code_extent ls) (loop_code ls) _ Hfit).
      unfold loop_code_extent. rewrite strip_length. lia. }
    assert (Hef : etable_rel (w := wlctx R)
                    (ty.SyncVal (seg_addr (loop_head_addr ls) target))
                    (cfg_exit (gen_loop_contract ls g target post)) i)
      by exact (seg_exit_table_ok (loop_base ls) i (loop_head_addr ls) target Hpl).
    iIntros "H".
    iApply (seg_run_single_exit words (gen_loop_contract ls g target post) i
             (@bv.of_N xlenbits (loop_head_addr ls)) (strip (loop_code ls))
             (@bv.of_N xlenbits (loop_head_addr ls)) F (loop_head_addr ls) target
             Hc (@bv.of_N xlenbits (loop_head_addr ls)) Hpl Hfit' ltac:(reflexivity)
             Hef with "H").
    - (* HPre: the invariant IS the precondition minus the branch decision and
         the pc equation, at the SAME valuation.  Since A3 the two orders
         differ (gen_seg_contract puts the code bound second and the registers
         last), so this is an iFrame over the pieces rather than one iFrame of
         a single conjunct. *)
      unfold seg_entry, extend_to_minimal_pre, loop_instr_block,
        gen_loop_at_head, gen_loop_state, gen_loop_frame_pre, loop_all_bounds_pre.
      iIntros "(H & HF & Hpc & Hnpc & Hinstrs)".
      iSplitL "HF"; [ iFrame |].
      iSplitR "Hpc Hnpc Hinstrs"; [| iFrame].
      cbn [cfg_precondition gen_loop_contract gen_seg_contract gen_seg_contract_at gen_loop_contract_pre
           gen_loop_bounds List.fold_right asn.interpret].
      rewrite asn_canon_interp.
      cbn [gen_loop_contract_pre gen_loop_bounds List.fold_right asn.interpret].
      unfold asn_pc_eq; cbn [asn.interpret].
      unfold gen_base_bound.
      iDestruct "H" as "((Hk & Hsl & (Hbq & Hbs) & Hregs & Hex) & Hmin)".
      iFrame "Hk Hsl Hbq Hbs Hregs Hex Hmin".
      (* what is left is the two PURE conjuncts the invariant does not carry:
         the pc equation and the branch decision. *)
      iSplit; [iPureIntro | iSplit; [iPureIntro; exact Hg | done]].
      (* `-[loop_base_pre]` for the same reason the latch lemmas need it: with ls a
         variable, cbn unfolds the C4 accessor and inst_loop_base_pre stops matching. *)
      cbn -[loop_base_pre]. split; [| exact I].
      rewrite (eq_trans (inst_loop_base_pre ls i _) Hpl). reflexivity.
    - exact HOut.
  Qed.
```

### lines 842-885 (loop_body_trip)

```coq
  (* ---- THE TWO KINDS, AS COROLLARIES --------------------------------------

     The BODY trip: guard holds, back edge to offset 0, and the continuation is
     the next trip's invariant.  `Htrans` is where a sliding footprint lives:
     the contract is trip-independent, and iotaf moves the pointers. *)
  Lemma loop_body_trip {R : LCtx} (words : bv xlenbits -> bv word) (ls : LoopSpec R) (Hfit : seg_fits_memory (loop_head_addr ls) (loop_code_extent ls))
      (Fr : nat -> iProp Σ) (iotaf : nat -> Valuation R) (P : nat -> Prop)
      (n : nat)
      (HPm : P (S n) -> P n)
      (Hc  : ValidCFGVerifierContract (loop_body_contract ls))
      (Hpl : inst (T := fun Σ => Term Σ ty_xlenbits) (loop_base ls) (iotaf (S n))
             = ty.SyncVal (@bv.of_N xlenbits (loop_head_addr ls)))
      (Hg  : P (S n) ->
             instprop (loop_guard ls (counter_after_step (loop_counter_step ls) (loop_counter_pre ls)))
               ((iotaf (S n)).["a"∷ty_xlenbits
                  ↦ ty.SyncVal (@bv.of_N xlenbits (loop_head_addr ls))]))
      (Htrans : P (S n) ->
         asn.interpret (cfg_postcondition (loop_body_contract ls))
           (((iotaf (S n)).["a"∷ty_xlenbits
               ↦ ty.SyncVal (@bv.of_N xlenbits (loop_head_addr ls))])
              .["an"∷ty_xlenbits ↦ ty.SyncVal (@bv.of_N xlenbits (loop_head_addr ls))])
         ∗ Fr (S n)
         ⊢ asn.interpret (gen_loop_at_head ls)
             ((iotaf n).["a"∷ty_xlenbits
                ↦ ty.SyncVal (@bv.of_N xlenbits (loop_head_addr ls))])
           ∗ Fr n) :
    loop_invariant ls iotaf (@bv.of_N xlenbits (loop_head_addr ls)) Fr (loop_instr_block words ls) P (S n)
    -∗ myWP2_loop (loop_invariant ls iotaf (@bv.of_N xlenbits (loop_head_addr ls)) Fr
                     (loop_instr_block words ls) P n).
  Proof.
    (* Peel the pure side condition FIRST: the two bullets of loop_one_trip are
       separate goals, so an iIntros inside HOut would not scope over it, and
       HOut is where P n has to be re-established. *)
    unfold loop_invariant at 1.
    iIntros "(%HP & H)".
    iApply (loop_one_trip words ls Hfit (loop_guard ls) 0%N (gen_loop_contract_post ls) (iotaf (S n))
             (Fr (S n)) _ Hc Hpl (Hg HP) with "H").
    unfold loop_invariant, seg_exit_state.
    rewrite seg_addr_0.
    iIntros "(HF & Hpc & Hnpc & Hinstrs & Hpost)".
    iSplit; [iPureIntro; exact (HPm HP) |].
    iDestruct ((Htrans HP) with "[$Hpost $HF]") as "(Hwin & HFn)".
    iFrame.
  Qed.
```

### lines 887-913 (loop_final_trip)

```coq
  (* The EXIT trip: the exit guard holds, the target is the fall-through, and
     `Out` is whatever the caller hands the next segment -- the cut out of the
     loop, and genuine specification. *)
  Lemma loop_final_trip {R : LCtx} (words : bv xlenbits -> bv word) (ls : LoopSpec R)
      (post : Assertion (R ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits))
      (Hfit : seg_fits_memory (loop_head_addr ls) (loop_code_extent ls)) (Fr : nat -> iProp Σ) (Out : iProp Σ)
      (iotaf : nat -> Valuation R)
      (P : nat -> Prop) (HP0 : P 0)
      (Hc  : ValidCFGVerifierContract (loop_final_contract ls post))
      (Hpl : inst (T := fun Σ => Term Σ ty_xlenbits) (loop_base ls) (iotaf 0)
             = ty.SyncVal (@bv.of_N xlenbits (loop_head_addr ls)))
      (Hg  : instprop (loop_exit_guard ls (counter_after_step (loop_counter_step ls) (loop_counter_pre ls)))
               ((iotaf 0).["a"∷ty_xlenbits
                  ↦ ty.SyncVal (@bv.of_N xlenbits (loop_head_addr ls))]))
      (HOut : Fr 0 ∗ seg_exit_state words (loop_final_contract ls post) (iotaf 0)
                     (@bv.of_N xlenbits (loop_head_addr ls)) (strip (loop_code ls))
                     (@bv.of_N xlenbits (loop_head_addr ls))
                     (seg_addr (loop_head_addr ls) (loop_exit_off ls))
              -∗ Out) :
    loop_invariant ls iotaf (@bv.of_N xlenbits (loop_head_addr ls)) Fr (loop_instr_block words ls) P 0
    -∗ myWP2_loop Out.
  Proof.
    unfold loop_invariant at 1.
    iIntros "(%HP & H)".
    iApply (loop_one_trip words ls Hfit (loop_exit_guard ls) (loop_exit_off ls) post (iotaf 0)
             (Fr 0) Out Hc Hpl Hg HOut with "H").
  Qed.
```

### lines 915-938 (loop_entry_obligation)

```coq
  (* ---- ENTERING A LOOP (D3) ----------------------------------------------

     The mirror of loop_final_trip.  loop_final_trip turns the loop's last trip into a
     `seg_exit_state` for whatever follows; this turns a PREDECESSOR's
     `seg_exit_state` into the loop's invariant, which is what `seg_then` needs to
     put a segment and a loop in sequence.  Until this existed, nothing in the
     tree entered a loop at all -- `seg_exit_state` appeared only as a loop's
     output.

     NOTE THE TWO CONTEXTS.  The predecessor lives at its own S (muladd's
     segments are all at `["p"]`) while the loop lives at R (its pointers and
     its code base).  They are related only through the two VALUATIONS, j and
     `iota n`, which is why the assertion-level obligation below is stated
     across both and cannot be a re-indexing the way the back edge is. *)
  Definition loop_entry_obligation {R S : LCtx} (ls : LoopSpec R)
      (c : @CFGVerifierContract S) (j : Valuation S) (a q : bv xlenbits)
      (iota : nat -> Valuation R) (Fin : iProp Σ) (Fr : nat -> iProp Σ)
      (n : nat) : Prop :=
    asn.interpret (cfg_postcondition c)
      ((j.["a"∷ty_xlenbits ↦ ty.SyncVal a]).["an"∷ty_xlenbits ↦ ty.SyncVal q])
    ∗ Fin
    ⊢ asn.interpret (gen_loop_at_head ls)
        ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q])
      ∗ Fr n.
```

### lines 940-971 (loop_enter_from_seg)

```coq
  (* `v` is taken as a parameter with a proof rather than fixed at
     `bv.of_N (loop_head_addr ls)`, because what a caller HAS is whatever seg_run_single_exit
     handed back -- `seg_addr ia t` for the predecessor's own base and target.
     Hv is then `f_equal; lia`, or reflexivity when both are literals. *)
  Lemma loop_enter_from_seg {R S : LCtx} (words : bv xlenbits -> bv word) (ls : LoopSpec R)
      (c : @CFGVerifierContract S) (j : Valuation S) (a v : bv xlenbits)
      (* the PREDECESSOR's own code and load address -- it is self-contained,
         so what it hands back is its own instruction span, not the loop's *)
      (Lp : list AST) (cp : bv xlenbits)
      (iota : nat -> Valuation R) (Fin Fin' : iProp Σ) (Fr : nat -> iProp Σ)
      (P : nat -> Prop) (n : nat)
      (Hv : v = @bv.of_N xlenbits (loop_head_addr ls))
      (HP : P n)
      (* THE SPAN SWAP -- the one place where "where does this loop sit next
         to its predecessor" is stated.  The predecessor returns ITS code; the
         caller's frame supplies the LOOP's code and keeps the predecessor's.
         For two pieces of one program this is ptsto_instrs_w_split on the
         program's instruction block. *)
      (Hswap : Fin ∗ ptsto_instrs_w words
                       (instrs_of_list cp Lp)
               ⊢ Fin' ∗ loop_instr_block words ls)
      (Hent : loop_entry_obligation ls c j a (@bv.of_N xlenbits (loop_head_addr ls)) iota Fin' Fr n) :
    Fin ∗ seg_exit_state words c j a Lp cp v
    ⊢ loop_invariant ls iota (@bv.of_N xlenbits (loop_head_addr ls)) Fr (loop_instr_block words ls) P n.
  Proof.
    subst v. unfold seg_exit_state, loop_invariant.
    iIntros "(HF & Hpc & Hnpc & Hinstrs & Hpost)".
    iDestruct (Hswap with "[$HF $Hinstrs]") as "(HF & Hinstrs)".
    iSplit; [iPureIntro; exact HP |].
    iDestruct (Hent with "[$Hpost $HF]") as "(Hwin & HFn)".
    iFrame.
  Qed.
```

### lines 1003-1025 (loop_entry_by_subst)

```coq
  Lemma loop_entry_by_subst {R S : LCtx} (ls : LoopSpec R)
      (c : @CFGVerifierContract S)
      (ζ : Sub (R ▻ "a"∷ty_xlenbits)
               (S ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits))
      (Rest : Assertion (S ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits))
      (j : Valuation S) (a q : bv xlenbits)
      (iota : nat -> Valuation R) (Fin : iProp Σ) (Fr : nat -> iProp Σ) (n : nat)
      (* `asn.sep`, not `_ ∗ _`: this file does not import asn.notations,
         and the iProp `∗` it does have is a different scope. *)
      (Hpost : cfg_postcondition c = asn.sep (subst (gen_loop_at_head ls) ζ) Rest)
      (Hval : inst ζ (((j.["a"∷ty_xlenbits ↦ ty.SyncVal a])
                         .["an"∷ty_xlenbits ↦ ty.SyncVal q]))
              = (iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q])
      (Hfr : asn.interpret Rest ((j.["a"∷ty_xlenbits ↦ ty.SyncVal a])
                                   .["an"∷ty_xlenbits ↦ ty.SyncVal q]) ∗ Fin
             ⊢ Fr n) :
    loop_entry_obligation ls c j a q iota Fin Fr n.
  Proof.
    unfold loop_entry_obligation. rewrite Hpost.
    cbn [asn.interpret]. rewrite asn.interpret_subst. rewrite Hval.
    iIntros "((Hwin & Hrest) & HF)". iFrame "Hwin".
    iApply Hfr. iFrame.
  Qed.
```

### lines 1027-1053 (seg_then_loop)

```coq
  (* Segment THEN loop, in one step: run the predecessor, land in the loop,
     run the loop.  This is `seg_then` with the cut assertion filled in, and it
     is the shape a chain into a loop actually wants. *)
  Lemma seg_then_loop {R S : LCtx} (words : bv xlenbits -> bv word) (ls : LoopSpec R)
      (c : @CFGVerifierContract S) (j : Valuation S) (a v : bv xlenbits)
      (Lp : list AST) (cp : bv xlenbits)
      (iota : nat -> Valuation R) (Fin Fin' : iProp Σ) (Fr : nat -> iProp Σ)
      (P : nat -> Prop) (n : nat) (Pre Post : iProp Σ)
      (Hv : v = @bv.of_N xlenbits (loop_head_addr ls))
      (HP : P n)
      (Hswap : Fin ∗ ptsto_instrs_w words
                       (instrs_of_list cp Lp)
               ⊢ Fin' ∗ loop_instr_block words ls)
      (Hent : loop_entry_obligation ls c j a (@bv.of_N xlenbits (loop_head_addr ls)) iota Fin' Fr n)
      (Hpred : Pre -∗ myWP2_loop (Fin ∗ seg_exit_state words c j a Lp cp v))
      (Hloop : loop_invariant ls iota (@bv.of_N xlenbits (loop_head_addr ls)) Fr
                 (loop_instr_block words ls) P n
               -∗ myWP2_loop Post) :
    Pre -∗ myWP2_loop Post.
  Proof.
    apply (seg_then Pre (Fin ∗ seg_exit_state words c j a Lp cp v) Post Hpred).
    iIntros "H".
    iApply Hloop.
    iApply (loop_enter_from_seg words ls c j a v Lp cp iota Fin Fin' Fr P n
              Hv HP Hswap Hent).
    iExact "H".
  Qed.
```

### lines 1058-1080 (loop_by_induction)

```coq
  (* seg_loop, instantiated.  Given a step for every trip and an exit, the
     loop runs to its continuation. *)
  Lemma loop_by_induction {R : LCtx} (words : bv xlenbits -> bv word) (ls : LoopSpec R)
      (Fr : nat -> iProp Σ) (Out Post : iProp Σ)
      (iotaf : nat -> Valuation R) (P : nat -> Prop)
      (Hstep : forall n,
         loop_invariant ls iotaf (@bv.of_N xlenbits (loop_head_addr ls)) Fr
           (loop_instr_block words ls)
           P (S n)
         -∗ myWP2_loop (loop_invariant ls iotaf (@bv.of_N xlenbits (loop_head_addr ls)) Fr
              (loop_instr_block words ls) P n))
      (Hexit :
         loop_invariant ls iotaf (@bv.of_N xlenbits (loop_head_addr ls)) Fr
           (loop_instr_block words ls)
           P 0
         -∗ myWP2_loop Out)
      (Hcont : Out -∗ myWP2_loop Post) :
    forall n,
      loop_invariant ls iotaf (@bv.of_N xlenbits (loop_head_addr ls)) Fr
        (loop_instr_block words ls)
        P n
      -∗ myWP2_loop Post.
  Proof. apply (seg_loop _ Out Post Hstep Hexit Hcont). Qed.
```

### lines 1082-1143 (loop_counter_transfer)

```coq
  (* ---- THE TRANSFER, GENERICALLY ----------------------------------------

     `loop_body_trip`'s `Htrans` -- one trip's postcondition establishes the next
     trip's invariant -- is the same four moves for every counted loop: open
     the post's counter existential, kill the NonSyncVal branch (the counter
     is public, so `secLeak` refutes it), rewrite the machine's step, and
     frame.  Only two things are the loop's own, and they are the hypotheses:

       Hstep  : the counter's arithmetic (bv_of_N_wrap_dec for a decrement,
                eq_sym (bv.of_N_add ..) for an increment);
       Hframe : the frame at trip S n implies the frame at trip n.  For a
                loop whose footprint does not move this is `iIntros; iFrame`;
                for a pointer walk it is where the SLIDING WINDOW lives, and
                it is genuine specification.

     Hk/Hkn read the counter off the two valuations.  Hk quantifies over the
     existential's witness because `loop_counter_post_ex` sits under the post's binder;
     in practice it does not mention "c" and the caller passes `fun _ => _`. *)
  Lemma loop_counter_transfer {R : LCtx} (ls : LoopSpec R) (iS iN : Valuation R)
    (q : bv xlenbits) (kv w : N) (FS Fn : iProp Σ)
    (Hk : forall x : ty.RelVal ty_xlenbits,
            inst (T := fun Σ => Term Σ ty_xlenbits) (loop_counter_post_ex ls)
              (((iS.["a"∷ty_xlenbits ↦ ty.SyncVal q]).["an"∷ty_xlenbits ↦ ty.SyncVal q])
                 .["c"∷ty_xlenbits ↦ x])
            = ty.SyncVal (@bv.of_N xlenbits kv))
    (Hstep : bv.add (@bv.of_N xlenbits kv) (loop_counter_step ls) = @bv.of_N xlenbits w)
    (Hkn : inst (T := fun Σ => Term Σ ty_xlenbits) (loop_counter_pre ls)
             (iN.["a"∷ty_xlenbits ↦ ty.SyncVal q])
           = ty.SyncVal (@bv.of_N xlenbits w))
    (Hframe : asn.interpret (gen_loop_frame_post ls)
                ((iS.["a"∷ty_xlenbits ↦ ty.SyncVal q]).["an"∷ty_xlenbits ↦ ty.SyncVal q])
              ∗ FS
              ⊢ asn.interpret (gen_loop_frame_pre ls) (iN.["a"∷ty_xlenbits ↦ ty.SyncVal q])
                ∗ Fn) :
    asn.interpret (cfg_postcondition (loop_body_contract ls))
      ((iS.["a"∷ty_xlenbits ↦ ty.SyncVal q]).["an"∷ty_xlenbits ↦ ty.SyncVal q])
    ∗ FS
    ⊢ asn.interpret (gen_loop_at_head ls) (iN.["a"∷ty_xlenbits ↦ ty.SyncVal q]) ∗ Fn.
  Proof.
    cbn [cfg_postcondition loop_body_contract gen_loop_contract gen_seg_contract gen_seg_contract_at].
    rewrite asn_canon_interp. cbn [asn.interpret].
    unfold gen_loop_at_head, gen_loop_state, gen_loop_contract_post.
    iIntros "(((Hex & Hfr) & Hmin) & HFS)".
    iDestruct "Hex" as (v) "(Hc & (%Heq & _) & (%Hsl & _))".
    destruct v as [w' r']; hnf in Hsl; cbn in Hsl; subst r'.
    cbn -[loop_counter_post_ex] in Heq. rewrite (Hk (ty.SyncVal w')) in Heq. cbn in Heq.
    rewrite Hstep in Heq. destruct Heq as [Heq _]. subst w'.
    cbn [asn.interpret].
    assert (Hc2 : inst (T := fun Σ => Term Σ ty_xlenbits) (term_var "c")
                    (((iS.["a"∷ty_xlenbits ↦ ty.SyncVal q]).["an"∷ty_xlenbits ↦ ty.SyncVal q])
                       .["c"∷ty_xlenbits ↦ ty.SyncVal (@bv.of_N xlenbits w)])
                  = inst (T := fun Σ => Term Σ ty_xlenbits) (loop_counter_pre ls)
                      (iN.["a"∷ty_xlenbits ↦ ty.SyncVal q]))
      by (cbn -[loop_counter_pre]; now rewrite Hkn).
    rewrite <- (asn_regidx_pts_inst (loop_counter_reg ls) (term_var "c") (loop_counter_pre ls) _ _ Hc2).
    iDestruct (Hframe with "[$Hfr $HFS]") as "(Hfr' & HFn)".
    iSplitR "HFn"; [| iExact "HFn"].
    iSplitR "Hmin"; [| iExact "Hmin"].
    iSplitL "Hc"; [iExact "Hc" |].
    iSplitR; [iPureIntro; cbn -[loop_counter_pre]; now rewrite Hkn |].
    iExact "Hfr'".
  Qed.
```

### lines 1145-1162 (loop_reservoir)

```coq
  (* ---- THE RESERVOIR -----------------------------------------------------

     An ARRAY loop cannot close its own back edge with a trip-independent
     frame: the body consumes the cell at the current pointer and the next
     trip needs the cell at the next one, which was never in the frame.  The
     reservoir is where the not-yet-reached cells live, and `loop_invariant`'s `Fr`
     is trip-indexed so that it can hold them.

     The definition avoids ALL binder machinery by a trick: the cells trip i
     needs are, by construction, `A` interpreted at trip i's own valuation --
     so the reservoir is just that assertion at every future trip, and peeling
     one off is `big_sepL`'s app lemma.  `A` is the CELL half of the loop's
     `loop_extra_pre`; the carried half (registers, pure facts) crosses the back
     edge in the frame as usual. *)
  Definition loop_reservoir {R : LCtx} (A : Assertion (R ▻ "a"∷ty_xlenbits))
      (iota : nat -> Valuation R) (q : bv xlenbits) (n : nat) : iProp Σ :=
    ([∗ list] i ∈ seq 0 n,
       asn.interpret A ((iota i).["a"∷ty_xlenbits ↦ ty.SyncVal q]))%I.
```

### lines 1164-1172 (loop_reservoir_peel)

```coq
  Lemma loop_reservoir_peel {R : LCtx} (A : Assertion (R ▻ "a"∷ty_xlenbits))
      (iota : nat -> Valuation R) (q : bv xlenbits) (n : nat) :
    loop_reservoir A iota q (S n)
    ⊣⊢ loop_reservoir A iota q n
        ∗ asn.interpret A ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q]).
  Proof.
    unfold loop_reservoir. rewrite seq_S. rewrite big_opL_app. cbn.
    now rewrite bi.sep_emp.
  Qed.
```

### lines 1174-1193 (gen_loop_bounds_intro)

```coq
  (* The whole bounds block of a frame, from a Forall of per-base facts --
     each of which is `loop_bound_le`.  Rebuilding the bounds is necessary
     rather than framing them across the back edge: a walking pointer's bound
     at trip n is NOT implied by its bound at trip S n. *)
  Lemma gen_loop_bounds_intro {R : LCtx} (bs : list (Term R ty_xlenbits * N))
      (ι : Valuation R)
      (H : List.Forall (fun b =>
             instprop (formula_relop bop.le
               (term_binop bop.plus (term_unop uop.unsigned (fst b))
                  (term_val ty.int (Z.of_N (snd b))))
               (term_val ty.int (Z.of_N lenAddr))) ι) bs) :
    ⊢ asn.interpret (gen_loop_bounds bs) ι.
  Proof.
    induction bs as [| b bs IH];
      cbn [gen_loop_bounds List.fold_right asn.interpret].
    - iSplit; [iPureIntro; cbn; split; reflexivity | done].
    - inversion H as [| ?? Hb Hbs]; subst.
      iSplitR; [iSplit; [iPureIntro; exact Hb | done] |].
      iApply IH. exact Hbs.
  Qed.
```

### lines 1195-1218 (asn_cell_inst)

```coq
  (* The MEMORY analogue of asn_regidx_pts_inst, which did not exist before
     2026-09-12 (it is what a sliding two-cell window needs when one cell
     CROSSES the back edge: the post holds it under one address term and
     binder name, the next trip's frame wants it under another).

     Note `@term_var _ x _ ctx.in_zero` rather than `term_var x`: with an
     abstract `x : string`, ctx.resolution cannot compute the In-proof, and
     writing the index explicitly is the whole fix. *)
  Lemma asn_cell_inst {R1 R2 : LCtx} (x1 x2 : string)
    (T1 : Term (R1 ▻ x1∷ty.bvec (bytes_per_word * byte)) ty_xlenbits)
    (T2 : Term (R2 ▻ x2∷ty.bvec (bytes_per_word * byte)) ty_xlenbits)
    (i1 : Valuation R1) (i2 : Valuation R2)
    (H : forall v : ty.RelVal (ty.bvec (bytes_per_word * byte)),
           inst (T := fun Σ => Term Σ ty_xlenbits) T1
             (i1.[x1∷ty.bvec (bytes_per_word * byte) ↦ v])
           = inst (T := fun Σ => Term Σ ty_xlenbits) T2
               (i2.[x2∷ty.bvec (bytes_per_word * byte) ↦ v])) :
    asn.interpret (asn.exist x1 (ty.bvec (bytes_per_word * byte))
                     (T1 ↦ₘ @term_var _ x1 _ ctx.in_zero)) i1
    ⊣⊢ asn.interpret (asn.exist x2 (ty.bvec (bytes_per_word * byte))
                        (T2 ↦ₘ @term_var _ x2 _ ctx.in_zero)) i2.
  Proof.
    cbn. apply bi.exist_proper. intros v. now rewrite (H v).
  Qed.
```

### lines 1220-1239 (loop_reg_shift)

```coq
  (* ---- THE TWO MOVES A FRAME PROOF MAKES --------------------------------

     Both are `*_inst` plus the arithmetic, packaged so that a call site says
     only WHAT THE TWO SIDES EVALUATE TO (as N) and why those are equal.  That
     is the whole content of "this register advanced by 4" / "this cell is the
     one the previous trip handed back". *)
  Lemma loop_reg_shift {R1 R2 : LCtx} (r : RegIdx)
    (t1 : Term R1 ty_xlenbits) (t2 : Term R2 ty_xlenbits)
    (i1 : Valuation R1) (i2 : Valuation R2) (x y : N)
    (H1 : inst (T := fun Σ => Term Σ ty_xlenbits) t1 i1
          = ty.SyncVal (@bv.of_N xlenbits x))
    (H2 : inst (T := fun Σ => Term Σ ty_xlenbits) t2 i2
          = ty.SyncVal (@bv.of_N xlenbits y))
    (Hxy : x = y) :
    asn.interpret (asn_regidx_pts r t1) i1
    ⊢ asn.interpret (asn_regidx_pts r t2) i2.
  Proof.
    apply bi.equiv_entails_1_1, (asn_regidx_pts_inst r t1 t2 i1 i2).
    rewrite H1. rewrite H2. now subst y.
  Qed.
```

### lines 1241-1259 (loop_cell_shift)

```coq
  Lemma loop_cell_shift {R1 R2 : LCtx} (x1 x2 : string)
    (T1 : Term (R1 ▻ x1∷ty.bvec (bytes_per_word * byte)) ty_xlenbits)
    (T2 : Term (R2 ▻ x2∷ty.bvec (bytes_per_word * byte)) ty_xlenbits)
    (i1 : Valuation R1) (i2 : Valuation R2) (x y : N)
    (H1 : forall v, inst (T := fun Σ => Term Σ ty_xlenbits) T1
                      (i1.[x1∷ty.bvec (bytes_per_word * byte) ↦ v])
                    = ty.SyncVal (@bv.of_N xlenbits x))
    (H2 : forall v, inst (T := fun Σ => Term Σ ty_xlenbits) T2
                      (i2.[x2∷ty.bvec (bytes_per_word * byte) ↦ v])
                    = ty.SyncVal (@bv.of_N xlenbits y))
    (Hxy : x = y) :
    asn.interpret (asn.exist x1 (ty.bvec (bytes_per_word * byte))
                     (T1 ↦ₘ @term_var _ x1 _ ctx.in_zero)) i1
    ⊢ asn.interpret (asn.exist x2 (ty.bvec (bytes_per_word * byte))
                        (T2 ↦ₘ @term_var _ x2 _ ctx.in_zero)) i2.
  Proof.
    apply bi.equiv_entails_1_1, (asn_cell_inst x1 x2 T1 T2 i1 i2).
    intros v. rewrite (H1 v). rewrite (H2 v). now subst y.
  Qed.
```

### lines 1261-1299 (gen_regs_at_inst)

```coq
  (* ---- THE WHOLE FRAME, STRUCTURALLY -------------------------------------

     A loop's frame is always `bounds ∗ regs ∗ extra`, and the first two are
     the SAME argument every time: the bounds are rebuilt from N-level facts,
     the register block crosses on its base's value.  Only `extra` is the
     loop's own.  This lemma says exactly that, so a per-loop frame proof is
     a Forall of bounds plus the extra entailment -- and nothing else.

     (`gen_regs_at_inst` was written once before, deleted as unused because
     `iFrame` crosses the register block at a CONCRETE call site.  Stating
     the step generically is what brings it back: over abstract valuations
     the two interpretations are no longer convertible.) *)
  Lemma gen_regs_at_inst {R1 R2 : LCtx} (b1 : Term R1 ty_xlenbits)
    (b2 : Term R2 ty_xlenbits) (i1 : Valuation R1) (i2 : Valuation R2)
    (specs : list reg_spec_rel)
    (Hb : inst (T := fun Σ => Term Σ ty_xlenbits) b1 i1
          = inst (T := fun Σ => Term Σ ty_xlenbits) b2 i2) :
    asn.interpret (gen_regs_at b1 specs) i1
    ⊣⊢ asn.interpret (gen_regs_at b2 specs) i2.
  Proof.
    induction specs as [| s specs IH];
      cbn [gen_regs_at List.fold_right asn.interpret].
    - reflexivity.
    - destruct s as [r sp]; destruct sp as [| |[v0|k]];
        cbn [gen_reg_asn_at asn.interpret].
      + apply bi.sep_proper; [| exact IH].
        cbn [asn.interpret];
          apply bi.exist_proper; intros v;
          unfold asn_regidx_pts; destruct (reg_convert r); cbn; reflexivity.
      + apply bi.sep_proper; [| exact IH].
        cbn [asn.interpret];
          apply bi.exist_proper; intros v;
          unfold asn_regidx_pts; destruct (reg_convert r); cbn; reflexivity.
      + apply bi.sep_proper; [| exact IH].
        unfold asn_regidx_pts; destruct (reg_convert r); cbn; reflexivity.
      + apply bi.sep_proper; [| exact IH].
        unfold asn_regidx_pts; destruct (reg_convert r); cbn;
          [now rewrite Hb | reflexivity].
  Qed.
```

### lines 1301-1331 (loop_frame_transfer)

```coq
  Lemma loop_frame_transfer {R : LCtx} (ls : LoopSpec R) (iS iN : Valuation R)
    (q : bv xlenbits) (FS Fn : iProp Σ)
    (Hq : inst (T := fun Σ => Term Σ ty_xlenbits) (loop_base_post ls)
            ((iS.["a"∷ty_xlenbits ↦ ty.SyncVal q]).["an"∷ty_xlenbits ↦ ty.SyncVal q])
          = inst (T := fun Σ => Term Σ ty_xlenbits) (loop_base_pre ls)
              (iN.["a"∷ty_xlenbits ↦ ty.SyncVal q]))
    (Hb : List.Forall (fun b =>
            instprop (formula_relop bop.le
              (term_binop bop.plus (term_unop uop.unsigned (fst b))
                 (term_val ty.int (Z.of_N (snd b))))
              (term_val ty.int (Z.of_N lenAddr)))
              (iN.["a"∷ty_xlenbits ↦ ty.SyncVal q])) (loop_all_bounds_pre ls))
    (Hex : asn.interpret (loop_extra_post ls)
             ((iS.["a"∷ty_xlenbits ↦ ty.SyncVal q]).["an"∷ty_xlenbits ↦ ty.SyncVal q])
           ∗ FS
           ⊢ asn.interpret (loop_extra_pre ls) (iN.["a"∷ty_xlenbits ↦ ty.SyncVal q]) ∗ Fn) :
    asn.interpret (gen_loop_frame_post ls)
      ((iS.["a"∷ty_xlenbits ↦ ty.SyncVal q]).["an"∷ty_xlenbits ↦ ty.SyncVal q])
    ∗ FS
    ⊢ asn.interpret (gen_loop_frame_pre ls) (iN.["a"∷ty_xlenbits ↦ ty.SyncVal q]) ∗ Fn.
  Proof.
    unfold gen_loop_frame_post, gen_loop_frame_pre. cbn [asn.interpret].
    iIntros "((_ & Hregs & Hex') & HFS)".
    iDestruct (Hex with "[$Hex' $HFS]") as "(Hea & HFn)".
    iSplitR "HFn"; [| iExact "HFn"].
    iSplitR; [iApply gen_loop_bounds_intro; exact Hb |].
    iSplitL "Hregs"; [| iExact "Hea"].
    iApply (bi.equiv_entails_1_1 _ _
              (gen_regs_at_inst (loop_base_post ls) (loop_base_pre ls) _ _ (loop_regs ls) Hq)).
    iExact "Hregs".
  Qed.
```

### lines 1333-1346 (loop_frame_obligation)

```coq
  (* ---- THE TWO OBLIGATIONS, NAMED ---------------------------------------

     What a caller proves per loop is exactly these two, and without a name
     each one's STATEMENT is a dozen lines of re-spelled valuation.  Same
     disease, same cure, as `dvInv` for the assembly block. *)
  Definition loop_frame_obligation {R : LCtx} (ls : LoopSpec R)
      (iota : nat -> Valuation R) (q : bv xlenbits) (Fr : nat -> iProp Σ)
      (n : nat) : Prop :=
    asn.interpret (gen_loop_frame_post ls)
      (((iota (S n)).["a"∷ty_xlenbits ↦ ty.SyncVal q]).["an"∷ty_xlenbits ↦ ty.SyncVal q])
    ∗ Fr (S n)
    ⊢ asn.interpret (gen_loop_frame_pre ls)
        ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q])
      ∗ Fr n.
```

### lines 1348-1356 (loop_back_edge)

```coq
  Definition loop_back_edge {R : LCtx} (ls : LoopSpec R)
      (iota : nat -> Valuation R) (q : bv xlenbits) (Fr : nat -> iProp Σ)
      (n : nat) : Prop :=
    asn.interpret (cfg_postcondition (loop_body_contract ls))
      (((iota (S n)).["a"∷ty_xlenbits ↦ ty.SyncVal q]).["an"∷ty_xlenbits ↦ ty.SyncVal q])
    ∗ Fr (S n)
    ⊢ asn.interpret (gen_loop_at_head ls)
        ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q])
      ∗ Fr n.
```

### lines 1358-1372 (loop_back_edge_frame)

```coq
  (* A loop's back edge does not care about resources it never touches, so an
     edge proved for one frame holds for that frame plus any constant carry.
     This is what lets a composition thread a predecessor's leftovers (spill
     slots, callee-saved blocks) through a loop whose own edge lemma was
     stated for the reservoir alone. *)
  Lemma loop_back_edge_frame {R : LCtx} (ls : LoopSpec R)
    (iota : nat -> Valuation R) (q : bv xlenbits) (Fr : nat -> iProp Σ)
    (C : iProp Σ) (n : nat) (H : loop_back_edge ls iota q Fr n) :
    loop_back_edge ls iota q (fun m => Fr m ∗ C)%I n.
  Proof.
    unfold loop_back_edge in *.
    iIntros "(Hpost & Hfr & Hc)".
    iDestruct (H with "[$Hpost $Hfr]") as "(Hwin & Hfn)".
    iFrame.
  Qed.
```

### lines 1388-1393 (walk_secLeak)

```coq
  Lemma walk_secLeak {R : LCtx} (v : string) (vIn : (v∷ty_xlenbits ∈ R)%katamaran)
    (i : Valuation R) (y : N)
    (Hy : inst (T := fun Σ => Term Σ ty_xlenbits) (@term_var _ v _ vIn) i
          = ty.SyncVal (@bv.of_N xlenbits y)) :
    instprop (formula_secLeak (@term_var _ v _ vIn)) i.
  Proof. cbn. cbn in Hy. rewrite Hy. reflexivity. Qed.
```

### lines 1395-1426 (gen_walk_step)

```coq
  Lemma gen_walk_step {R : LCtx} (ws : list (walk_reg R)) (iS iN : Valuation R)
    (q : bv xlenbits)
    (Hw : List.Forall (fun w => exists x : N,
            inst (T := fun Σ => Term Σ ty_xlenbits)
              (addr_off (@term_var _ (walk_var w) _ (ctx.in_succ (ctx.in_succ (walk_var_in w))))
                 (walk_step w))
              ((iS.["a"∷ty_xlenbits ↦ ty.SyncVal q]).["an"∷ty_xlenbits ↦ ty.SyncVal q])
            = ty.SyncVal (@bv.of_N xlenbits x)
         /\ inst (T := fun Σ => Term Σ ty_xlenbits)
              (@term_var _ (walk_var w) _ (ctx.in_succ (walk_var_in w)))
              (iN.["a"∷ty_xlenbits ↦ ty.SyncVal q])
            = ty.SyncVal (@bv.of_N xlenbits x)) ws) :
    asn.interpret (gen_walk_post ws)
      ((iS.["a"∷ty_xlenbits ↦ ty.SyncVal q]).["an"∷ty_xlenbits ↦ ty.SyncVal q])
    ⊢ asn.interpret (gen_walk_pre ws) (iN.["a"∷ty_xlenbits ↦ ty.SyncVal q]).
  Proof.
    induction ws as [| w ws IH]; cbn [gen_walk_post gen_walk_pre List.fold_right].
    - iIntros "_". iSplit; [iPureIntro; cbn; split; reflexivity | done].
    - inversion Hw as [| ?? Hh Ht]; subst.
      destruct Hh as (x & Hx & Hy).
      destruct (walk_is_public w); cbn [asn.interpret].
      + iIntros "(Hr & Hsl & Hrest)".
        iSplitL "Hr";
          [ iApply (loop_reg_shift (walk_register w) _ _ _ _ x x Hx Hy eq_refl); iExact "Hr" |].
        iSplitR;
          [ iSplit; [ iPureIntro; exact (walk_secLeak _ _ _ x Hy) | done ] |].
        iApply (IH Ht). iExact "Hrest".
      + iIntros "(Hr & Hrest)".
        iSplitL "Hr";
          [ iApply (loop_reg_shift (walk_register w) _ _ _ _ x x Hx Hy eq_refl); iExact "Hr" |].
        iApply (IH Ht). iExact "Hrest".
  Qed.
```

### lines 1428-1438 (gen_pures_interp)

```coq
  Lemma gen_pures_interp {R : LCtx} (fs : list (Formula (R ▻ "a"∷ty_xlenbits)))
    (tail : Assertion (R ▻ "a"∷ty_xlenbits)) (i : Valuation (R ▻ "a"∷ty_xlenbits))
    (Hf : List.Forall (fun f => instprop f i) fs) :
    asn.interpret tail i ⊢ asn.interpret (gen_pures fs tail) i.
  Proof.
    induction fs as [| f fs IH]; cbn [gen_pures List.fold_right asn.interpret].
    - auto.
    - inversion Hf as [| ?? Hh Ht]; subst.
      iIntros "H". iSplitR; [iSplit; [iPureIntro; exact Hh | done] |].
      iApply (IH Ht). iExact "H".
  Qed.
```

### lines 1440-1469 (loop_extra_transfer)

```coq
  Lemma loop_extra_transfer {R : LCtx} (ws : list (walk_reg R))
    (fs : list (Formula (R ▻ "a"∷ty_xlenbits))) (cs : list (cell_spec R))
    (iS iN : Valuation R) (q : bv xlenbits) (FS Fn : iProp Σ)
    (Hw : List.Forall (fun w => exists x : N,
            inst (T := fun Σ => Term Σ ty_xlenbits)
              (addr_off (@term_var _ (walk_var w) _ (ctx.in_succ (ctx.in_succ (walk_var_in w))))
                 (walk_step w))
              ((iS.["a"∷ty_xlenbits ↦ ty.SyncVal q]).["an"∷ty_xlenbits ↦ ty.SyncVal q])
            = ty.SyncVal (@bv.of_N xlenbits x)
         /\ inst (T := fun Σ => Term Σ ty_xlenbits)
              (@term_var _ (walk_var w) _ (ctx.in_succ (walk_var_in w)))
              (iN.["a"∷ty_xlenbits ↦ ty.SyncVal q])
            = ty.SyncVal (@bv.of_N xlenbits x)) ws)
    (Hf : List.Forall (fun f => instprop f (iN.["a"∷ty_xlenbits ↦ ty.SyncVal q])) fs)
    (Hc : asn.interpret (gen_cells_post cs)
            ((iS.["a"∷ty_xlenbits ↦ ty.SyncVal q]).["an"∷ty_xlenbits ↦ ty.SyncVal q])
          ∗ FS
          ⊢ asn.interpret (gen_cells_pre cs) (iN.["a"∷ty_xlenbits ↦ ty.SyncVal q]) ∗ Fn) :
    asn.interpret (gen_extra_post ws cs)
      ((iS.["a"∷ty_xlenbits ↦ ty.SyncVal q]).["an"∷ty_xlenbits ↦ ty.SyncVal q])
    ∗ FS
    ⊢ asn.interpret (gen_extra_pre ws fs cs) (iN.["a"∷ty_xlenbits ↦ ty.SyncVal q]) ∗ Fn.
  Proof.
    unfold gen_extra_post, gen_extra_pre. cbn [asn.interpret].
    iIntros "((Hw' & Hc') & HFS)".
    iDestruct (Hc with "[$Hc' $HFS]") as "(Hca & HFn)".
    iSplitR "HFn"; [| iExact "HFn"].
    iSplitL "Hw'"; [ iApply (gen_walk_step ws iS iN q Hw); iExact "Hw'" |].
    iApply (gen_pures_interp fs (gen_cells_pre cs) _ Hf). iExact "Hca".
  Qed.
```

### lines 1471-1492 (loop_completed)

```coq
  (* ---- WHAT THE LOOP HAS ALREADY DONE ------------------------------------

     `loop_reservoir` is the RESERVOIR: the trips the loop has not reached yet.  At
     trip 0 it is `emp`, which is why every loop so far simply DROPPED the
     cells it wrote -- each `_trans_closed`'s cell trade discards them
     (`iIntros "(_ & ...)"`).  Harmless for a loop nobody reads afterwards,
     fatal for one whose whole point is the array it writes.

     `loop_completed` is the other half: the trips it HAS run, from `lo` up to the
     total count `hi`.  A caller that wants the array back uses

       Fr n := loop_reservoir A iota q n ∗ loop_completed A iota q n N

     and the per-trip trade becomes "move one cell across" instead of "drop
     it".  NOTHING in loop_invariant/loop_runs changes: `Fr` was always an arbitrary
     `nat -> iProp`, and `loop_runs`'s `HOut` already hands `Fr 0` back.  At
     entry (n = N) the done block is `seq (S N) 0` = emp; at exit (n = 0) it
     is trips 1..N, which is every trip the body ran. *)
  Definition loop_completed {R : LCtx} (A : Assertion (R ▻ "a"∷ty_xlenbits))
      (iota : nat -> Valuation R) (q : bv xlenbits) (lo hi : nat) : iProp Σ :=
    ([∗ list] i ∈ seq (S lo) (hi - lo),
       asn.interpret A ((iota i).["a"∷ty_xlenbits ↦ ty.SyncVal q]))%I.
```

### lines 1494-1506 (loop_completed_push)

```coq
  (* The mirror of `loop_reservoir_peel`, peeling the OTHER end: the trip just
     finished is the FIRST entry of the done block, not the last. *)
  Lemma loop_completed_push {R : LCtx} (A : Assertion (R ▻ "a"∷ty_xlenbits))
      (iota : nat -> Valuation R) (q : bv xlenbits) (n N : nat)
      (H : (n < N)%nat) :
    loop_completed A iota q n N
    ⊣⊢ asn.interpret A ((iota (S n)).["a"∷ty_xlenbits ↦ ty.SyncVal q])
        ∗ loop_completed A iota q (S n) N.
  Proof.
    unfold loop_completed.
    replace (N - n)%nat with (S (N - S n)) by lia.
    cbn [seq]. now rewrite big_sepL_cons.
  Qed.
```

### lines 1508-1534 (gen_cells_drop_exit_pc)

```coq
  (* The `_an` and `_a` cell blocks differ by exactly ONE weakening -- the
     extra `an` binder cannot change what a `term_var` of R resolves to -- so
     at the SAME trip they are the same resources.  This is what lets a
     finished trip be filed into `loop_completed`, whose entries are `_a`-shaped,
     from the post, which hands them back `_an`-shaped. *)
  Lemma gen_cells_drop_exit_pc {R : LCtx} (cs : list (cell_spec R))
      (i : Valuation R) (q : bv xlenbits) :
    asn.interpret (gen_cells_post cs)
      ((i.["a"∷ty_xlenbits ↦ ty.SyncVal q]).["an"∷ty_xlenbits ↦ ty.SyncVal q])
    ⊣⊢ asn.interpret (gen_cells_pre cs) (i.["a"∷ty_xlenbits ↦ ty.SyncVal q]).
  Proof.
    induction cs as [| c cs IH];
      cbn [gen_cells_post gen_cells_pre List.fold_right asn.interpret].
    - reflexivity.
    - rewrite IH. apply bi.sep_proper; [| reflexivity].
      (* `addr_off`'s `if bv.eqb off bv.zero` is STUCK on a variable offset,
         which is the only thing stopping conversion here -- force the branch
         and both sides reduce to the same term.  (The underlying fact,
         `inst (term_var x (in_succ h)) (E.[y↦w]) = inst (term_var x h) E`,
         is already `reflexivity`.)  A CONSTANT cell has no binder, so it needs
         neither `exist_proper` nor the publicness split. *)
      destruct (cell_value c).
      + unfold addr_off; destruct (bv.eqb (cell_offset c) bv.zero); reflexivity.
      + apply bi.exist_proper. intros v.
        unfold addr_off; destruct (bv.eqb (cell_offset c) bv.zero);
          destruct (cell_is_public c); reflexivity.
  Qed.
```

### lines 1550-1557 (loop_reservoir_intro)

```coq
  Lemma loop_reservoir_intro {R : LCtx} (A : Assertion (R ▻ "a"∷ty_xlenbits))
    (iota : nat -> Valuation R) (q : bv xlenbits) (n : nat) (blk : nat -> iProp Σ)
    (H : forall i,
           blk i ⊢ asn.interpret A ((iota i).["a"∷ty_xlenbits ↦ ty.SyncVal q])) :
    ([∗ list] i ∈ seq 0 n, blk i) ⊢ loop_reservoir A iota q n.
  Proof.
    unfold loop_reservoir. apply big_sepL_mono. intros k i _. apply H.
  Qed.
```

### lines 1559-1563 (mem_word)

```coq
  (* one word of memory at a PUBLIC address, contents arbitrary *)
  Definition mem_word (a : bv xlenbits) : iProp Σ :=
    asn.interpret (Σ := ["p"∷ty_xlenbits])
      (asn.exist "w" ty_xlenbits (term_var "p" ↦ₘ term_var "w"))
      ([env].["p"∷ty_xlenbits ↦ ty.SyncVal a]).
```

### lines 1565-1594 (loop_reservoir_words)

```coq
  Lemma loop_reservoir_words {R : LCtx} (c : cell_spec R) (iota : nat -> Valuation R)
    (q : bv xlenbits) (n : nat) (addr : nat -> bv xlenbits)
    (Hpub : cell_is_public c = false)
    (* the cell is EXISTENTIAL: `mem_word` is an existential resource and
       cannot produce a constant cell's `addr ↦ₘ term_val v`.  Stated rather
       than assumed, since `cell_value` became a field (2026-09-14). *)
    (Hex : cell_value c = None)
    (Haddr : forall i (v : ty.RelVal (ty.bvec (bytes_per_word * byte))),
       inst (T := fun Σ => Term Σ ty_xlenbits)
         (addr_off (@term_var _ (cell_base_var c) _ (ctx.in_succ (ctx.in_succ (cell_base_in c))))
            (cell_offset c))
         ((((iota i).["a"∷ty_xlenbits ↦ ty.SyncVal q]))
            .[cell_binder c ∷ty.bvec (bytes_per_word * byte) ↦ v])
       = ty.SyncVal (addr i)) :
    ([∗ list] i ∈ seq 0 n, mem_word (addr i)) ⊢ loop_reservoir (gen_cells_pre [c]) iota q n.
  Proof.
    unfold loop_reservoir. apply big_sepL_mono. intros k i _.
    unfold mem_word.
    cbn [gen_cells_pre List.fold_right asn.interpret].
    rewrite Hex. rewrite Hpub.
    iIntros "H". iSplitL "H"; [| iSplit; [iPureIntro; cbn; repeat split; reflexivity | done]].
    iApply (bi.equiv_entails_1_1 _ _
              (asn_cell_inst "w" (cell_binder c) (term_var "p")
                 (addr_off (@term_var _ (cell_base_var c) _ (ctx.in_succ (ctx.in_succ (cell_base_in c))))
                    (cell_offset c))
                 ([env].["p"∷ty_xlenbits ↦ ty.SyncVal (addr i)])
                 ((iota i).["a"∷ty_xlenbits ↦ ty.SyncVal q])
                 ltac:(intros v; cbn; symmetry; exact (Haddr i v)))).
    iExact "H".
  Qed.
```

### lines 1616-1631 (mem_cell_res)

```coq
  Definition mem_cell_res (val : option (Val ty_xlenbits)) (pub : bool) (a : bv xlenbits)
      : iProp Σ :=
    match val with
    | Some v =>
        asn.interpret (Σ := ["p"∷ty_xlenbits])
          (term_var "p" ↦ₘ term_val ty_xlenbits v)
          ([env].["p"∷ty_xlenbits ↦ ty.SyncVal a])
    | None =>
        asn.interpret (Σ := ["p"∷ty_xlenbits])
          (asn.exist "w" ty_xlenbits
             (if pub
              then asn.sep (term_var "p" ↦ₘ term_var "w")
                     (asn.formula (formula_secLeak (@term_var _ "w" _ ctx.in_zero)))
              else (term_var "p" ↦ₘ term_var "w")%asn))
          ([env].["p"∷ty_xlenbits ↦ ty.SyncVal a])
    end.
```

### lines 1633-1634 (mem_cell_false)

```coq
  Lemma mem_cell_false (a : bv xlenbits) : mem_cell_res None false a = mem_word a.
  Proof. reflexivity. Qed.
```

### lines 1636-1655 (asn_cell_inst_pub)

```coq
  (* the public twin of `asn_cell_inst`.  The `secLeak` conjunct mentions only
     the BINDER, which both sides share, so the proof is the same one-liner. *)
  Lemma asn_cell_inst_pub {R1 R2 : LCtx} (x1 x2 : string)
    (T1 : Term (R1 ▻ x1∷ty.bvec (bytes_per_word * byte)) ty_xlenbits)
    (T2 : Term (R2 ▻ x2∷ty.bvec (bytes_per_word * byte)) ty_xlenbits)
    (i1 : Valuation R1) (i2 : Valuation R2)
    (H : forall v : ty.RelVal (ty.bvec (bytes_per_word * byte)),
           inst (T := fun Σ => Term Σ ty_xlenbits) T1
             (i1.[x1∷ty.bvec (bytes_per_word * byte) ↦ v])
           = inst (T := fun Σ => Term Σ ty_xlenbits) T2
               (i2.[x2∷ty.bvec (bytes_per_word * byte) ↦ v])) :
    asn.interpret (asn.exist x1 (ty.bvec (bytes_per_word * byte))
                     (asn.sep (T1 ↦ₘ @term_var _ x1 _ ctx.in_zero)
                        (asn.formula (formula_secLeak (@term_var _ x1 _ ctx.in_zero))))) i1
    ⊣⊢ asn.interpret (asn.exist x2 (ty.bvec (bytes_per_word * byte))
                        (asn.sep (T2 ↦ₘ @term_var _ x2 _ ctx.in_zero)
                           (asn.formula (formula_secLeak (@term_var _ x2 _ ctx.in_zero))))) i2.
  Proof.
    cbn. apply bi.exist_proper. intros v. now rewrite (H v).
  Qed.
```

### lines 1657-1666 (asn_cell_inst_const)

```coq
  (* the CONSTANT twin: no binder at all, so the two sides agree as soon as the
     two address terms denote the same address. *)
  Lemma asn_cell_inst_const {R1 R2 : LCtx}
    (T1 : Term R1 ty_xlenbits) (T2 : Term R2 ty_xlenbits)
    (i1 : Valuation R1) (i2 : Valuation R2) (v : Val ty_xlenbits)
    (H : inst (T := fun Σ => Term Σ ty_xlenbits) T1 i1
         = inst (T := fun Σ => Term Σ ty_xlenbits) T2 i2) :
    asn.interpret (T1 ↦ₘ term_val ty_xlenbits v) i1
    ⊣⊢ asn.interpret (T2 ↦ₘ term_val ty_xlenbits v) i2.
  Proof. cbn. now rewrite H. Qed.
```

### lines 1668-1690 (cell_addr_ok)

```coq
  (* what a cell's reservoir entry must sit at: the address the contract's own
     `addr_off` evaluates to at this trip.  Independent of the cell's VALUE,
     which is why it quantifies over `v`. *)
  Definition cell_addr_ok {R : LCtx} (c : cell_spec R) (i : Valuation R)
      (q : bv xlenbits) (a : bv xlenbits) : Prop :=
    match cell_value c with
    | Some _ =>
        (* no binder, hence one fewer weakening and no quantifier *)
        inst (T := fun Σ => Term Σ ty_xlenbits)
          (addr_off (@term_var _ (cell_base_var c) _ (ctx.in_succ (cell_base_in c)))
             (cell_offset c))
          (i.["a"∷ty_xlenbits ↦ ty.SyncVal q])
        = ty.SyncVal a
    | None =>
        forall v : ty.RelVal (ty.bvec (bytes_per_word * byte)),
          inst (T := fun Σ => Term Σ ty_xlenbits)
            (addr_off (@term_var _ (cell_base_var c) _
                         (ctx.in_succ (ctx.in_succ (cell_base_in c))))
               (cell_offset c))
            ((i.["a"∷ty_xlenbits ↦ ty.SyncVal q])
               .[cell_binder c ∷ty.bvec (bytes_per_word * byte) ↦ v])
          = ty.SyncVal a
    end.
```

### lines 1692-1694 (cell_addr_at)

```coq
  (* the same zero-offset convention `addr_off` uses, on VALUES *)
  Definition cell_addr_at (b off : bv xlenbits) : bv xlenbits :=
    if bv.eqb off bv.zero then b else bv.add b off.
```

### lines 1696-1708 (cell_addr_ok_of_base)

```coq
  Lemma cell_addr_ok_of_base {R : LCtx} (c : cell_spec R) (i : Valuation R)
    (q : bv xlenbits) (b : bv xlenbits)
    (Hb : env.lookup i (cell_base_in c) = ty.SyncVal b) :
    cell_addr_ok c i q (cell_addr_at b (cell_offset c)).
  Proof.
    unfold cell_addr_ok, addr_off, cell_addr_at.
    (* `env.lookup_at_fold` is needed because cbn pushes `inst` through to
       `env.lookup_at`, at which point `Hb` stops matching syntactically. *)
    destruct (cell_value c);
      [ | intros v ];
      destruct (bv.eqb (cell_offset c) bv.zero); cbn;
        rewrite env.lookup_at_fold; rewrite Hb; reflexivity.
  Qed.
```

### lines 1710-1753 (gen_cells_pre_intro)

```coq
  Lemma gen_cells_pre_intro {R : LCtx} (cs : list (cell_spec R))
    (i : Valuation R) (q : bv xlenbits) (addr : cell_spec R -> bv xlenbits)
    (H : List.Forall (fun c => cell_addr_ok c i q (addr c)) cs) :
    ([∗ list] c ∈ cs, mem_cell_res (cell_value c) (cell_is_public c) (addr c))
    ⊢ asn.interpret (gen_cells_pre cs) (i.["a"∷ty_xlenbits ↦ ty.SyncVal q]).
  Proof.
    induction cs as [| c cs IH];
      cbn [gen_cells_pre List.fold_right asn.interpret].
    - iIntros "_". iSplit; [iPureIntro; cbn; repeat split; reflexivity | done].
    - inversion H as [| ?? Haddr Ht]; subst.
      rewrite big_sepL_cons.
      iIntros "(Hc & Hrest)". iSplitL "Hc".
      + unfold mem_cell_res, cell_addr_ok in *.
        destruct (cell_value c) as [cv |].
        { iApply (bi.equiv_entails_1_1 _ _
                    (asn_cell_inst_const (term_var "p")
                       (addr_off (@term_var _ (cell_base_var c) _
                                    (ctx.in_succ (cell_base_in c)))
                          (cell_offset c))
                       ([env].["p"∷ty_xlenbits ↦ ty.SyncVal (addr c)])
                       (i.["a"∷ty_xlenbits ↦ ty.SyncVal q]) cv
                       ltac:(cbn; symmetry; exact Haddr))).
          iExact "Hc". }
        destruct (cell_is_public c).
        * iApply (bi.equiv_entails_1_1 _ _
                    (asn_cell_inst_pub "w" (cell_binder c) (term_var "p")
                       (addr_off (@term_var _ (cell_base_var c) _
                                    (ctx.in_succ (ctx.in_succ (cell_base_in c))))
                          (cell_offset c))
                       ([env].["p"∷ty_xlenbits ↦ ty.SyncVal (addr c)])
                       (i.["a"∷ty_xlenbits ↦ ty.SyncVal q])
                       ltac:(intros v; cbn; symmetry; exact (Haddr v)))).
          iExact "Hc".
        * iApply (bi.equiv_entails_1_1 _ _
                    (asn_cell_inst "w" (cell_binder c) (term_var "p")
                       (addr_off (@term_var _ (cell_base_var c) _
                                    (ctx.in_succ (ctx.in_succ (cell_base_in c))))
                          (cell_offset c))
                       ([env].["p"∷ty_xlenbits ↦ ty.SyncVal (addr c)])
                       (i.["a"∷ty_xlenbits ↦ ty.SyncVal q])
                       ltac:(intros v; cbn; symmetry; exact (Haddr v)))).
          iExact "Hc".
      + iApply (IH Ht). iExact "Hrest".
  Qed.
```

### lines 1755-1766 (loop_reservoir_cells)

```coq
  (* the many-cell generalisation of `loop_reservoir_words` (which stays: it is
     the one-cell form, and ZZLoopTransCheck2 uses it). *)
  Lemma loop_reservoir_cells {R : LCtx} (cs : list (cell_spec R))
    (iota : nat -> Valuation R) (q : bv xlenbits) (n : nat)
    (addr : nat -> cell_spec R -> bv xlenbits)
    (H : forall i, List.Forall (fun c => cell_addr_ok c (iota i) q (addr i c)) cs) :
    ([∗ list] i ∈ seq 0 n, [∗ list] c ∈ cs, mem_cell_res (cell_value c) (cell_is_public c) (addr i c))
    ⊢ loop_reservoir (gen_cells_pre cs) iota q n.
  Proof.
    apply loop_reservoir_intro. intros i.
    exact (gen_cells_pre_intro cs (iota i) q (addr i) (H i)).
  Qed.
```

### lines 1768-1775 (loop_reservoir_sep)

```coq
  Lemma loop_reservoir_sep {R : LCtx} (A B : Assertion (R ▻ "a"∷ty_xlenbits))
    (iota : nat -> Valuation R) (q : bv xlenbits) (n : nat) :
    loop_reservoir (asn.sep A B) iota q n
    ⊣⊢ loop_reservoir A iota q n ∗ loop_reservoir B iota q n.
  Proof.
    unfold loop_reservoir. rewrite <- big_sepL_sep.
    apply big_sepL_proper. intros k i _. cbn [asn.interpret]. reflexivity.
  Qed.
```

### lines 1777-1780 (loop_carry)

```coq
  (* THE FRAME: what is still to come, plus what has already been done. *)
  Definition loop_carry {R : LCtx} (A : Assertion (R ▻ "a"∷ty_xlenbits))
      (iota : nat -> Valuation R) (q : bv xlenbits) (N n : nat) : iProp Σ :=
    (loop_reservoir A iota q n ∗ loop_completed A iota q n N)%I.
```

### lines 1782-1788 (loop_carry_entry)

```coq
  Lemma loop_carry_entry {R : LCtx} (A : Assertion (R ▻ "a"∷ty_xlenbits))
    (iota : nat -> Valuation R) (q : bv xlenbits) (N : nat) :
    loop_reservoir A iota q N ⊢ loop_carry A iota q N N.
  Proof.
    unfold loop_carry, loop_completed. rewrite Nat.sub_diag. cbn.
    now rewrite bi.sep_emp.
  Qed.
```

### lines 1790-1800 (loop_carry_exit)

```coq
  (* at exit the reservoir is empty and the done block is every trip the body
     ran -- which is the array the loop wrote, handed back to the caller. *)
  Lemma loop_carry_exit {R : LCtx} (A : Assertion (R ▻ "a"∷ty_xlenbits))
    (iota : nat -> Valuation R) (q : bv xlenbits) (N : nat) :
    loop_carry A iota q N 0
    ⊢ [∗ list] i ∈ seq 1 N,
        asn.interpret A ((iota i).["a"∷ty_xlenbits ↦ ty.SyncVal q]).
  Proof.
    unfold loop_carry, loop_reservoir, loop_completed. rewrite Nat.sub_0_r. cbn.
    now rewrite bi.emp_sep.
  Qed.
```

### lines 1802-1811 (loop_carry_cells)

```coq
  Lemma loop_carry_cells {R : LCtx} (cs : list (cell_spec R))
    (iota : nat -> Valuation R) (q : bv xlenbits) (N : nat)
    (addr : nat -> cell_spec R -> bv xlenbits)
    (H : forall i, List.Forall (fun c => cell_addr_ok c (iota i) q (addr i c)) cs) :
    ([∗ list] i ∈ seq 0 N, [∗ list] c ∈ cs, mem_cell_res (cell_value c) (cell_is_public c) (addr i c))
    ⊢ loop_carry (gen_cells_pre cs) iota q N N.
  Proof.
    iIntros "H". iApply loop_carry_entry.
    iApply (loop_reservoir_cells cs iota q N addr H). iExact "H".
  Qed.
```

### lines 1813-1828 (loop_cells_trade)

```coq
  (* ---- Hc ---------------------------------------------------------------- *)
  Lemma loop_cells_trade {R : LCtx} (cs : list (cell_spec R))
    (iota : nat -> Valuation R) (q : bv xlenbits) (N n : nat) (Hn : (n < N)%nat) :
    asn.interpret (gen_cells_post cs)
      (((iota (S n)).["a"∷ty_xlenbits ↦ ty.SyncVal q])
         .["an"∷ty_xlenbits ↦ ty.SyncVal q])
    ∗ loop_carry (gen_cells_pre cs) iota q N (S n)
    ⊢ asn.interpret (gen_cells_pre cs) ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q])
      ∗ loop_carry (gen_cells_pre cs) iota q N n.
  Proof.
    unfold loop_carry.
    rewrite gen_cells_drop_exit_pc.
    rewrite loop_reservoir_peel.
    rewrite (loop_completed_push (gen_cells_pre cs) iota q n N Hn).
    iIntros "(Hs & (Hres & Hnew) & Hdone)". iFrame.
  Qed.
```

### lines 1830-1876 (gen_cell_shift)

```coq
  (* ---- A CELL THAT SURVIVES THE TRIP, UNDER A NEW DESCRIPTION -----------

     `loop_cells_trade` assumes the per-trip footprints are DISJOINT: the
     reservoir is `[∗ list] i, A@(iota i)`, so if two trips' cells share an
     address that separating conjunction is `False` and no caller can supply
     it.  Checkable from the cell list alone -- two cells sharing a base whose
     offsets differ by a multiple of the walk step overlap across trips.
     muladd's I, K and M read and write DIFFERENT arrays and are fine; D
     (memmove, an in-place shift) is not: its source cell at `dp-4` is the next
     trip's destination at `dp`.

     For an overlapping window the shared cell must CROSS the back edge rather
     than be retired and re-acquired -- and it is described with one offset
     before and another after (`dp-4` at trip `S n`, `dp` at trip `n`), two
     names for one address.  This is the cell analogue of `walk_step_ok`, and
     the enabling fact is the same walk-step arithmetic.

     NOT SUFFICIENT on its own for D -- see PLAN-muladd-composed.md §R11: an
     in-place shift touches N+1 cells in N trips, so its exit window is
     narrower than its body window, and `LoopSpec` carries ONE `gen_loop_at_head`
     for every trip. *)
  Lemma gen_cell_shift {R : LCtx} (cfrom cto : cell_spec R)
    (iota : nat -> Valuation R) (q : bv xlenbits) (n : nat) (a : bv xlenbits)
    (Hbind : cell_binder cfrom = cell_binder cto)
    (Hpub  : cell_is_public cfrom = cell_is_public cto)
    (Hval  : cell_value cfrom = cell_value cto)
    (Hfrom : cell_addr_ok cfrom (iota (S n)) q a)
    (Hto   : cell_addr_ok cto (iota n) q a) :
    asn.interpret (gen_cells_post [cfrom])
      (((iota (S n)).["a"∷ty_xlenbits ↦ ty.SyncVal q])
         .["an"∷ty_xlenbits ↦ ty.SyncVal q])
    ⊣⊢ asn.interpret (gen_cells_pre [cto]) ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q]).
  Proof.
    rewrite gen_cells_drop_exit_pc.
    cbn [gen_cells_pre List.fold_right asn.interpret].
    apply bi.sep_proper; [| reflexivity].
    unfold cell_addr_ok in *.
    rewrite <- Hval in Hto. rewrite <- Hbind in Hto.
    rewrite <- Hbind. rewrite <- Hpub. rewrite <- Hval.
    destruct (cell_value cfrom) as [cv |].
    - exact (asn_cell_inst_const _ _ _ _ cv (eq_trans Hfrom (eq_sym Hto))).
    - destruct (cell_is_public cfrom).
      + exact (asn_cell_inst_pub _ _ _ _ _ _
                 (fun v => eq_trans (Hfrom v) (eq_sym (Hto v)))).
      + exact (asn_cell_inst _ _ _ _ _ _
                 (fun v => eq_trans (Hfrom v) (eq_sym (Hto v)))).
  Qed.
```

### lines 1878-1890 (cell_addr_of)

```coq
  (* ---- ONE SIDE CONDITION PER LOOP, NOT PER CELL -------------------------

     `loop_carry_cells` still asks the caller for an ADDRESS per cell per trip.
     Two of muladd's three sliding loops (I, K) walk TWO independent bases, so
     writing that function by hand means matching on the cell -- exactly the
     per-loop special-casing this layer exists to remove.  Reading the address
     off the valuation instead makes it a PROJECTION, and what is left for the
     caller is one fact: every cell's base is a public address at every trip. *)
  Definition cell_addr_of {R : LCtx} (i : Valuation R) (c : cell_spec R)
      : bv xlenbits :=
    (* the left side; only ever used at a synced base (cell_base_sync), where
       both sides agree (relval-pair: SyncVal is no longer a pattern) *)
    cell_addr_at (ty.projLeftRV (env.lookup i (cell_base_in c))) (cell_offset c).
```

### lines 1892-1895 (cell_base_sync)

```coq
  (* `@eq` spelled out: a bare `=` here elaborates against `Term _ ty.int`. *)
  Definition cell_base_sync {R : LCtx} (i : Valuation R) (c : cell_spec R) : Prop :=
    exists b : bv xlenbits,
      @eq (ty.RelVal ty_xlenbits) (env.lookup i (cell_base_in c)) (ty.SyncVal b).
```

### lines 1897-1903 (cell_addr_ok_of_sync)

```coq
  Lemma cell_addr_ok_of_sync {R : LCtx} (c : cell_spec R) (i : Valuation R)
    (q : bv xlenbits) (H : cell_base_sync i c) :
    cell_addr_ok c i q (cell_addr_of i c).
  Proof.
    destruct H as (b & Hb). unfold cell_addr_of. rewrite Hb.
    exact (cell_addr_ok_of_base c i q b Hb).
  Qed.
```

### lines 1905-1916 (loop_carry_cells_sync)

```coq
  Lemma loop_carry_cells_sync {R : LCtx} (cs : list (cell_spec R))
    (iota : nat -> Valuation R) (q : bv xlenbits) (N : nat)
    (H : forall i, List.Forall (cell_base_sync (iota i)) cs) :
    ([∗ list] i ∈ seq 0 N, [∗ list] c ∈ cs,
       mem_cell_res (cell_value c) (cell_is_public c) (cell_addr_of (iota i) c))
    ⊢ loop_carry (gen_cells_pre cs) iota q N N.
  Proof.
    apply (loop_carry_cells cs iota q N (fun i c => cell_addr_of (iota i) c)).
    intros i. apply List.Forall_forall. intros c Hin.
    apply cell_addr_ok_of_sync.
    exact (proj1 (List.Forall_forall _ _) (H i) c Hin).
  Qed.
```

### lines 1918-1991 (loop_back_edge_std)

```coq
  (* ---- THE EDGE, FROM THE DATA ------------------------------------------

     `loop_back_edge` is a Prop, so it can be BUILT rather than proved by hand.
     Every counted loop whose extra is data (GenSegment §5) gets its back edge
     from exactly this composition -- loop_counter_transfer over loop_frame_transfer over
     loop_extra_transfer -- and the caller is left with the six facts that are
     genuinely its own:

       Hk/Hstep/Hkn : the counter's arithmetic across the trip;
       Hqan         : the code base is the same on both sides (eq_refl);
       Hb           : each base is in range at trip n;
       Hw/Hf/Hc     : the walk, the dropped pure facts, the reservoir trade.

     `Hea`/`Hean` are `eq_refl` whenever `ls_extra_*` was defined as the
     generator applied to the loop's own lists, which is the point of defining
     them that way. *)
  Lemma loop_back_edge_std {R : LCtx} (ls : LoopSpec R)
    (ws : list (walk_reg R)) (fs : list (Formula (R ▻ "a"∷ty_xlenbits)))
    (cs : list (cell_spec R))
    (iota : nat -> Valuation R) (q : bv xlenbits) (Fr : nat -> iProp Σ)
    (n : nat) (kv w : N)
    (Hea  : loop_extra_pre ls = gen_extra_pre ws fs cs)
    (Hean : loop_extra_post ls = gen_extra_post ws cs)
    (Hk : forall x : ty.RelVal ty_xlenbits,
            inst (T := fun Σ => Term Σ ty_xlenbits) (loop_counter_post_ex ls)
              ((((iota (S n)).["a"∷ty_xlenbits ↦ ty.SyncVal q])
                  .["an"∷ty_xlenbits ↦ ty.SyncVal q])
                 .["c"∷ty_xlenbits ↦ x])
            = ty.SyncVal (@bv.of_N xlenbits kv))
    (Hstep : bv.add (@bv.of_N xlenbits kv) (loop_counter_step ls) = @bv.of_N xlenbits w)
    (Hkn : inst (T := fun Σ => Term Σ ty_xlenbits) (loop_counter_pre ls)
             ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q])
           = ty.SyncVal (@bv.of_N xlenbits w))
    (Hqan : inst (T := fun Σ => Term Σ ty_xlenbits) (loop_base_post ls)
              (((iota (S n)).["a"∷ty_xlenbits ↦ ty.SyncVal q])
                 .["an"∷ty_xlenbits ↦ ty.SyncVal q])
            = inst (T := fun Σ => Term Σ ty_xlenbits) (loop_base_pre ls)
                ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q]))
    (Hb : List.Forall (fun b =>
            instprop (formula_relop bop.le
              (term_binop bop.plus (term_unop uop.unsigned (fst b))
                 (term_val ty.int (Z.of_N (snd b))))
              (term_val ty.int (Z.of_N lenAddr)))
              ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q])) (loop_all_bounds_pre ls))
    (Hw : List.Forall (fun v => exists x : N,
            inst (T := fun Σ => Term Σ ty_xlenbits)
              (addr_off (@term_var _ (walk_var v) _ (ctx.in_succ (ctx.in_succ (walk_var_in v))))
                 (walk_step v))
              (((iota (S n)).["a"∷ty_xlenbits ↦ ty.SyncVal q])
                 .["an"∷ty_xlenbits ↦ ty.SyncVal q])
            = ty.SyncVal (@bv.of_N xlenbits x)
         /\ inst (T := fun Σ => Term Σ ty_xlenbits)
              (@term_var _ (walk_var v) _ (ctx.in_succ (walk_var_in v)))
              ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q])
            = ty.SyncVal (@bv.of_N xlenbits x)) ws)
    (Hf : List.Forall
            (fun f => instprop f ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q])) fs)
    (Hc : asn.interpret (gen_cells_post cs)
            (((iota (S n)).["a"∷ty_xlenbits ↦ ty.SyncVal q])
               .["an"∷ty_xlenbits ↦ ty.SyncVal q])
          ∗ Fr (S n)
          ⊢ asn.interpret (gen_cells_pre cs)
              ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q]) ∗ Fr n) :
    loop_back_edge ls iota q Fr n.
  Proof.
    unfold loop_back_edge.
    apply (loop_counter_transfer ls (iota (S n)) (iota n) q kv w (Fr (S n)) (Fr n)
             Hk Hstep Hkn).
    apply (loop_frame_transfer ls (iota (S n)) (iota n) q (Fr (S n)) (Fr n)
             Hqan Hb).
    rewrite Hea. rewrite Hean.
    exact (loop_extra_transfer ws fs cs (iota (S n)) (iota n) q (Fr (S n)) (Fr n)
             Hw Hf Hc).
  Qed.
```

### lines 1995-2055 (walk_step_ok)

```coq
  (* ---- D2, CONTINUED: ONE WALKING REGISTER ACROSS THE BACK EDGE ----------

     `Hw`'s element obligation is an existential -- "there is an `x` that the
     register holds at trip `n` and that it reaches from trip `S n` after its
     own step" -- and every loop discharged it by guessing `x`, splitting, and
     then doing the step arithmetic inside the second half with the `addr_off`
     still folded.  The guess is never a guess: `x` IS the value at trip `n`,
     which the loop already knows.

     So the only real content is the step arithmetic, and that is exactly the
     counter's -- a walking register is a counter with its own anchor, which is
     why C2's vocabulary fits it unchanged.

     ONE lemma, not a down/up pair, because the two directions differ only in
     how `Hstep` is discharged (a plain increment versus the wrap-around form)
     and that is the caller's one line either way.  The ZERO-STEP case is
     handled here rather than left to the caller: `addr_off` deliberately
     returns the BARE term on a zero offset (a register the loop does not move
     must be written `r |-> term_var v`, not `v + 0`, or the contract stops
     matching what the executor builds), so the two branches of that `if` have
     genuinely different shapes and a caller would have to know which. *)
  Lemma walk_step_ok {R : LCtx} (v : walk_reg R) (iota : nat -> Valuation R)
    (q : bv xlenbits) (n : nat) (xn xSn : N)
    (HSn : inst (T := fun Σ => Term Σ ty_xlenbits)
             (@term_var _ (walk_var v) _ (ctx.in_succ (ctx.in_succ (walk_var_in v))))
             (((iota (S n)).["a"∷ty_xlenbits ↦ ty.SyncVal q])
                .["an"∷ty_xlenbits ↦ ty.SyncVal q])
           = ty.SyncVal (@bv.of_N xlenbits xSn))
    (Hn : inst (T := fun Σ => Term Σ ty_xlenbits)
            (@term_var _ (walk_var v) _ (ctx.in_succ (walk_var_in v)))
            ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q])
          = ty.SyncVal (@bv.of_N xlenbits xn))
    (Hstep : bv.add (@bv.of_N xlenbits xSn) (walk_step v) = @bv.of_N xlenbits xn) :
    exists x : N,
      inst (T := fun Σ => Term Σ ty_xlenbits)
        (addr_off (@term_var _ (walk_var v) _ (ctx.in_succ (ctx.in_succ (walk_var_in v))))
           (walk_step v))
        (((iota (S n)).["a"∷ty_xlenbits ↦ ty.SyncVal q])
           .["an"∷ty_xlenbits ↦ ty.SyncVal q])
      = ty.SyncVal (@bv.of_N xlenbits x)
   (* `x`, not `xn`, in BOTH conjuncts: the target is `exists x, P x /\ Q x`,
      and pinning the second to xn would make this a different proposition
      that happens to be provable -- and would not unify. *)
   /\ inst (T := fun Σ => Term Σ ty_xlenbits)
        (@term_var _ (walk_var v) _ (ctx.in_succ (walk_var_in v)))
        ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q])
      = ty.SyncVal (@bv.of_N xlenbits x).
  Proof.
    exists xn. split; [| exact Hn].
    unfold addr_off. destruct (bv.eqb (walk_step v) bv.zero) eqn:Hz.
    - (* the register does not move: addr_off is the bare term, and Hstep
         degenerates to xSn = xn *)
      assert (walk_step v = bv.zero) as Hz0
        by (destruct (bv.eqb_spec (walk_step v) bv.zero); congruence).
      rewrite Hz0 in Hstep. rewrite bv.add_zero_r in Hstep.
      rewrite HSn. now rewrite Hstep.
    - (* `cbn in HSn` too, not just the goal: cbn pushes `inst` through the
         bvadd into a raw `env.lookup_at`, after which HSn's folded LHS
         matches no subterm. *)
      cbn. cbn in HSn. rewrite HSn. cbn. now rewrite Hstep.
  Qed.
```

### lines 2057-2136 (loop_back_edge_affine_down)

```coq
  (* ---- D2: THE BACK EDGE, WITH ITS COUNTER THREE DERIVED -----------------

     `loop_back_edge_std` takes ten premises.  Three of them -- the counter at
     trip `S n` before the step (`Hk`), the step itself (`Hstep`), and the
     counter at trip `n` after it (`Hkn`) -- are not independent: given C2's
     closed form they are the SAME recurrence read at two trips, and `Hstep` is
     the arithmetic between them.  Every loop restated all three, passing `kv`
     and `w` as hand-written N expressions, and then paid a `do 2 f_equal; lia`
     to reconcile `w` with what its own `iota` actually said.

     Taking the anchor and stride instead removes both.  `Hstep` goes entirely
     (it is proved here from the no-wrap bound), and `Hkn` improves from
     `cbn. do 2 f_equal; lia.` to `cbn. reflexivity.` -- because `w` is now
     `loop_ctr_down anch stride n`, which is literally what `iota n` holds,
     rather than `kv + stride`, which is only equal to it.

     A LEMMA, not the tactic the plan called D2.  Same reason C2 went this way:
     the dispatch a tactic would do (guard family, step sign) is exactly the
     choice between these two lemmas, and the caller already knows it.  The
     remaining premises -- the bounds, the walking registers, the dropped
     facts, the cell trade -- stay the caller's, because each is genuinely
     loop-specific data rather than a consequence of the recurrence. *)
  Lemma loop_back_edge_affine_down {R : LCtx} (ls : LoopSpec R)
    (ws : list (walk_reg R)) (fs : list (Formula (R ▻ "a"∷ty_xlenbits)))
    (cs : list (cell_spec R))
    (iota : nat -> Valuation R) (q : bv xlenbits) (Fr : nat -> iProp Σ)
    (n : nat) (anch stride : N)
    (Hea  : loop_extra_pre ls = gen_extra_pre ws fs cs)
    (Hean : loop_extra_post ls = gen_extra_post ws cs)
    (Himm : loop_counter_step ls = @bv.of_N xlenbits stride)
    (Hk : forall x : ty.RelVal ty_xlenbits,
            inst (T := fun Σ => Term Σ ty_xlenbits) (loop_counter_post_ex ls)
              ((((iota (S n)).["a"∷ty_xlenbits ↦ ty.SyncVal q])
                  .["an"∷ty_xlenbits ↦ ty.SyncVal q])
                 .["c"∷ty_xlenbits ↦ x])
            = ty.SyncVal (@bv.of_N xlenbits (loop_ctr_down anch stride (S n))))
    (Hkn : inst (T := fun Σ => Term Σ ty_xlenbits) (loop_counter_pre ls)
             ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q])
           = ty.SyncVal (@bv.of_N xlenbits (loop_ctr_down anch stride n)))
    (Hqan : inst (T := fun Σ => Term Σ ty_xlenbits) (loop_base_post ls)
              (((iota (S n)).["a"∷ty_xlenbits ↦ ty.SyncVal q])
                 .["an"∷ty_xlenbits ↦ ty.SyncVal q])
            = inst (T := fun Σ => Term Σ ty_xlenbits) (loop_base_pre ls)
                ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q]))
    (* the ONE arithmetic fact, and it is C3's clause for this axis at trip n *)
    (HPle : (stride * (N.of_nat n + 2) <= anch)%N)
    (Hb : List.Forall (fun b =>
            instprop (formula_relop bop.le
              (term_binop bop.plus (term_unop uop.unsigned (fst b))
                 (term_val ty.int (Z.of_N (snd b))))
              (term_val ty.int (Z.of_N lenAddr)))
              ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q])) (loop_all_bounds_pre ls))
    (Hw : List.Forall (fun v => exists x : N,
            inst (T := fun Σ => Term Σ ty_xlenbits)
              (addr_off (@term_var _ (walk_var v) _ (ctx.in_succ (ctx.in_succ (walk_var_in v))))
                 (walk_step v))
              (((iota (S n)).["a"∷ty_xlenbits ↦ ty.SyncVal q])
                 .["an"∷ty_xlenbits ↦ ty.SyncVal q])
            = ty.SyncVal (@bv.of_N xlenbits x)
         /\ inst (T := fun Σ => Term Σ ty_xlenbits)
              (@term_var _ (walk_var v) _ (ctx.in_succ (walk_var_in v)))
              ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q])
            = ty.SyncVal (@bv.of_N xlenbits x)) ws)
    (Hf : List.Forall
            (fun f => instprop f ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q])) fs)
    (Hc : asn.interpret (gen_cells_post cs)
            (((iota (S n)).["a"∷ty_xlenbits ↦ ty.SyncVal q])
               .["an"∷ty_xlenbits ↦ ty.SyncVal q])
          ∗ Fr (S n)
          ⊢ asn.interpret (gen_cells_pre cs)
              ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q]) ∗ Fr n) :
    loop_back_edge ls iota q Fr n.
  Proof.
    refine (loop_back_edge_std ls ws fs cs iota q Fr n
              (loop_ctr_down anch stride (S n)) (loop_ctr_down anch stride n)
              Hea Hean Hk _ Hkn Hqan Hb Hw Hf Hc).
    (* one increment, no wrap -- the whole of `Hstep`, from HPle *)
    rewrite Himm. rewrite bv.of_N_add. f_equal.
    unfold loop_ctr_down. cbn [N.of_nat] in *. lia.
  Qed.
```

### lines 2138-2200 (loop_back_edge_affine_up)

```coq
  (* The mirror, for a counter that GROWS as trips remain (B, C).  Same two
     differences as in C2's latch pair: the step is the wrap-around form, and
     the no-wrap fact bounds the value from ABOVE rather than below. *)
  Lemma loop_back_edge_affine_up {R : LCtx} (ls : LoopSpec R)
    (ws : list (walk_reg R)) (fs : list (Formula (R ▻ "a"∷ty_xlenbits)))
    (cs : list (cell_spec R))
    (iota : nat -> Valuation R) (q : bv xlenbits) (Fr : nat -> iProp Σ)
    (n : nat) (anch stride : N)
    (Hea  : loop_extra_pre ls = gen_extra_pre ws fs cs)
    (Hean : loop_extra_post ls = gen_extra_post ws cs)
    (Himm : loop_counter_step ls
            = @bv.of_N xlenbits (bv.exp2 xlenbits - stride))
    (Hk : forall x : ty.RelVal ty_xlenbits,
            inst (T := fun Σ => Term Σ ty_xlenbits) (loop_counter_post_ex ls)
              ((((iota (S n)).["a"∷ty_xlenbits ↦ ty.SyncVal q])
                  .["an"∷ty_xlenbits ↦ ty.SyncVal q])
                 .["c"∷ty_xlenbits ↦ x])
            = ty.SyncVal (@bv.of_N xlenbits (loop_ctr_up anch stride (S n))))
    (Hkn : inst (T := fun Σ => Term Σ ty_xlenbits) (loop_counter_pre ls)
             ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q])
           = ty.SyncVal (@bv.of_N xlenbits (loop_ctr_up anch stride n)))
    (Hqan : inst (T := fun Σ => Term Σ ty_xlenbits) (loop_base_post ls)
              (((iota (S n)).["a"∷ty_xlenbits ↦ ty.SyncVal q])
                 .["an"∷ty_xlenbits ↦ ty.SyncVal q])
            = inst (T := fun Σ => Term Σ ty_xlenbits) (loop_base_pre ls)
                ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q]))
    (Hs : (stride <= bv.exp2 xlenbits)%N)
    (Hb : List.Forall (fun b =>
            instprop (formula_relop bop.le
              (term_binop bop.plus (term_unop uop.unsigned (fst b))
                 (term_val ty.int (Z.of_N (snd b))))
              (term_val ty.int (Z.of_N lenAddr)))
              ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q])) (loop_all_bounds_pre ls))
    (Hw : List.Forall (fun v => exists x : N,
            inst (T := fun Σ => Term Σ ty_xlenbits)
              (addr_off (@term_var _ (walk_var v) _ (ctx.in_succ (ctx.in_succ (walk_var_in v))))
                 (walk_step v))
              (((iota (S n)).["a"∷ty_xlenbits ↦ ty.SyncVal q])
                 .["an"∷ty_xlenbits ↦ ty.SyncVal q])
            = ty.SyncVal (@bv.of_N xlenbits x)
         /\ inst (T := fun Σ => Term Σ ty_xlenbits)
              (@term_var _ (walk_var v) _ (ctx.in_succ (walk_var_in v)))
              ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q])
            = ty.SyncVal (@bv.of_N xlenbits x)) ws)
    (Hf : List.Forall
            (fun f => instprop f ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q])) fs)
    (Hc : asn.interpret (gen_cells_post cs)
            (((iota (S n)).["a"∷ty_xlenbits ↦ ty.SyncVal q])
               .["an"∷ty_xlenbits ↦ ty.SyncVal q])
          ∗ Fr (S n)
          ⊢ asn.interpret (gen_cells_pre cs)
              ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q]) ∗ Fr n) :
    loop_back_edge ls iota q Fr n.
  Proof.
    refine (loop_back_edge_std ls ws fs cs iota q Fr n
              (loop_ctr_up anch stride (S n)) (loop_ctr_up anch stride n)
              Hea Hean Hk _ Hkn Hqan Hb Hw Hf Hc).
    rewrite Himm.
    replace (loop_ctr_up anch stride (S n))
      with ((loop_ctr_up anch stride n) + stride)%N
      by (unfold loop_ctr_up; cbn [N.of_nat] in *; lia).
    apply bv_of_N_wrap_dec. exact Hs.
  Qed.
```

### lines 2202-2260 (loop_runs)

```coq
  (* ---- THE WHOLE LOOP, FROM ITS OBLIGATIONS ------------------------------

     The analogue of `cfg_instrs_endToEnd`: everything generic about a counted
     loop is discharged here, and what a caller passes is a fixed list of
     example-specific arguments.  Assembling a loop used to mean writing out
     `loop_body_trip`, `loop_final_trip` and `loop_by_induction` -- three lemmas whose
     statements are mostly re-spelled valuations -- for every example.

     The arguments group as:
       fit        Hfit            -- the loop's OWN code fits in memory.  Was a
                  `LoopPlace` record saying where the HOST program put the
                  loop; that is no longer the loop's business (2026-09-25);
       the VCs    Hvb/Hvf         -- `solve_param_vc` on body and final;
       the base   Hpl             -- eq_refl whenever iotaf maps "q" to a
                  literal.  Was a PAIR Hpl/Hpa until C4 made the second
                  follow from the first by `inst_loop_base_pre`;
       the count  HP0/HPm         -- the trip predicate survives decrement;
       THE TWO    Hlatch/Hedge    -- the latch (guard + exit guard, as one
                  `loop_latch_obligation`, built by `loop_latch_ptr`/`_ctr`) and the
                  back edge (built by `loop_back_edge_std` above).  Nothing else:
                  the frame lives inside `loop_back_edge`;
       the cut    HOut/Hcont      -- what the loop hands the next segment.

     Both `Hlatch`'s guard half and `Hedge` take `P (S n)`, so a loop whose
     guard needs a no-wrap bound gets it from the trip predicate rather than
     from a side hypothesis. *)
  Lemma loop_runs {R : LCtx} (words : bv xlenbits -> bv word) (ls : LoopSpec R)
      (post : Assertion (R ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits))
      (Hfit : seg_fits_memory (loop_head_addr ls) (loop_code_extent ls)) (Fr : nat -> iProp Σ) (Out Post : iProp Σ)
      (iotaf : nat -> Valuation R) (P : nat -> Prop)
      (Hcb : ValidCFGVerifierContract (loop_body_contract ls))
      (Hcf : ValidCFGVerifierContract (loop_final_contract ls post))
      (Hpl : forall n, inst (T := fun Σ => Term Σ ty_xlenbits) (loop_base ls) (iotaf n)
                       = ty.SyncVal (@bv.of_N xlenbits (loop_head_addr ls)))
      (HP0 : P 0) (HPm : forall n, P (S n) -> P n)
      (* guard + exit guard, as the single obligation `loop_latch_obligation`
         (GenSegment): both are the same branch read two ways, and the two
         builders there produce the pair from the loop's counter alone. *)
      (Hlatch : loop_latch_obligation ls iotaf (@bv.of_N xlenbits (loop_head_addr ls)) P)
      (Hedge : forall n, P (S n) ->
             loop_back_edge ls iotaf (@bv.of_N xlenbits (loop_head_addr ls)) Fr n)
      (HOut : Fr 0 ∗ seg_exit_state words (loop_final_contract ls post) (iotaf 0)
                     (@bv.of_N xlenbits (loop_head_addr ls)) (strip (loop_code ls))
                     (@bv.of_N xlenbits (loop_head_addr ls))
                     (seg_addr (loop_head_addr ls) (loop_exit_off ls))
              -∗ Out)
      (Hcont : Out -∗ myWP2_loop Post) :
    forall n,
      loop_invariant ls iotaf (@bv.of_N xlenbits (loop_head_addr ls)) Fr
        (loop_instr_block words ls) P n
      -∗ myWP2_loop Post.
  Proof.
    apply (loop_by_induction words ls Fr Out Post iotaf P
             (fun n => loop_body_trip words ls Hfit Fr iotaf P n (HPm n)
                         Hcb (Hpl (S n)) (proj1 Hlatch n) (Hedge n))
             (loop_final_trip words ls post Hfit Fr Out iotaf P HP0 Hcf
                (Hpl 0) (proj2 Hlatch) HOut)
             Hcont).
  Qed.
```

### lines 2302-2320 (blkValid_of_loop_contract)

```coq
(* the all-fixed case: no entry parameters, so the placement is trivially
   fixed *)
Lemma blkValid_of_loop_contract {R : LCtx} (c : @CFGVerifierContract R)
    (LV : list (AnnotInstrV blkValid))
    (Hv : cfg_vc_loop (selfBlk c) (List.map eraseV LV))
    (Hcode : List.map aiv_instr LV = cfg_instrs c)
    (Hf : forall Σ (GS : sailGS2 Σ) (v : bv xlenbits),
            ⊢ blockFaithful (List.map eraseV LV) v (selfBlk c)
                (table_of_list (cfg_placement c) 0 (List.map eraseV LV)))
    (Hpl : forall Σ (GS : sailGS2 Σ) (v : bv xlenbits) (ι : Valuation R),
        asn.interpret (extend_to_minimal_pre (cfg_precondition c))
          (ι.["a"∷ty_xlenbits ↦ SyncVal v]) ⊢
        ⌜inst (T := fun Σ => Term Σ ty_xlenbits) (cfg_placement c) ι = SyncVal v⌝) :
  blkValid (selfBlk c).
Proof.
  apply (blkValid_of_loop_blk (selfBlk c) LV Hv Hcode Hf Hpl).
  intros fx e1 e2. cbn [selfBlk blk_entry] in e1, e2.
  destruct (env.view e1). destruct (env.view e2). reflexivity.
Qed.
```

### lines 2436-2460 (solve_step_pre)

```coq
(* ---- THE PER-TRIP LEMMA, as two tactics ---------------------------------
   `seg_run_single_exit` leaves HPre and HPost; these discharge everything in them
   that is not the loop's own arithmetic.  What each leaves behind:
     solve_step_pre  -> the GUARD at trip m (the latch condition)
     solve_step_post -> the counter's DECREMENT (`Hc`, `v`, `Heq` in scope)
   which is exactly the content of a counted for-loop and nothing else.

   `repeat (iDestruct … as "[Hx H]"; iFrame "Hx")` is what makes these
   arity-blind, and the shape of that line is load-bearing.  MEASURED on this
   goal: a NAMED, explicit frame list is 0.35-2.1 s whichever way the
   hypothesis is split (correct arity or over-split), while a BARE `iFrame`
   after splitting does not finish in 300 s -- and `iFrame` on ONE hypothesis
   at a time, with the instruction block still in the goal, also does not
   finish.  So: peel one, frame it BY NAME, repeat; never bare `iFrame`, and
   always after the ambient half has been split off. *)
Ltac solve_step_pre c win instrRes :=
  iIntros "(H & HF & Hpc & Hnpc & Hinstrs)";
  unfold seg_entry, win, extend_to_minimal_pre, instrRes, c;
  iSplitL "HF"; [ iFrame |];
  iSplitR "Hpc Hnpc Hinstrs"; [| iFrame];
  cbn [cfg_precondition gen_seg_contract gen_seg_contract_at asn.interpret];
  rewrite ?asn_canon_interp; cbn [asn.interpret];
  repeat (iDestruct "H" as "[Hx H]"; iFrame "Hx");
  iFrame "H";
  rewrite ?seg_addr_add; repeat iSplit; try done.
```

### lines 2462-2475 (solve_step_post)

```coq
(* The post's TOP-LEVEL shape is prescribed by the blueprint --
   `(counter-block ∗ rest) ∗ minimal_pre`, where the counter block binds a
   fresh variable and states the decrement as a pure equation (§3j).  That is
   why this one is not arity-blind at the top: it is matching a generated
   shape, not guessing. *)
Ltac solve_step_post c inv win instrRes :=
  iIntros "(HF & Hpc & Hnpc & Hinstrs & Hpost)";
  unfold inv, win, instrRes, c;
  iSplitR "HF Hpc Hnpc Hinstrs"; [| iFrame];
  cbn [cfg_postcondition gen_seg_contract gen_seg_contract_at asn.interpret];
  rewrite ?asn_canon_interp; cbn [asn.interpret];
  iDestruct "Hpost" as "((Hex & Hrest) & Hmin)";
  iDestruct "Hex" as (v) "(Hc & (%Heq & _) & (%Hsl & _))";
  iFrame "Hrest Hmin".
```

## case_study/RiscvPmp/CFGVer/GenContract.v

### lines 455-456 (mem_full_keys)

```coq
    Definition mem_full_keys (specs : list mem_cell) : list N :=
      List.map (fun s => let '(a, _) := s in a) specs.
```

### lines 657-675 (gen_contract_rel)

```coq
    (* bound: an N ≥ (max accessed byte offset)+4, so the fetch/access upper
       bounds are dischargeable from unsigned p + bound ≤ lenAddr. *)
    Definition gen_contract_rel
        (reg_specs : list reg_spec_rel)
        (mem_specs : list mem_spec_rel)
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
          ∗ gen_pre_rel reg_specs ∗ gen_mem_pre_rel mem_specs )
        instrs fl asn_no_post.
```

## case_study/RiscvPmp/CFGVer/GenSegment.v

### lines 153-159 (seg_fits_max)

```coq
(* the form fetch_bound_step_Z / sep_contract_mem_read want *)
Lemma seg_fits_max (ia bound : N) (H : seg_fits_memory ia bound) :
  (bv.bin (@bv.of_N xlenbits ia) + bound <= maxAddr)%N.
Proof.
  rewrite (seg_fits_bin ia bound H). unfold seg_fits_memory in H.
  unfold maxAddr, minAddr. lia.
Qed.
```

### lines 161-167 (seg_fits_Z)

```coq
(* the form gen_seg_contract's base-bound conjunct wants *)
Lemma seg_fits_Z (ia bound : N) (H : seg_fits_memory ia bound) :
  (bv.unsigned (@bv.of_N xlenbits ia) + Z.of_N bound <= Z.of_N lenAddr)%Z.
Proof.
  unfold bv.unsigned. rewrite (seg_fits_bin ia bound H).
  unfold seg_fits_memory in H. lia.
Qed.
```

### lines 169-177 (seg_fits_rep)

```coq
(* the no-wrap form itable_faith_of_list wants.  Hsz is `reflexivity`-adjacent: bound is
   chosen >= the program's byte length by construction. *)
Lemma seg_fits_rep (ia bound : N) (L : list AnnotInstr)
  (Hsz : (4 * N.of_nat (length L) <= bound)%N) (H : seg_fits_memory ia bound) :
  (bv.bin (@bv.of_N xlenbits ia) + 4 * N.of_nat (length L) < bv.exp2 xlenbits)%N.
Proof.
  rewrite (seg_fits_bin ia bound H). pose proof lenAddr_rep.
  unfold seg_fits_memory in H. lia.
Qed.
```

### lines 179-186 (seg_fits_shift)

```coq
(* A SUB-SEGMENT of a well-formed segment is well-formed.  This is what lets a
   whole chain thread ONE `seg_fits_memory ia bound` for the program instead of a
   separate address-space bound per segment and per cut: every segment's own
   bound, and every data block's, is a shift of the program's. *)
Lemma seg_fits_shift (ia bound h b : N)
  (Hfit : (h + b <= bound)%N) (H : seg_fits_memory ia bound) :
  seg_fits_memory (ia + h) b.
Proof. unfold seg_fits_memory in *. lia. Qed.
```

### lines 188-207 (seg_bound)

```coq
(* ...and the tactic that uses it.  EVERY address-space bound a segment or a
   data block owes is a shift of the program's single `seg_fits_memory`, so a whole
   chain can thread ONE well-formedness fact instead of a bound per segment and
   per cut (ZZMladTail.linkFN threads two, Hrep and Hb, and every link after it
   would thread more).

   `seg_fits_bin` is applied at bound 0 purely to get the no-truncation fact
   `bv.bin (of_N (ia+h)) = ia+h`; the real inequality is then plain lia against
   the hypothesis.  Applying `seg_fits_Z` directly does NOT work: by the time the
   goal is reduced the byte count is a Z LITERAL, and unifying `Z.of_N ?b` with
   `20` would require inverting Z.of_N. *)
Ltac seg_bound :=
  unfold bv.unsigned;
  match goal with
  | [ H : seg_fits_memory ?i ?b |- context[bv.bin (@bv.of_N _ (?i + ?h))] ] =>
      rewrite (seg_fits_bin (i + h) 0%N (seg_fits_shift i b h 0%N ltac:(lia) H))
  | [ H : seg_fits_memory ?i ?b |- context[bv.bin (@bv.of_N _ ?i)] ] =>
      rewrite (seg_fits_bin i b H)
  end;
  unfold seg_fits_memory in *; lia.
```

### lines 209-218 (seg_addr_bin)

```coq
(* An in-range offset does not truncate either -- this packages the
   bv.bin_of_N_small rewrites (8 occurrences) with their side condition
   already discharged. *)
Lemma seg_addr_bin (ia bound off : N)
  (Hoff : (off <= bound)%N) (H : seg_fits_memory ia bound) :
  bv.bin (seg_addr ia off) = (ia + off)%N.
Proof.
  unfold seg_addr. apply bv.bin_of_N_small.
  pose proof lenAddr_rep. unfold seg_fits_memory in H. lia.
Qed.
```

### lines 220-233 (seg_addr_neq)

```coq
(* DISTINCT offsets give DISTINCT addresses.  This is the obligation every
   sliding-window loop body owes (two cells must not alias); the tail proved it
   inline as `bv_off_neq` with a bv.add_cancel_l/_r + bin_of_N_small + lia
   chain, once per use. *)
Lemma seg_addr_neq (ia bound o1 o2 : N)
  (H1 : (o1 <= bound)%N) (H2 : (o2 <= bound)%N) (Hne : o1 <> o2)
  (H : seg_fits_memory ia bound) :
  seg_addr ia o1 <> seg_addr ia o2.
Proof.
  intros HH. apply (f_equal (@bv.bin xlenbits)) in HH.
  rewrite (seg_addr_bin ia bound o1 H1 H) in HH.
  rewrite (seg_addr_bin ia bound o2 H2 H) in HH.
  unfold seg_fits_memory in H. lia.
Qed.
```

### lines 235-239 (seg_addr_step)

```coq
(* Advancing a window by d.  The tail proved this inline as `bv_shift4`,
   hardcoded at d = 4; every sliding loop needs it. *)
Lemma seg_addr_step (ia off d : N) :
  bv.add (seg_addr ia off) (@bv.of_N xlenbits d) = seg_addr ia (off + d).
Proof. unfold seg_addr. rewrite bv.of_N_add. f_equal. lia. Qed.
```

### lines 241-256 (exp2_xlenbits)

```coq
(* `lia` chokes on 2^32 while bv.exp2 xlenbits is folded (bv-pitfalls); this is
   the incantation, 5 copies of which were inline.

   It supplies the value as a HYPOTHESIS rather than rewriting the goal.  The
   `change (bv.exp2 xlenbits) with 4294967296%N; lia` form this replaces is a
   trap: it unfolds only the goal, so a bound that arrives as a hypothesis
   (`Hm : (m + 2 < bv.exp2 xlenbits)%N`) stays a DIFFERENT atom from the
   goal's literal and lia reports "Cannot find witness" on something it could
   have closed by treating both as the same opaque atom.  Handing lia the
   equation instead works in BOTH directions.

   Do NOT "improve" this to `rewrite ?exp2_xlenbits in *; lia`: `in *` fails
   here with the (very unhelpful) "assumptions should be named explicitly",
   measured 2026-09-10. *)
Lemma exp2_xlenbits : bv.exp2 xlenbits = 4294967296%N.
Proof. vm_compute; reflexivity. Qed.
```

### lines 258-258 (bv_bound)

```coq
Ltac bv_bound := pose proof exp2_xlenbits; lia.
```

### lines 731-731 (rc_X0)

```coq
Lemma rc_X0 : reg_convert X0 = None.     Proof. vm_compute; reflexivity. Qed.
```

### lines 732-732 (rc_X1)

```coq
Lemma rc_X1 : reg_convert X1 = Some x1.  Proof. vm_compute; reflexivity. Qed.
```

### lines 733-733 (rc_X2)

```coq
Lemma rc_X2 : reg_convert X2 = Some x2.  Proof. vm_compute; reflexivity. Qed.
```

### lines 734-734 (rc_X3)

```coq
Lemma rc_X3 : reg_convert X3 = Some x3.  Proof. vm_compute; reflexivity. Qed.
```

### lines 735-735 (rc_X4)

```coq
Lemma rc_X4 : reg_convert X4 = Some x4.  Proof. vm_compute; reflexivity. Qed.
```

### lines 736-736 (rc_T0)

```coq
Lemma rc_T0 : reg_convert T0 = Some x5.  Proof. vm_compute; reflexivity. Qed.
```

### lines 737-737 (rc_T1)

```coq
Lemma rc_T1 : reg_convert T1 = Some x6.  Proof. vm_compute; reflexivity. Qed.
```

### lines 738-738 (rc_T2)

```coq
Lemma rc_T2 : reg_convert T2 = Some x7.  Proof. vm_compute; reflexivity. Qed.
```

### lines 739-739 (rc_A0)

```coq
Lemma rc_A0 : reg_convert A0 = Some x10. Proof. vm_compute; reflexivity. Qed.
```

### lines 740-740 (rc_A1)

```coq
Lemma rc_A1 : reg_convert A1 = Some x11. Proof. vm_compute; reflexivity. Qed.
```

### lines 741-741 (rc_A2)

```coq
Lemma rc_A2 : reg_convert A2 = Some x12. Proof. vm_compute; reflexivity. Qed.
```

### lines 742-742 (rc_A3)

```coq
Lemma rc_A3 : reg_convert A3 = Some x13. Proof. vm_compute; reflexivity. Qed.
```

### lines 743-743 (rc_A4)

```coq
Lemma rc_A4 : reg_convert A4 = Some x14. Proof. vm_compute; reflexivity. Qed.
```

### lines 744-744 (rc_A5)

```coq
Lemma rc_A5 : reg_convert A5 = Some x15. Proof. vm_compute; reflexivity. Qed.
```

### lines 745-745 (rc_A6)

```coq
Lemma rc_A6 : reg_convert A6 = Some x16. Proof. vm_compute; reflexivity. Qed.
```

### lines 746-746 (rc_A7)

```coq
Lemma rc_A7 : reg_convert A7 = Some x17. Proof. vm_compute; reflexivity. Qed.
```

### lines 747-747 (rc_T3)

```coq
Lemma rc_T3 : reg_convert T3 = Some x28. Proof. vm_compute; reflexivity. Qed.
```

### lines 748-748 (rc_T4)

```coq
Lemma rc_T4 : reg_convert T4 = Some x29. Proof. vm_compute; reflexivity. Qed.
```

### lines 749-749 (rc_T5)

```coq
Lemma rc_T5 : reg_convert T5 = Some x30. Proof. vm_compute; reflexivity. Qed.
```

### lines 750-750 (rc_T6)

```coq
Lemma rc_T6 : reg_convert T6 = Some x31. Proof. vm_compute; reflexivity. Qed.
```

### lines 751-751 (rc_S0)

```coq
Lemma rc_S0 : reg_convert S0 = Some x8.  Proof. vm_compute; reflexivity. Qed.
```

### lines 752-752 (rc_S1)

```coq
Lemma rc_S1 : reg_convert S1 = Some x9.  Proof. vm_compute; reflexivity. Qed.
```

### lines 753-753 (rc_S2)

```coq
Lemma rc_S2 : reg_convert S2 = Some x18. Proof. vm_compute; reflexivity. Qed.
```

### lines 754-754 (rc_S3)

```coq
Lemma rc_S3 : reg_convert S3 = Some x19. Proof. vm_compute; reflexivity. Qed.
```

### lines 756-763 (reg_reduce)

```coq
Ltac reg_reduce :=
  unfold asn_regidx_pts;
  rewrite ?rc_X0; rewrite ?rc_X1; rewrite ?rc_X2; rewrite ?rc_X3;
  rewrite ?rc_X4; rewrite ?rc_T0; rewrite ?rc_T1; rewrite ?rc_T2;
  rewrite ?rc_A0; rewrite ?rc_A1; rewrite ?rc_A2; rewrite ?rc_A3;
  rewrite ?rc_A4; rewrite ?rc_A5; rewrite ?rc_A6; rewrite ?rc_A7;
  rewrite ?rc_T3; rewrite ?rc_T4; rewrite ?rc_T5; rewrite ?rc_T6;
  rewrite ?rc_S0; rewrite ?rc_S1; rewrite ?rc_S2; rewrite ?rc_S3.
```

### lines 791-797 (counter_after_step)

```coq
(* The counter's update, as the machine does it: RISC-V sign-extends the
   12-bit immediate and ADDS, so a decrement by one is `+ 0xFFFFFFFF`.  Do not
   "simplify" this to a bvsub -- the contract must match the term the executor
   produces or the VC will not discharge (measured 2026-09-11). *)
Definition counter_after_step {Σ} (imm : Val ty_xlenbits) (t : Term Σ ty_xlenbits)
    : Term Σ ty_xlenbits :=
  term_binop bop.bvadd t (term_val ty_xlenbits imm).
```

### lines 799-809 (gen_loop_bounds)

```coq
(* Address-space bounds, one per base the loop uses.  Generated rather than
   written, because forgetting one fails late and confusingly. *)
Definition gen_loop_bounds {Σ : LCtx}
    (bs : list (Term Σ ty_xlenbits * N)) : Assertion Σ :=
  List.fold_right
    (fun (b : Term Σ ty_xlenbits * N) (acc : Assertion Σ) =>
       (asn.formula (formula_relop bop.le
          (term_binop bop.plus (term_unop uop.unsigned (fst b))
             (term_val ty.int (Z.of_N (snd b))))
          (term_val ty.int (Z.of_N lenAddr))) ∗ acc)%asn)
    ⊤%asn bs.
```

### lines 839-848 (LoopShape)

```coq
(* ========================================================================= *)
Record LoopShape : Type := MkLoopShape
  { shape_first_instr : nat    (* the head, as a list index                   *)
  ; shape_num_instrs  : nat    (* head .. back edge, INCLUSIVE                *)
  ; shape_exit_off    : N      (* fall-through, RELATIVE to the head          *)
  ; shape_fuel        : nat
  ; shape_branch_op   : BOP    (* the back edge's condition and its operands, *)
  ; shape_branch_rs1  : RegIdx (* kept so the guards can be built without     *)
  ; shape_branch_rs2  : RegIdx (* decoding the instruction a second time      *)
  }.
```

### lines 850-876 (loop_shape_at)

```coq
(* The four ways `back` can fail to be a back edge, each answered with None
   rather than with a plausible-looking shape: it must exist, be a B-type
   branch, jump BACKWARDS by a multiple of the instruction width, and not
   jump off the front of the list.  A `Some` is then a real claim that
   indices `first .. back` are a loop body entered at `first`. *)
Definition loop_shape_at (prog : list AnnotInstr) (back slack : nat)
    : option LoopShape :=
  match nth_error prog back with
  | Some ai =>
      match ai_instr ai with
      | BTYPE imm rs2 rs1 op =>
          let off      := bv.signed imm in
          let back_off := (4 * Z.of_nat back)%Z in
          if (off <? 0)%Z then
            if (Z.rem off 4 =? 0)%Z then
              if (0 <=? back_off + off)%Z then
                let first := Z.to_nat ((back_off + off) / 4) in
                let num   := S (back - first) in
                Some (MkLoopShape first num (4 * N.of_nat num)%N (num + slack)
                        op rs1 rs2)
              else None
            else None
          else None
      | _ => None
      end
  | None => None
  end.
```

### lines 878-881 (loop_shape_bogus)

```coq
(* An empty body is the safe junk value: it makes the loop's instruction
   table empty, so the failure is immediate and local rather than subtle. *)
Definition loop_shape_bogus : LoopShape :=
  MkLoopShape 0 0 0%N 0 RISCV_BEQ bv.zero bv.zero.
```

### lines 883-887 (loop_shape)

```coq
Definition loop_shape (prog : list AnnotInstr) (back slack : nat) : LoopShape :=
  match loop_shape_at prog back slack with
  | Some sh => sh
  | None    => loop_shape_bogus
  end.
```

### lines 889-892 (loop_shape_found)

```coq
(* `Proof. vm_compute. reflexivity. Qed.` -- says "index `back` is not a back
   edge" AT the LoopSpec, instead of as a False in its VC ten minutes later. *)
Definition loop_shape_found (prog : list AnnotInstr) (back slack : nat) : bool :=
  match loop_shape_at prog back slack with Some _ => true | None => false end.
```

### lines 894-946 (shape_guards)

```coq
(* THE BRANCH, AS THE RECORD'S TWO GUARD FIELDS.  `c` is the counter's
   POST-step value, so the caller never re-writes the head-decrements-then-
   branch-tests off-by-one; `other` is the Sigma-level name for whatever the
   branch's OTHER operand holds, which is the one thing no CFG pass can
   supply.

   THIS IS NOT the mechanical relop flip the record's comment warns against.
   It is a TABLE, one row per BOP, each row naming the exact complement --
   available for all six because RISC-V's branch conditions are equality and
   two total orders, so `not (a < b)` really is `b <= a` at the same
   signedness.  A generic `formula_not` would have been the unsound shortcut;
   six explicit rows are not.  Operand ORDER is preserved rather than
   normalised (the eq/neq rows could swap and mean the same thing) because
   the solver matches terms syntactically. *)
Definition shape_guards {Σ : LCtx} (sh : LoopShape) (ctr : RegIdx)
    (other : Term Σ ty_xlenbits)
    : (Term Σ ty_xlenbits -> Formula Σ) * (Term Σ ty_xlenbits -> Formula Σ) :=
  if bv.eqb ctr (shape_branch_rs1 sh) then
    match shape_branch_op sh with
    | RISCV_BEQ  => (fun c => formula_relop bop.eq    c other,
                     fun c => formula_relop bop.neq   c other)
    | RISCV_BNE  => (fun c => formula_relop bop.neq   c other,
                     fun c => formula_relop bop.eq    c other)
    | RISCV_BLT  => (fun c => formula_relop bop.bvslt c other,
                     fun c => formula_relop bop.bvsle other c)
    | RISCV_BGE  => (fun c => formula_relop bop.bvsle other c,
                     fun c => formula_relop bop.bvslt c other)
    | RISCV_BLTU => (fun c => formula_relop bop.bvult c other,
                     fun c => formula_relop bop.bvule other c)
    | RISCV_BGEU => (fun c => formula_relop bop.bvule other c,
                     fun c => formula_relop bop.bvult c other)
    end
  else if bv.eqb ctr (shape_branch_rs2 sh) then
    (* the counter is the branch's SECOND operand, so every row is the mirror
       of the one above -- `c` and `other` trade places, the relops do not. *)
    match shape_branch_op sh with
    | RISCV_BEQ  => (fun c => formula_relop bop.eq    other c,
                     fun c => formula_relop bop.neq   other c)
    | RISCV_BNE  => (fun c => formula_relop bop.neq   other c,
                     fun c => formula_relop bop.eq    other c)
    | RISCV_BLT  => (fun c => formula_relop bop.bvslt other c,
                     fun c => formula_relop bop.bvsle c other)
    | RISCV_BGE  => (fun c => formula_relop bop.bvsle c other,
                     fun c => formula_relop bop.bvslt other c)
    | RISCV_BLTU => (fun c => formula_relop bop.bvult other c,
                     fun c => formula_relop bop.bvule c other)
    | RISCV_BGEU => (fun c => formula_relop bop.bvule c other,
                     fun c => formula_relop bop.bvult other c)
    end
  else
    (* the named counter is neither operand: an unsatisfiable guard, so the
       body contract fails rather than quietly testing something else. *)
    (fun _ => formula_false, fun _ => formula_false).
```

### lines 948-950 (shape_guard)

```coq
Definition shape_guard {Σ : LCtx} (sh : LoopShape) (ctr : RegIdx)
    (other : Term Σ ty_xlenbits) : Term Σ ty_xlenbits -> Formula Σ :=
  fst (shape_guards sh ctr other).
```

### lines 952-954 (shape_exit_guard)

```coq
Definition shape_exit_guard {Σ : LCtx} (sh : LoopShape) (ctr : RegIdx)
    (other : Term Σ ty_xlenbits) : Term Σ ty_xlenbits -> Formula Σ :=
  snd (shape_guards sh ctr other).
```

### lines 956-1008 (loop_shape_at_spec)

```coq
(* WHAT A `Some` MEANS.  The two facts a LoopSpec built from a shape relies on
   and cannot check for itself: the branch at `back` really does target the
   head -- which is what makes loop_body_contract's exit target `0%N` correct
   -- and the body really does run from the head through that branch, which is
   what makes shape_exit_off the fall-through. *)
Lemma loop_shape_at_spec (prog : list AnnotInstr) (back slack : nat)
    (sh : LoopShape) (H : loop_shape_at prog back slack = Some sh) :
  exists (imm : bv 13) (ai : AnnotInstr),
    nth_error prog back = Some ai
    /\ @eq AST (ai_instr ai)
          (BTYPE imm (shape_branch_rs2 sh) (shape_branch_rs1 sh)
             (shape_branch_op sh))
    (* the back edge lands on the head.  Spelled with @eq/Z.mul rather than
       infix: asn.notations' `=`/`*` are in scope here and would elaborate
       these plain Z's against Term _ ty.int (see rocq-pitfalls). *)
    /\ @eq Z (Z.add (Z.mul 4 (Z.of_nat back)) (bv.signed imm))
             (Z.mul 4 (Z.of_nat (shape_first_instr sh)))
    (* the body is head .. back inclusive, so the fall-through is one past *)
    /\ Nat.le (shape_first_instr sh) back
    /\ @eq nat (shape_num_instrs sh) (S (Nat.sub back (shape_first_instr sh)))
    /\ @eq N (shape_exit_off sh) (N.mul 4 (N.of_nat (shape_num_instrs sh))).
Proof.
  unfold loop_shape_at in H.
  destruct (nth_error prog back) as [ai|] eqn:Hai; [|discriminate].
  destruct (ai_instr ai) eqn:Hi; try discriminate.
  destruct (bv.signed imm <? 0)%Z eqn:Hneg; [|discriminate].
  destruct (Z.rem (bv.signed imm) 4 =? 0)%Z eqn:Hrem; [|discriminate].
  destruct (0 <=? 4 * Z.of_nat back + bv.signed imm)%Z eqn:Hlo; [|discriminate].
  apply Z.ltb_lt in Hneg. apply Z.eqb_eq in Hrem. apply Z.leb_le in Hlo.
  injection H as <-.
  exists imm, ai.
  cbn [shape_first_instr shape_num_instrs shape_exit_off shape_fuel
       shape_branch_op shape_branch_rs1 shape_branch_rs2].
  assert (H4 : (4 <> 0)%Z) by lia.
  (* the alignment test is stated with Z.rem, which lia does NOT connect to
     divisibility on its own -- hence the explicit Z.rem_divide step. *)
  assert (Hd : (4 | 4 * Z.of_nat back + bv.signed imm)%Z).
  { apply Z.divide_add_r.
    - apply Z.divide_factor_l.
    - exact (proj1 (Z.rem_divide (bv.signed imm) 4 H4) Hrem). }
  assert (Hpos : (0 <= (4 * Z.of_nat back + bv.signed imm) / 4)%Z).
  { apply Z.div_pos; lia. }
  (* the head index is EXACT: Z.to_nat o (/4) undoes the 4.  Spelled with
     @eq/Z.mul for the same reason as the statement -- infix `=`/`*` here
     parse against Term _ ty.int. *)
  assert (Hex : @eq Z
                  (Z.mul 4 (Z.of_nat (Z.to_nat
                     (Z.div (Z.add (Z.mul 4 (Z.of_nat back)) (bv.signed imm)) 4))))
                  (Z.add (Z.mul 4 (Z.of_nat back)) (bv.signed imm))).
  { rewrite (Z2Nat.id _ Hpos). destruct Hd as [k Hk]. rewrite Hk.
    rewrite (Z.div_mul k 4 H4). lia. }
  repeat split; try reflexivity; try exact Hi; lia.
Qed.
```

### lines 1011-1047 (instr_writes)

```coq
(* ---- C1, CONTINUED: THE COUNTER'S STEP ----------------------------------

   The last `LoopSpec` field that has to silently agree with the code.  It is
   also the one whose being wrong is hardest to see: the step feeds
   `counter_after_step`, so a wrong value does not make the loop look wrong,
   it makes it look like a DIFFERENT loop -- and C2 and C3 both read their
   strides off it, so one typo propagates into the latch and the trip bound.

   Deriving it needs the counter's REGISTER, which no CFG pass can supply (it
   is the user's choice of which register the loop is "about"), so this is a
   separate function from `loop_shape` rather than another of its fields.

   WHAT MAKES IT MORE THAN A SCAN.  Looking for an `addi ctr, ctr, k` and
   taking `k` would be wrong in a way that fails silently: if the body ALSO
   writes `ctr` some other way (`add ctr, ctr, rX`, a `lw` into it), the step
   is not constant and the whole affine model is void, but a scan that only
   looks at ADDIs would report a confident, wrong answer.  So the body is
   scanned for EVERY write to `ctr`, and the answer is `None` unless there is
   exactly one and it is a constant-immediate self-increment.  Refusing beats
   guessing here, because the guess is what C2 and C3 build on. *)
Definition instr_writes (i : AST) : option RegIdx :=
  match i with
  | RTYPE _ _ rd _         => Some rd
  | ITYPE _ _ rd _         => Some rd
  | SHIFTIOP _ _ rd _      => Some rd
  | UTYPE _ rd _           => Some rd
  | RISCV_JAL _ rd         => Some rd
  | RISCV_JALR _ _ rd      => Some rd
  | LOAD _ _ rd _ _        => Some rd
  | CSR _ _ rd _ _         => Some rd
  (* QUALIFIED: `Import Assembly` puts a smart constructor named MUL in
     scope, which shadows the AST one and cannot appear in a pattern. *)
  | Base.MUL _ _ rd _ _ _  => Some rd
  | BTYPE _ _ _ _          => None   (* branches and stores write no register *)
  | STORE _ _ _ _          => None
  | ECALL | EBREAK | MRET  => None
  end.
```

### lines 1049-1051 (loop_body_slice)

```coq
Definition loop_body_slice (prog : list AnnotInstr) (sh : LoopShape)
    : list AnnotInstr :=
  List.firstn (shape_num_instrs sh) (List.skipn (shape_first_instr sh) prog).
```

### lines 1053-1057 (writes_to)

```coq
Definition writes_to (ctr : RegIdx) (ai : AnnotInstr) : bool :=
  match instr_writes (ai_instr ai) with
  | Some r => bv.eqb r ctr
  | None   => false
  end.
```

### lines 1059-1073 (loop_ctr_step_at)

```coq
Definition loop_ctr_step_at (prog : list AnnotInstr) (sh : LoopShape)
    (ctr : RegIdx) : option (Val ty_xlenbits) :=
  match List.filter (writes_to ctr) (loop_body_slice prog sh) with
  | ai :: nil =>
      match ai_instr ai with
      | ITYPE imm rs1 _ RISCV_ADDI =>
          (* self-increment, not merely a write: `addi ctr, rX, k` with
             rX <> ctr sets the counter rather than advancing it. *)
          if bv.eqb rs1 ctr
          then Some (@bv.of_Z xlenbits (bv.signed imm))
          else None
      | _ => None
      end
  | _ => None
  end.
```

### lines 1075-1084 (loop_ctr_step)

```coq
(* Total, like `loop_shape`, and for the same reason -- nothing here is
   trusted.  The junk value is a ZERO step, which is the loudest one
   available: `loop_latch_*_affine` all demand `0 < stride`, so a loop built
   on a failed derivation cannot have its latch discharged. *)
Definition loop_ctr_step (prog : list AnnotInstr) (sh : LoopShape)
    (ctr : RegIdx) : Val ty_xlenbits :=
  match loop_ctr_step_at prog sh ctr with
  | Some s => s
  | None   => bv.zero
  end.
```

### lines 1086-1088 (loop_ctr_step_found)

```coq
Definition loop_ctr_step_found (prog : list AnnotInstr) (sh : LoopShape)
    (ctr : RegIdx) : bool :=
  match loop_ctr_step_at prog sh ctr with Some _ => true | None => false end.
```

### lines 1090-1117 (loop_ctr_step_at_spec)

```coq
(* WHAT A `Some` MEANS: the body writes `ctr` exactly once, that write is a
   constant self-increment, and the step is its sign-extended immediate.  The
   first conjunct is the one worth having -- it is what licenses treating the
   counter as affine at all. *)
Lemma loop_ctr_step_at_spec (prog : list AnnotInstr) (sh : LoopShape)
    (ctr : RegIdx) (s : Val ty_xlenbits)
    (H : loop_ctr_step_at prog sh ctr = Some s) :
  exists (imm : bv 12) (rd : RegIdx) (ai : AnnotInstr),
    @eq (list AnnotInstr)
      (List.filter (writes_to ctr) (loop_body_slice prog sh)) (cons ai nil)
    /\ @eq AST (ai_instr ai) (ITYPE imm ctr rd RISCV_ADDI)
    /\ @eq (Val ty_xlenbits) s (@bv.of_Z xlenbits (bv.signed imm)).
Proof.
  unfold loop_ctr_step_at in H.
  destruct (List.filter (writes_to ctr) (loop_body_slice prog sh))
    as [|ai tl] eqn:Hf; [discriminate|].
  destruct tl; [|discriminate].
  destruct (ai_instr ai) eqn:Hi; try discriminate.
  destruct op; try discriminate.
  destruct (bv.eqb rs1 ctr) eqn:Hr; [|discriminate].
  (* bv.eqb_spec is a `reflect`, not an iff, so it cannot be applied to Hr
     directly. *)
  assert (rs1 = ctr) as -> by (destruct (bv.eqb_spec rs1 ctr); congruence).
  injection H as <-.
  (* `repeat split` closes the two reflexivity conjuncts itself -- `split` is
     `constructor`, and eq_refl is one. *)
  exists imm, rd, ai. repeat split; exact Hi.
Qed.
```

### lines 1170-1175 (loop_base)

```coq
(* THE SIX DERIVED TERMS (C4).  Each is `term_var <name>` at one more binder
   than the last; `loop_base` and `loop_counter_pre` are DEFINITIONALLY the `term_var "q"` /
   `term_var "p1"` the LoopSpec literals used to spell out, so collapsing the
   fields changed no contract and re-proved no VC. *)
Definition loop_base {Σ : LCtx} (ls : LoopSpec Σ) : Term Σ ty_xlenbits :=
  @term_var Σ (loop_base_var ls) ty_xlenbits (loop_base_in ls).
```

### lines 1176-1178 (loop_base_pre)

```coq
Definition loop_base_pre {Σ : LCtx} (ls : LoopSpec Σ)
    : Term (Σ ▻ "a"∷ty_xlenbits) ty_xlenbits :=
  @term_var _ (loop_base_var ls) ty_xlenbits (ctx.in_succ (loop_base_in ls)).
```

### lines 1179-1181 (loop_base_post)

```coq
Definition loop_base_post {Σ : LCtx} (ls : LoopSpec Σ)
    : Term (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) ty_xlenbits :=
  @term_var _ (loop_base_var ls) ty_xlenbits (ctx.in_succ (ctx.in_succ (loop_base_in ls))).
```

### lines 1183-1185 (loop_counter_pre)

```coq
Definition loop_counter_pre {Σ : LCtx} (ls : LoopSpec Σ)
    : Term (Σ ▻ "a"∷ty_xlenbits) ty_xlenbits :=
  @term_var _ (loop_counter_var ls) ty_xlenbits (ctx.in_succ (loop_counter_in ls)).
```

### lines 1186-1188 (loop_counter_post)

```coq
Definition loop_counter_post {Σ : LCtx} (ls : LoopSpec Σ)
    : Term (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) ty_xlenbits :=
  @term_var _ (loop_counter_var ls) ty_xlenbits (ctx.in_succ (ctx.in_succ (loop_counter_in ls))).
```

### lines 1189-1193 (loop_counter_post_ex)

```coq
Definition loop_counter_post_ex {Σ : LCtx} (ls : LoopSpec Σ)
    : Term (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits ▻ "c"∷ty_xlenbits)
           ty_xlenbits :=
  @term_var _ (loop_counter_var ls) ty_xlenbits
    (ctx.in_succ (ctx.in_succ (ctx.in_succ (loop_counter_in ls)))).
```

### lines 1204-1211 (inst_loop_base_pre)

```coq
(* What loop_base_pre's extra binder costs: nothing.  This is why the composition
   lemmas need only the BARE placement fact -- the "a"-context one follows.
   (Before C4 the two were independent fields and both had to be supplied.) *)
Lemma inst_loop_base_pre {Σ : LCtx} (ls : LoopSpec Σ) (i : Valuation Σ)
  (w : RelVal ty_xlenbits) :
  inst (T := fun Σ => Term Σ ty_xlenbits) (loop_base_pre ls) (i.["a"∷ty_xlenbits ↦ w])
  = inst (T := fun Σ => Term Σ ty_xlenbits) (loop_base ls) i.
Proof. reflexivity. Qed.
```

### lines 1213-1223 (loop_code_extent)

```coq
(* THE LOOP'S OWN CODE EXTENT, 4 bytes per instruction of `loop_code`.  This
   used to be written by hand as the LEADING entry of
   loop_data_bounds_pre/loop_data_bounds_post, where it had to agree with the
   instruction count and could silently drift; 7/7 loops in the tree had all
   three equal.  It is now derived, and ls_bases_* carry DATA bases only.
   Spelled over `strip (loop_code ls)` ON PURPOSE: that is exactly the bound
   gen_seg_contract emits for the loop's contract (`4 * |code|` with
   code := strip (loop_code ls)), so the invariant's bound conjunct and the
   contract's are SYNTACTICALLY equal and frame by name. *)
Definition loop_code_extent {Σ : LCtx} (ls : LoopSpec Σ) : N :=
  (4 * N.of_nat (length (strip (loop_code ls))))%N.
```

### lines 1225-1232 (loop_all_bounds_pre)

```coq
(* EVERY base the loop uses, code first.  The code entry used to be written by
   hand as the head of loop_data_bounds_pre/loop_data_bounds_post; deriving it is what lets
   loop_code_extent stay the single source of truth, and it keeps the frames below
   SYMMETRIC and shaped exactly as they were before A3 -- which is why
   loop_frame_transfer, loop_back_edge and loop_runs needed no restructuring. *)
Definition loop_all_bounds_pre {Σ : LCtx} (ls : LoopSpec Σ)
    : list (Term (Σ ▻ "a"∷ty_xlenbits) ty_xlenbits * N) :=
  (loop_base_pre ls, loop_code_extent ls) :: loop_data_bounds_pre ls.
```

### lines 1234-1236 (loop_all_bounds_post)

```coq
Definition loop_all_bounds_post {Σ : LCtx} (ls : LoopSpec Σ)
    : list (Term (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) ty_xlenbits * N) :=
  (loop_base_post ls, loop_code_extent ls) :: loop_data_bounds_post ls.
```

### lines 1238-1245 (gen_loop_frame_pre)

```coq
(* What is the same at entry and exit.  Written once per context because a
   Term does not weaken; the two must agree, and that is a real proof
   obligation at composition, not a convention. *)
Definition gen_loop_frame_pre {Σ : LCtx} (ls : LoopSpec Σ)
    : Assertion (Σ ▻ "a"∷ty_xlenbits) :=
  ( gen_loop_bounds (loop_all_bounds_pre ls)
    ∗ gen_regs_at (loop_base_pre ls) (loop_regs ls)
    ∗ loop_extra_pre ls )%asn.
```

### lines 1247-1251 (gen_loop_frame_post)

```coq
Definition gen_loop_frame_post {Σ : LCtx} (ls : LoopSpec Σ)
    : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( gen_loop_bounds (loop_all_bounds_post ls)
    ∗ gen_regs_at (loop_base_post ls) (loop_regs ls)
    ∗ loop_extra_post ls )%asn.
```

### lines 1253-1267 (gen_loop_state)

```coq
(* The counter and the frame.  SHARED by the contracts' preconditions and the
   invariant, which differ only in what each adds.

   MIND THE minimal_pre.  CFG_VC_triple already wraps a precondition in
   extend_to_minimal_pre, so gen_loop_contract_pre must NOT carry it -- a second copy
   makes the pre demand two and the post return one, i.e. the body consumes
   cur_privilege / inv_leakage every trip and can only run ONCE.  That still
   VERIFIES, so it fails late and only at composition; it is the amBody_post
   bug, and it bit this file too.  The INVARIANT does carry minimal_pre,
   because it describes the whole state at the loop head. *)
Definition gen_loop_state {Σ : LCtx} (ls : LoopSpec Σ)
    : Assertion (Σ ▻ "a"∷ty_xlenbits) :=
  ( loop_counter_reg ls ↦ᵣ loop_counter_pre ls
    ∗ asn.formula (formula_secLeak (loop_counter_pre ls))
    ∗ gen_loop_frame_pre ls )%asn.
```

### lines 1269-1271 (gen_loop_at_head)

```coq
Definition gen_loop_at_head {Σ : LCtx} (ls : LoopSpec Σ)
    : Assertion (Σ ▻ "a"∷ty_xlenbits) :=
  ( gen_loop_state ls ∗ minimal_pre )%asn.
```

### lines 1276-1290 (gen_loop_contract_pre)

```coq
(* NOT `gen_loop_state ∗ guard`, since A3: this is what the contract hands to
   gen_seg_contract as its `extra_pre`, and gen_seg_contract emits the code
   bound and the register block ITSELF.  So this is gen_loop_state MINUS those
   two, plus the branch decision -- and gen_loop_at_head, which is the invariant's
   view, still carries all of it.  The two therefore have the same conjuncts in
   a different order, which is why loop_body_trip's HPre is an iFrame and not a
   rewrite. *)
Definition gen_loop_contract_pre {Σ : LCtx} (ls : LoopSpec Σ)
    (g : Term (Σ ▻ "a"∷ty_xlenbits) ty_xlenbits -> Formula (Σ ▻ "a"∷ty_xlenbits))
    : Assertion (Σ ▻ "a"∷ty_xlenbits) :=
  ( loop_counter_reg ls ↦ᵣ loop_counter_pre ls
    ∗ asn.formula (formula_secLeak (loop_counter_pre ls))
    ∗ gen_loop_bounds (loop_data_bounds_pre ls)
    ∗ loop_extra_pre ls
    ∗ asn.formula (g (counter_after_step (loop_counter_step ls) (loop_counter_pre ls))) )%asn.
```

### lines 1292-1303 (gen_loop_contract_post)

```coq
(* The body's post binds a FRESH variable and states the decrement as a PURE
   equation, rather than putting the computed term in the spatial part.  That
   is what lets the back edge frame like any other cut (measured: it removes
   the valuation-crossing rewrite entirely). *)
Definition gen_loop_contract_post {Σ : LCtx} (ls : LoopSpec Σ)
    : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  ( asn.exist "c" ty_xlenbits
      ( loop_counter_reg ls ↦ᵣ term_var "c"
        ∗ asn.formula (formula_relop bop.eq (term_var "c")
                         (counter_after_step (loop_counter_step ls) (loop_counter_post_ex ls)))
        ∗ asn.formula (formula_secLeak (term_var "c")) )
    ∗ gen_loop_frame_post ls )%asn.
```

### lines 1305-1331 (gen_loop_contract)

```coq
(* A3 (PLAN-loop-automation.md): a loop's contract IS an ordinary segment
   contract, entered at head 0 of its own code base.  It used to build a
   MkCFGVerifierContract by hand, which meant loop_final_contract could compose with a
   following segment but could not be STATED in segment vocabulary.

   What changed in the generated contract, and why none of it is cosmetic:
     - the precondition is now gen_seg_contract's layout (pc-eq, code bound,
       extra, registers LAST) rather than the loop generator's.  Conjunct order
       moves consume-scan positions, so this was measured, not assumed --
       ZZSpikeA3.v verifies both of loop D's contracts, the shape with two
       walking pointers, two cells and three base bounds;
     - cfg_placement is the bare `loop_base`
       (since 2026-09-25: gen_seg_contract no longer adds a head offset, so
       the `+ 0` the composition lemmas used to strip is gone);
     - cfg_exit is `exit_of_off (loop_base ls) target`, the target relative
       to the loop's own head. *)
Definition gen_loop_contract {Σ : LCtx} (ls : LoopSpec Σ)
    (g : Term (Σ ▻ "a"∷ty_xlenbits) ty_xlenbits -> Formula (Σ ▻ "a"∷ty_xlenbits))
    (target : N)
    (post : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits))
    : @CFGVerifierContract Σ :=
  (* `strip`: gen_seg_contract wants the SPEC side, while LoopSpec carries the
     annotated code the VC runs on. *)
  gen_seg_contract (loop_base ls) (loop_base_pre ls)
    (strip (loop_code ls))
    target (loop_fuel ls) (loop_regs ls)
    (gen_loop_contract_pre ls g) post.
```

### lines 1370-1373 (gen_seg_place)

```coq
  (* All three are eq_refl since the contract became self-contained: there is
     no head offset left to add to the placement or subtract from a target. *)
  Lemma gen_seg_place : cfg_placement c = base.
  Proof. reflexivity. Qed.
```

### lines 1375-1376 (gen_seg_instrs)

```coq
  Lemma gen_seg_instrs : @eq (list AST) (cfg_instrs c) code.
  Proof. reflexivity. Qed.
```

### lines 1378-1379 (gen_seg_exit)

```coq
  Lemma gen_seg_exit : cfg_exit c = exit_of_off base target.
  Proof. reflexivity. Qed.
```

### lines 1382-1388 (gen_loop_place)

```coq
(* THE FOUR PROJECTIONS the composition lemmas use, so they never cbn through
   gen_seg_contract.  All eq_refl. *)
Lemma gen_loop_place {Σ : LCtx} (ls : LoopSpec Σ)
    (g : Term (Σ ▻ "a"∷ty_xlenbits) ty_xlenbits -> Formula (Σ ▻ "a"∷ty_xlenbits))
    (target : N) (post : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits)) :
  cfg_placement (gen_loop_contract ls g target post) = loop_base ls.
Proof. reflexivity. Qed.
```

### lines 1390-1394 (gen_loop_instrs)

```coq
Lemma gen_loop_instrs {Σ : LCtx} (ls : LoopSpec Σ)
    (g : Term (Σ ▻ "a"∷ty_xlenbits) ty_xlenbits -> Formula (Σ ▻ "a"∷ty_xlenbits))
    (target : N) (post : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits)) :
  cfg_instrs (gen_loop_contract ls g target post) = strip (loop_code ls).
Proof. reflexivity. Qed.
```

### lines 1396-1400 (gen_loop_annot)

```coq
(* THE ANNOTATED CODE a loop's contracts are verified against -- the same code
   `cfg_instrs` names in AST form.  Kept as a PROJECTION so every loop caller's
   premise stays spelled `cfg_vc (loop_body_contract ls) (gen_loop_annot ls)`. *)
Definition gen_loop_annot {Σ : LCtx} (ls : LoopSpec Σ) : list AnnotInstr :=
  loop_code ls.
```

### lines 1402-1406 (gen_loop_annot_strip)

```coq
Lemma gen_loop_annot_strip {Σ : LCtx} (ls : LoopSpec Σ)
    (g : Term (Σ ▻ "a"∷ty_xlenbits) ty_xlenbits -> Formula (Σ ▻ "a"∷ty_xlenbits))
    (target : N) (post : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits)) :
  strip (gen_loop_annot ls) = cfg_instrs (gen_loop_contract ls g target post).
Proof. reflexivity. Qed.
```

### lines 1408-1413 (gen_loop_exit)

```coq
Lemma gen_loop_exit {Σ : LCtx} (ls : LoopSpec Σ)
    (g : Term (Σ ▻ "a"∷ty_xlenbits) ty_xlenbits -> Formula (Σ ▻ "a"∷ty_xlenbits))
    (target : N) (post : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits)) :
  cfg_exit (gen_loop_contract ls g target post)
  = exit_of_off (loop_base ls) target.
Proof. reflexivity. Qed.
```

### lines 1415-1418 (loop_body_contract)

```coq
(* BODY: guard holds, back edge to the head (offset 0 -- the loop is stated
   against its own entry address). *)
Definition loop_body_contract {Σ : LCtx} (ls : LoopSpec Σ) : @CFGVerifierContract Σ :=
  gen_loop_contract ls (loop_guard ls) 0%N (gen_loop_contract_post ls).
```

### lines 1420-1426 (loop_final_contract)

```coq
(* FINAL: the guard fails, fall out to loop_exit_off.  Its postcondition is the
   caller's -- that is the cut into whatever follows the loop, and it is
   genuine specification. *)
Definition loop_final_contract {Σ : LCtx} (ls : LoopSpec Σ)
    (post : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits))
    : @CFGVerifierContract Σ :=
  gen_loop_contract ls (loop_exit_guard ls) (loop_exit_off ls) post.
```

### lines 1429-1432 (seg_addr_0)

```coq
(* head 0 is not definitionally `+ 0`, so the two shapes the composition needs
   get their own one-liners. *)
Lemma seg_addr_0 (ia : N) : seg_addr ia 0 = @bv.of_N xlenbits ia.
Proof. unfold seg_addr. f_equal. lia. Qed.
```

### lines 1434-1444 (inst_addr_plus)

```coq
(* Carrying an address fact across a `+ off`.  Until 2026-09-25 every loop's
   cfg_placement was `loop_base + 0` (gen_seg_contract added a head offset),
   and these were how the composition lemmas stripped it; the placement is now
   the bare base, so they remain only as general address algebra. *)
Lemma inst_addr_plus {R : LCtx} (t : Term R ty_xlenbits) (iota : Valuation R)
  (q : bv xlenbits) (off : N)
  (H : inst (T := fun Σ => Term Σ ty_xlenbits) t iota = ty.SyncVal q) :
  inst (T := fun Σ => Term Σ ty_xlenbits)
    (term_binop bop.bvadd t (term_val ty_xlenbits (bv.of_N off))) iota
  = ty.SyncVal (bv.add q (@bv.of_N xlenbits off)).
Proof. cbn. now rewrite H. Qed.
```

### lines 1446-1455 (inst_addr_plus0)

```coq
Lemma inst_addr_plus0 {R : LCtx} (t : Term R ty_xlenbits) (iota : Valuation R)
  (q : bv xlenbits)
  (H : inst (T := fun Σ => Term Σ ty_xlenbits) t iota = ty.SyncVal q) :
  inst (T := fun Σ => Term Σ ty_xlenbits)
    (term_binop bop.bvadd t (term_val ty_xlenbits (bv.of_N 0))) iota
  = ty.SyncVal q.
Proof.
  rewrite (inst_addr_plus t iota q 0 H). do 2 f_equal.
  apply bv.add_zero_r.
Qed.
```

### lines 1457-1473 (bv_of_N_wrap_dec)

```coq
(* The counter step of a COUNTED loop, at the bitvector level.  `addi ctr,ctr,-s`
   assembles to an add of the wrap-around literal `2^32 - s` (RISC-V has no
   subtract-immediate), so every counted loop's trip-to-trip transfer needs
   exactly this rewrite.  Unconditional in `m`: it is the wrap that makes it
   true, not a no-overflow side condition -- the `dvP`-style bound a loop
   carries is for its GUARD, not for this step. *)
Lemma bv_of_N_wrap_dec (s m : N) (Hs : (s <= bv.exp2 xlenbits)%N) :
  bv.add (@bv.of_N xlenbits (m + s)) (@bv.of_N xlenbits (bv.exp2 xlenbits - s))
  = @bv.of_N xlenbits m.
Proof.
  rewrite bv.of_N_add.
  replace (m + s + (bv.exp2 xlenbits - s))%N with (m + bv.exp2 xlenbits)%N by lia.
  rewrite <- (bv.of_N_add (n := xlenbits) m (bv.exp2 xlenbits)).
  replace (@bv.of_N xlenbits (bv.exp2 xlenbits)) with (@bv.zero xlenbits)
    by (vm_compute; reflexivity).
  now rewrite bv.add_zero_r.
Qed.
```

### lines 1496-1522 (loop_latch_neq)

```coq
Lemma loop_latch_neq {R : LCtx} (ls : LoopSpec R)
  (i : Valuation (R ▻ "a"∷ty_xlenbits))
  (e : Term (R ▻ "a"∷ty_xlenbits) ty_xlenbits) (kv w ev : N)
  (Hg : loop_guard ls = fun t => formula_relop bop.neq t e)
  (Hk : inst (T := fun Σ => Term Σ ty_xlenbits) (loop_counter_pre ls) i
        = ty.SyncVal (@bv.of_N xlenbits kv))
  (He : inst (T := fun Σ => Term Σ ty_xlenbits) e i
        = ty.SyncVal (@bv.of_N xlenbits ev))
  (Hstep : bv.add (@bv.of_N xlenbits kv) (loop_counter_step ls) = @bv.of_N xlenbits w)
  (Hw : (w < bv.exp2 xlenbits)%N) (Hev : (ev < bv.exp2 xlenbits)%N)
  (Hne : w <> ev) :
  instprop (loop_guard ls (counter_after_step (loop_counter_step ls) (loop_counter_pre ls))) i.
Proof.
  (* `cbn -[loop_counter_pre]`, not plain `cbn`: with ls a VARIABLE, cbn unfolds the
     C4 accessor into `term_var (loop_counter_var ls) …` and Hk -- stated against the
     folded form -- then matches nothing. *)
  rewrite Hg. cbn -[loop_counter_pre]. rewrite Hk. rewrite He. cbn. rewrite Hstep.
  split.
  - intros Hc. apply Hne.
    apply (f_equal (@bv.bin xlenbits)) in Hc.
    rewrite (bv.bin_of_N_small Hw) in Hc.
    rewrite (bv.bin_of_N_small Hev) in Hc. exact Hc.
  - intros Hc. apply Hne.
    apply (f_equal (@bv.bin xlenbits)) in Hc.
    rewrite (bv.bin_of_N_small Hw) in Hc.
    rewrite (bv.bin_of_N_small Hev) in Hc. exact Hc.
Qed.
```

### lines 1524-1541 (loop_latch_eq)

```coq
Lemma loop_latch_eq {R : LCtx} (ls : LoopSpec R)
  (i : Valuation (R ▻ "a"∷ty_xlenbits))
  (e : Term (R ▻ "a"∷ty_xlenbits) ty_xlenbits) (kv w ev : N)
  (Hg : loop_exit_guard ls = fun t => formula_relop bop.eq t e)
  (Hk : inst (T := fun Σ => Term Σ ty_xlenbits) (loop_counter_pre ls) i
        = ty.SyncVal (@bv.of_N xlenbits kv))
  (He : inst (T := fun Σ => Term Σ ty_xlenbits) e i
        = ty.SyncVal (@bv.of_N xlenbits ev))
  (Hstep : bv.add (@bv.of_N xlenbits kv) (loop_counter_step ls) = @bv.of_N xlenbits w)
  (Heq : w = ev) :
  instprop (loop_exit_guard ls (counter_after_step (loop_counter_step ls) (loop_counter_pre ls))) i.
Proof.
  (* `cbn -[loop_counter_pre]`, not plain `cbn`: with ls a VARIABLE, cbn unfolds the
     C4 accessor into `term_var (loop_counter_var ls) …` and Hk -- stated against the
     folded form -- then matches nothing. *)
  rewrite Hg. cbn -[loop_counter_pre]. rewrite Hk. rewrite He. cbn. rewrite Hstep.
  now subst w.
Qed.
```

### lines 1543-1557 (loop_latch_ult)

```coq
Lemma loop_latch_ult {R : LCtx} (ls : LoopSpec R)
  (i : Valuation (R ▻ "a"∷ty_xlenbits)) (b kv w : N)
  (Hg : loop_guard ls = fun t => formula_relop bop.bvult
                                 (term_val ty_xlenbits (@bv.of_N xlenbits b)) t)
  (Hk : inst (T := fun Σ => Term Σ ty_xlenbits) (loop_counter_pre ls) i
        = ty.SyncVal (@bv.of_N xlenbits kv))
  (Hstep : bv.add (@bv.of_N xlenbits kv) (loop_counter_step ls) = @bv.of_N xlenbits w)
  (Hb : (b < bv.exp2 xlenbits)%N) (Hw : (w < bv.exp2 xlenbits)%N)
  (Hlt : (b < w)%N) :
  instprop (loop_guard ls (counter_after_step (loop_counter_step ls) (loop_counter_pre ls))) i.
Proof.
  rewrite Hg. cbn -[loop_counter_pre]. rewrite Hk. cbn. rewrite Hstep. unfold bv.ult.
  rewrite (bv.bin_of_N_small Hb).
  rewrite (bv.bin_of_N_small Hw). split; exact Hlt.
Qed.
```

### lines 1559-1573 (loop_latch_ule)

```coq
Lemma loop_latch_ule {R : LCtx} (ls : LoopSpec R)
  (i : Valuation (R ▻ "a"∷ty_xlenbits)) (b kv w : N)
  (Hg : loop_exit_guard ls = fun t => formula_relop bop.bvule t
                                 (term_val ty_xlenbits (@bv.of_N xlenbits b)))
  (Hk : inst (T := fun Σ => Term Σ ty_xlenbits) (loop_counter_pre ls) i
        = ty.SyncVal (@bv.of_N xlenbits kv))
  (Hstep : bv.add (@bv.of_N xlenbits kv) (loop_counter_step ls) = @bv.of_N xlenbits w)
  (Hb : (b < bv.exp2 xlenbits)%N) (Hw : (w < bv.exp2 xlenbits)%N)
  (Hle : (w <= b)%N) :
  instprop (loop_exit_guard ls (counter_after_step (loop_counter_step ls) (loop_counter_pre ls))) i.
Proof.
  rewrite Hg. cbn -[loop_counter_pre]. rewrite Hk. cbn. rewrite Hstep. unfold bv.ule.
  rewrite (bv.bin_of_N_small Hb).
  rewrite (bv.bin_of_N_small Hw). split; exact Hle.
Qed.
```

### lines 1575-1596 (loop_latch_obligation)

```coq
(* ---- THE LATCH, AS ONE OBLIGATION ---------------------------------------

   `loop_runs` asks for two things about the branch: that the GUARD holds at
   every trip that still has work, and that the EXIT guard holds at trip 0.
   They are the same branch read two ways, and every loop discharged them as
   two near-identical `refine`s whose bullets were the same six moves --
   differing only in the counter values, which are exactly the values
   `loop_back_edge_std` already takes.  `loop_latch_obligation` names the pair; the two
   builders below produce it from the counter alone, so a loop states its
   recurrence ONCE.

   `kv n` is the counter as read off trip n BEFORE the latch's own step, and
   `w n` is it after -- the value the branch actually compares.  The trip
   predicate `P` is what separates "still looping" from "done": the guard
   obligation may assume `P (S n)`, the exit obligation gets nothing. *)
Definition loop_latch_obligation {R : LCtx} (ls : LoopSpec R)
    (iota : nat -> Valuation R) (q : bv xlenbits) (P : nat -> Prop) : Prop :=
  (forall n, P (S n) ->
     instprop (loop_guard ls (counter_after_step (loop_counter_step ls) (loop_counter_pre ls)))
       ((iota (S n)).["a"∷ty_xlenbits ↦ ty.SyncVal q]))
  /\ instprop (loop_exit_guard ls (counter_after_step (loop_counter_step ls) (loop_counter_pre ls)))
       ((iota 0).["a"∷ty_xlenbits ↦ ty.SyncVal q]).
```

### lines 1605-1638 (loop_latch_ptr)

```coq
(* THE POINTER-COMPARE FAMILY: `bne c, e` / `beq c, e`, where the limit `e` is
   a TERM of the loop's context (B, C, D, F, Tail).  What the loop supplies is
   its counter, its limit, and the one fact that makes the loop terminate --
   the counter misses the limit while trips remain and hits it at trip 0. *)
Lemma loop_latch_ptr {R : LCtx} (ls : LoopSpec R)
  (iota : nat -> Valuation R) (q : bv xlenbits) (P : nat -> Prop)
  (e : Term (R ▻ "a"∷ty_xlenbits) ty_xlenbits) (kv w : nat -> N) (ev : N)
  (HP0 : P 0)
  (Hg  : loop_guard ls = fun t => formula_relop bop.neq t e)
  (Hxg : loop_exit_guard ls = fun t => formula_relop bop.eq t e)
  (Hk : forall n, P n ->
          inst (T := fun Σ => Term Σ ty_xlenbits) (loop_counter_pre ls)
            ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q])
          = ty.SyncVal (@bv.of_N xlenbits (kv n)))
  (He : forall n, P n ->
          inst (T := fun Σ => Term Σ ty_xlenbits) e
            ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q])
          = ty.SyncVal (@bv.of_N xlenbits ev))
  (Hstep : forall n, P n ->
             bv.add (@bv.of_N xlenbits (kv n)) (loop_counter_step ls)
             = @bv.of_N xlenbits (w n))
  (Hwb : forall n, P n -> (w n < bv.exp2 xlenbits)%N)
  (Hev : (ev < bv.exp2 xlenbits)%N)
  (Hne : forall n, P (S n) -> w (S n) <> ev)
  (Heq : w 0%nat = ev) :
  loop_latch_obligation ls iota q P.
Proof.
  split.
  - intros n HP.
    exact (loop_latch_neq ls _ e (kv (S n)) (w (S n)) ev Hg (Hk _ HP)
             (He _ HP) (Hstep _ HP) (Hwb _ HP) Hev (Hne n HP)).
  - exact (loop_latch_eq ls _ e (kv 0) (w 0) ev Hxg (Hk 0 HP0) (He 0 HP0)
             (Hstep 0 HP0) Heq).
Qed.
```

### lines 1640-1671 (loop_latch_ctr)

```coq
(* THE COUNTER-VS-BOUND FAMILY: `bltu b, c` / `bleu c, b` against a LITERAL
   bound (A, divrem).  Same shape; the limit is a constant rather than a term,
   so there is no `He`. *)
Lemma loop_latch_ctr {R : LCtx} (ls : LoopSpec R)
  (iota : nat -> Valuation R) (q : bv xlenbits) (P : nat -> Prop)
  (b : N) (kv w : nat -> N)
  (HP0 : P 0)
  (Hg  : loop_guard ls = fun t => formula_relop bop.bvult
                                 (term_val ty_xlenbits (@bv.of_N xlenbits b)) t)
  (Hxg : loop_exit_guard ls = fun t => formula_relop bop.bvule t
                                 (term_val ty_xlenbits (@bv.of_N xlenbits b)))
  (Hk : forall n, P n ->
          inst (T := fun Σ => Term Σ ty_xlenbits) (loop_counter_pre ls)
            ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q])
          = ty.SyncVal (@bv.of_N xlenbits (kv n)))
  (Hstep : forall n, P n ->
             bv.add (@bv.of_N xlenbits (kv n)) (loop_counter_step ls)
             = @bv.of_N xlenbits (w n))
  (Hb : (b < bv.exp2 xlenbits)%N)
  (Hwb : forall n, P n -> (w n < bv.exp2 xlenbits)%N)
  (Hlt : forall n, P (S n) -> (b < w (S n))%N)
  (* `0%nat`: the %N would otherwise make `w`'s ARGUMENT parse as N. *)
  (Hle : (w 0%nat <= b)%N) :
  loop_latch_obligation ls iota q P.
Proof.
  split.
  - intros n HP.
    exact (loop_latch_ult ls _ b (kv (S n)) (w (S n)) Hg (Hk _ HP)
             (Hstep _ HP) Hb (Hwb _ HP) (Hlt n HP)).
  - exact (loop_latch_ule ls _ b (kv 0) (w 0) Hxg (Hk 0 HP0) (Hstep 0 HP0) Hb
             (Hwb 0 HP0) Hle).
Qed.
```

### lines 1704-1709 (loop_ctr_down)

```coq
(* The counter as a function of TRIPS REMAINING.  `down` for a pointer walking
   up towards a limit (the limit is the anchor, and trip 0 is AT it); `up` for
   a countdown towards a bound (the bound is the anchor, trip 0 is AT it).
   Both carry the forced `+1`. *)
Definition loop_ctr_down (anchor stride : N) (n : nat) : N :=
  (anchor - stride * (N.of_nat n + 1))%N.
```

### lines 1711-1712 (loop_ctr_up)

```coq
Definition loop_ctr_up (bound stride : N) (n : nat) : N :=
  (bound + stride * (N.of_nat n + 1))%N.
```

### lines 1714-1760 (loop_latch_ptr_affine_down)

```coq
(* TWO AXES, NOT ONE -- worth stating because the obvious reading is wrong.
   The GUARD FAMILY (`ptr` = neq/eq against a term, `ctr` = bvult/bvule against
   a literal) and the DIRECTION (does the counter grow or shrink as trips
   REMAIN) are independent.  Of the five `ptr` loops, D, F and Tail count down
   (`loop_counter_step` positive) while B and C count up (step negative, hence
   encoded as a wrap-around `2^32 - stride`).  So `ptr` needs both directions
   below.  `ctr` gets only `_up`, because no loop in the tree counts the other
   way -- an absence, not an impossibility.

   THE POINTER-COMPARE FAMILY, COUNTING DOWN (D, F, Tail).  `anch` is both the
   counter's anchor and the limit's value -- one number, not two, and that
   identity is the spike's "the anchor is forced" restated: the loop stops
   exactly when the counter reaches the limit, so `ev` cannot be anything else.
   Passing them separately would have let a non-terminating loop typecheck. *)
Lemma loop_latch_ptr_affine_down {R : LCtx} (ls : LoopSpec R)
  (iota : nat -> Valuation R) (q : bv xlenbits) (P : nat -> Prop)
  (e : Term (R ▻ "a"∷ty_xlenbits) ty_xlenbits) (anch stride : N)
  (HP0 : P 0)
  (Hg  : loop_guard ls = fun t => formula_relop bop.neq t e)
  (Hxg : loop_exit_guard ls = fun t => formula_relop bop.eq t e)
  (Himm : loop_counter_step ls = @bv.of_N xlenbits stride)
  (Hk : forall n, P n ->
          inst (T := fun Σ => Term Σ ty_xlenbits) (loop_counter_pre ls)
            ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q])
          = ty.SyncVal (@bv.of_N xlenbits (loop_ctr_down anch stride n)))
  (He : forall n, P n ->
          inst (T := fun Σ => Term Σ ty_xlenbits) e
            ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q])
          = ty.SyncVal (@bv.of_N xlenbits anch))
  (Hs : (0 < stride)%N)
  (HPle : forall n, P n -> (stride * (N.of_nat n + 1) <= anch)%N)
  (Hb : (anch < bv.exp2 xlenbits)%N) :
  loop_latch_obligation ls iota q P.
Proof.
  refine (loop_latch_ptr ls iota q P e (loop_ctr_down anch stride)
            (fun n => (anch - stride * N.of_nat n)%N) anch
            HP0 Hg Hxg Hk He _ _ Hb _ _).
  - (* the latch's own step, at the bv level: one increment, no wrap *)
    intros n HP. rewrite Himm. rewrite bv.of_N_add. f_equal.
    unfold loop_ctr_down. pose proof (HPle n HP). lia.
  - (* the post-step counter fits *) intros n HP. pose proof (HPle n HP). lia.
  - (* MISSES the limit while trips remain.  This is where `0 < stride` earns
       its place: a zero stride would make the counter sit on the limit
       forever and the loop would not terminate. *)
    intros n HP. pose proof (HPle (S n) HP). cbn [N.of_nat] in *. lia.
  - (* HITS it at trip 0 *) pose proof (HPle 0%nat HP0). lia.
Qed.
```

### lines 1762-1803 (loop_latch_ptr_affine_up)

```coq
(* THE POINTER-COMPARE FAMILY, COUNTING UP (B, C).  Same identity `anch = ev`,
   mirrored.  Two differences from `_down`, both forced by the direction:
   `Himm` is the wrap-around form (a negative step is not a `Val ty_xlenbits`),
   and there is no separate `Hb` -- `HPb` at trip 0 already bounds the anchor,
   so asking for it again would be asking the caller to prove it twice. *)
Lemma loop_latch_ptr_affine_up {R : LCtx} (ls : LoopSpec R)
  (iota : nat -> Valuation R) (q : bv xlenbits) (P : nat -> Prop)
  (e : Term (R ▻ "a"∷ty_xlenbits) ty_xlenbits) (anch stride : N)
  (HP0 : P 0)
  (Hg  : loop_guard ls = fun t => formula_relop bop.neq t e)
  (Hxg : loop_exit_guard ls = fun t => formula_relop bop.eq t e)
  (Himm : loop_counter_step ls
          = @bv.of_N xlenbits (bv.exp2 xlenbits - stride))
  (Hk : forall n, P n ->
          inst (T := fun Σ => Term Σ ty_xlenbits) (loop_counter_pre ls)
            ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q])
          = ty.SyncVal (@bv.of_N xlenbits (loop_ctr_up anch stride n)))
  (He : forall n, P n ->
          inst (T := fun Σ => Term Σ ty_xlenbits) e
            ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q])
          = ty.SyncVal (@bv.of_N xlenbits anch))
  (Hs : (0 < stride < bv.exp2 xlenbits)%N)
  (HPb : forall n, P n -> (anch + stride * N.of_nat n < bv.exp2 xlenbits)%N) :
  loop_latch_obligation ls iota q P.
Proof.
  assert (Hsb : (stride <= bv.exp2 xlenbits)%N) by lia.
  refine (loop_latch_ptr ls iota q P e (loop_ctr_up anch stride)
            (fun n => (anch + stride * N.of_nat n)%N) anch
            HP0 Hg Hxg Hk He _ _ _ _ _).
  - (* the latch's own step: a wrap-around decrement *)
    intros n HP. rewrite Himm.
    replace (loop_ctr_up anch stride n)
      with ((anch + stride * N.of_nat n) + stride)%N
      by (unfold loop_ctr_up; lia).
    apply bv_of_N_wrap_dec. exact Hsb.
  - (* the post-step counter fits *) intros n HP. exact (HPb n HP).
  - (* the limit fits -- from HPb at trip 0, not a separate premise *)
    pose proof (HPb 0%nat HP0). cbn [N.of_nat] in *. lia.
  - (* MISSES the limit while trips remain: `0 < stride` earns its place *)
    intros n HP. pose proof (HPb (S n) HP). cbn [N.of_nat] in *. lia.
  - (* HITS it at trip 0 *) cbn [N.of_nat]. lia.
Qed.
```

### lines 1805-1845 (loop_latch_ctr_affine_up)

```coq
(* THE COUNTER-VS-BOUND FAMILY (A, divrem).  The limit is a literal, so there
   is no `He`; in exchange the step is a WRAP-AROUND decrement, which is why
   `Himm` is stated against `bv.exp2 xlenbits - stride` rather than against a
   negative number that `Val ty_xlenbits` cannot hold. *)
Lemma loop_latch_ctr_affine_up {R : LCtx} (ls : LoopSpec R)
  (iota : nat -> Valuation R) (q : bv xlenbits) (P : nat -> Prop)
  (b stride : N)
  (HP0 : P 0)
  (Hg  : loop_guard ls = fun t => formula_relop bop.bvult
                                 (term_val ty_xlenbits (@bv.of_N xlenbits b)) t)
  (Hxg : loop_exit_guard ls = fun t => formula_relop bop.bvule t
                                 (term_val ty_xlenbits (@bv.of_N xlenbits b)))
  (Himm : loop_counter_step ls
          = @bv.of_N xlenbits (bv.exp2 xlenbits - stride))
  (Hk : forall n, P n ->
          inst (T := fun Σ => Term Σ ty_xlenbits) (loop_counter_pre ls)
            ((iota n).["a"∷ty_xlenbits ↦ ty.SyncVal q])
          = ty.SyncVal (@bv.of_N xlenbits (loop_ctr_up b stride n)))
  (* `< bv.exp2 xlenbits` here but not in the pointer family: that is the
     wrap-around encoding's doing, not an oversight.  `Himm` writes the
     decrement as `2^32 - stride`, which only denotes a decrement while the
     stride fits in a word. *)
  (Hs : (0 < stride < bv.exp2 xlenbits)%N)
  (Hb : (b < bv.exp2 xlenbits)%N)
  (HPb : forall n, P n -> (b + stride * N.of_nat n < bv.exp2 xlenbits)%N) :
  loop_latch_obligation ls iota q P.
Proof.
  assert (Hsb : (stride <= bv.exp2 xlenbits)%N) by lia.
  refine (loop_latch_ctr ls iota q P b (loop_ctr_up b stride)
            (fun n => (b + stride * N.of_nat n)%N)
            HP0 Hg Hxg Hk _ Hb _ _ _).
  - (* the wrap-around decrement *)
    intros n HP. rewrite Himm.
    replace (loop_ctr_up b stride n) with ((b + stride * N.of_nat n) + stride)%N
      by (unfold loop_ctr_up; lia).
    apply bv_of_N_wrap_dec. exact Hsb.
  - (* the post-step counter fits *) intros n HP. exact (HPb n HP).
  - (* still ABOVE the bound while trips remain: `0 < stride` again *)
    intros n HP. cbn [N.of_nat] in *. lia.
  - (* AT the bound at trip 0 *) cbn [N.of_nat]. lia.
Qed.
```

### lines 1848-1878 (trip_axis)

```coq
(* ---- C3: THE TRIP PREDICATE ---------------------------------------------

   `P` separates "still looping" from "done", and every loop's is the same
   shape: one no-wrap bound per MOVING variable, and a cap on how many trips
   the loop was entered with.  Three were written by hand (mulinner, subword,
   divrem), each with its own `_mono` proved by hand, each re-deriving the
   same `+2`.

   WHY `+2` AND NOT THE LATCH'S `+1`.  The latch only ever reads trip `n`, so
   `loop_latch_*_affine` asks for the bound at `n+1`.  The BACK EDGE reads trip
   `S n` -- it has to know what the previous trip left -- so `P` must cover one
   trip more than the latch needs.  That off-by-one between the two consumers
   is invisible in a goal and fails late, which is why it lives here once
   rather than in each loop.

   `P` is a HYPOTHESIS the caller establishes, so every clause added here makes
   the loop's theorem WEAKER.  Hence the trip cap is `option`: divrem genuinely
   has none, and giving it one to make the shape uniform would have silently
   strengthened its premise.

   EVERYTHING REDUCES UNDER ONE `cbn`.  That is a design constraint, not an
   accident: a call site used to say `unfold X_trip_bound` and then read the
   conjunction off.  An earlier draft here made the cap a `nat -> Prop`
   parameter, which `cbn` will not unfold (its body is a lambda, not a match),
   so every site needed an extra `unfold` -- turning C3 into a NET LOSS in
   lines.  `trip_tail`'s match on `option` reduces, so one
   `cbn [loop_trip_bound List.fold_right trip_axis_bound trip_tail]` is the
   whole incantation, and `_mono` needs no side premise about the cap. *)
Variant trip_axis : Type :=
| TripDown (anchor stride : N)   (* value SHRINKS as trips remain: must not underflow *)
| TripUp   (anchor stride : N).  (* value GROWS as trips remain: must not overflow    *)
```

### lines 1880-1884 (trip_axis_bound)

```coq
Definition trip_axis_bound (ax : trip_axis) (n : nat) : Prop :=
  match ax with
  | TripDown a s => (s * (N.of_nat n + 2) <= a)%N
  | TripUp   a s => (a + s * (N.of_nat n + 2) < bv.exp2 xlenbits)%N
  end.
```

### lines 1886-1887 (trip_tail)

```coq
Definition trip_tail (tot : option nat) (n : nat) : Prop :=
  match tot with Some t => Nat.le n t | None => True end.
```

### lines 1889-1895 (loop_trip_bound)

```coq
(* RIGHT fold, so the result is the same RIGHT-NESTED conjunction the
   hand-written predicates were: a loop's existing `intros (H1 & H2 & H3)` and
   `repeat split; lia` keep working verbatim. *)
Definition loop_trip_bound (axes : list trip_axis) (tot : option nat)
    (n : nat) : Prop :=
  List.fold_right (fun ax acc => trip_axis_bound ax n /\ acc)
    (trip_tail tot n) axes.
```

### lines 1897-1905 (loop_trip_bound_mono)

```coq
(* `P_mono` for every loop at once. *)
Lemma loop_trip_bound_mono (axes : list trip_axis) (tot : option nat) (n : nat) :
  loop_trip_bound axes tot (S n) -> loop_trip_bound axes tot n.
Proof.
  unfold loop_trip_bound. induction axes as [|ax axes IH]; cbn.
  - destruct tot; cbn; [lia | exact (fun _ => I)].
  - intros [Hax Hrest]. split; [| exact (IH Hrest)].
    destruct ax; cbn in *; lia.
Qed.
```

### lines 1907-1911 (trip_axis_down_latch)

```coq
(* WHAT `P` HANDS THE LATCH: the `+2`-to-`+1` weakening, written once.  Stated
   as lemmas rather than folded into a tactic so a call site can `exact` them. *)
Lemma trip_axis_down_latch (a s : N) (n : nat) :
  trip_axis_bound (TripDown a s) n -> (s * (N.of_nat n + 1) <= a)%N.
Proof. cbn. lia. Qed.
```

### lines 1913-1915 (trip_axis_up_latch)

```coq
Lemma trip_axis_up_latch (a s : N) (n : nat) :
  trip_axis_bound (TripUp a s) n -> (a + s * N.of_nat n < bv.exp2 xlenbits)%N.
Proof. cbn. lia. Qed.
```

### lines 1917-1931 (loop_bound_le)

```coq
(* One address-space bound, from N-level facts: the caller says what the term
   evaluates to and that it fits, and never touches `bv.bin`.  Every loop's
   `gen_loop_bounds` is a list of these (see `gen_loop_bounds_intro`). *)
Lemma loop_bound_le {Σ : LCtx} (T : Term Σ ty_xlenbits) (ι : Valuation Σ)
  (x off : N)
  (HT : inst (T := fun Σ => Term Σ ty_xlenbits) T ι
        = ty.SyncVal (@bv.of_N xlenbits x))
  (Hx : (x < bv.exp2 xlenbits)%N) (H : (x + off <= lenAddr)%N) :
  instprop (formula_relop bop.le
      (term_binop bop.plus (term_unop uop.unsigned T) (term_val ty.int (Z.of_N off)))
      (term_val ty.int (Z.of_N lenAddr))) ι.
Proof.
  cbn. rewrite HT. cbn. unfold bv.unsigned.
  rewrite (bv.bin_of_N_small Hx). lia.
Qed.
```

### lines 1933-1943 (bv_of_N_neq)

```coq
(* Two facts every loop-frame proof needs, so that none of them re-derives
   them: a disequality of addresses from a disequality of N, and the fact
   that the address space fits in a word. *)
Lemma bv_of_N_neq (x y : N)
  (Hx : (x < bv.exp2 xlenbits)%N) (Hy : (y < bv.exp2 xlenbits)%N) (H : x <> y) :
  @bv.of_N xlenbits x <> @bv.of_N xlenbits y.
Proof.
  intros Hc. apply (f_equal (@bv.bin xlenbits)) in Hc.
  rewrite (bv.bin_of_N_small Hx) in Hc.
  rewrite (bv.bin_of_N_small Hy) in Hc. contradiction.
Qed.
```

### lines 1945-1946 (lenAddr_lt_exp2)

```coq
Lemma lenAddr_lt_exp2 : (lenAddr < bv.exp2 xlenbits)%N.
Proof. vm_compute. reflexivity. Qed.
```

### lines 1977-1985 (walk_reg)

```coq
(* A register holding an ADDRESS: which register, which Sigma-variable holds
   its value at the loop head, what the BODY adds to it over one trip (zero
   for a register the loop does not move), and whether it is public. *)
Record walk_reg (Σ : LCtx) : Type := MkWalkReg
  { walk_register : RegIdx
  ; walk_var : string
  ; walk_var_in  : (walk_var∷ty_xlenbits ∈ Σ)%katamaran
  ; walk_step : Val ty_xlenbits
  ; walk_is_public : bool }.
```

### lines 1990-2006 (cell_spec)

```coq
(* A memory cell: the binder for its value, the Sigma-variable holding its
   base address, a constant offset from that base, and whether the VALUE is
   public (a walking pointer's target usually is not). *)
Record cell_spec (Σ : LCtx) : Type := MkCellSpecFull
  { cell_binder : string
  ; cell_base_var  : string
  ; cell_base_in   : (cell_base_var∷ty_xlenbits ∈ Σ)%katamaran
  ; cell_offset  : Val ty_xlenbits
  ; cell_is_public  : bool
    (* `None` = the cell holds SOME value, as an existential; `Some v` = it
       holds exactly `v`.  A constant cell needs NO BINDER, which is the whole
       reason this is a field rather than two record types: the base then needs
       one fewer `ctx.in_succ`, and everything downstream must branch on it.
       It is public for free (`term_val` is `SyncVal`), so `cell_is_public` is
       ignored in that branch -- mirroring `mem_spec_rel`'s `PVConst`, which
       likewise emits no `secLeak`. *)
  ; cell_value : option (Val ty_xlenbits) }.
```

### lines 2012-2017 (MkCellSpec)

```coq
(* The original constructor, signature UNCHANGED, so no call site moves: a cell
   whose value is existentially quantified. *)
Definition MkCellSpec {Σ : LCtx} (binder base : string)
    {baseIn : (base∷ty_xlenbits ∈ Σ)%katamaran}
    (off : Val ty_xlenbits) (pub : bool) : cell_spec Σ :=
  @MkCellSpecFull Σ binder base baseIn off pub None.
```

### lines 2019-2024 (MkCellConst)

```coq
(* A cell holding a KNOWN value -- an array-length word, a pinned constant.
   The binder name is never used and is fixed rather than asked for. *)
Definition MkCellConst {Σ : LCtx} (base : string)
    {baseIn : (base∷ty_xlenbits ∈ Σ)%katamaran}
    (off : Val ty_xlenbits) (v : Val ty_xlenbits) : cell_spec Σ :=
  @MkCellSpecFull Σ "cv" base baseIn off true (Some v).
```

### lines 2034-2043 (gen_walk_pre)

```coq
(* the walk registers at the loop head ("a") and after one trip ("an"): same
   list, and the only difference is that the "an" side has advanced. *)
Definition gen_walk_pre {Σ : LCtx} (ws : list (walk_reg Σ))
    : Assertion (Σ ▻ "a"∷ty_xlenbits) :=
  List.fold_right
    (fun w acc =>
       let t := @term_var _ (walk_var w) _ (ctx.in_succ (walk_var_in w)) in
       (walk_register w ↦ᵣ t
        ∗ (if walk_is_public w then asn.formula (formula_secLeak t) ∗ acc else acc))%asn)
    ⊤%asn ws.
```

### lines 2045-2052 (gen_walk_post)

```coq
Definition gen_walk_post {Σ : LCtx} (ws : list (walk_reg Σ))
    : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  List.fold_right
    (fun w acc =>
       let t := @term_var _ (walk_var w) _ (ctx.in_succ (ctx.in_succ (walk_var_in w))) in
       (walk_register w ↦ᵣ addr_off t (walk_step w)
        ∗ (if walk_is_public w then asn.formula (formula_secLeak t) ∗ acc else acc))%asn)
    ⊤%asn ws.
```

### lines 2054-2074 (gen_cells_pre)

```coq
(* the cells.  Written twice for the same reason every Term is: the two
   contexts differ.  The BINDER's variable is always the head one, hence
   ctx.in_zero; the base needs one more in_succ than the enclosing context. *)
Definition gen_cells_pre {Σ : LCtx} (cs : list (cell_spec Σ))
    : Assertion (Σ ▻ "a"∷ty_xlenbits) :=
  List.fold_right
    (fun c acc =>
       (match cell_value c with
        | Some cv =>
            (addr_off (@term_var _ (cell_base_var c) _ (ctx.in_succ (cell_base_in c)))
               (cell_offset c) ↦ₘ term_val ty_xlenbits cv)%asn
        | None =>
            asn.exist (cell_binder c) ty_xlenbits
              (let a := addr_off (@term_var _ (cell_base_var c) _
                                    (ctx.in_succ (ctx.in_succ (cell_base_in c)))) (cell_offset c) in
               let v := @term_var _ (cell_binder c) _ ctx.in_zero in
               if cell_is_public c then (a ↦ₘ v ∗ asn.formula (formula_secLeak v))%asn
               else (a ↦ₘ v)%asn)
        end
        ∗ acc)%asn)
    ⊤%asn cs.
```

### lines 2076-2095 (gen_cells_post)

```coq
Definition gen_cells_post {Σ : LCtx} (cs : list (cell_spec Σ))
    : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  List.fold_right
    (fun c acc =>
       (match cell_value c with
        | Some cv =>
            (addr_off (@term_var _ (cell_base_var c) _
                         (ctx.in_succ (ctx.in_succ (cell_base_in c))))
               (cell_offset c) ↦ₘ term_val ty_xlenbits cv)%asn
        | None =>
            asn.exist (cell_binder c) ty_xlenbits
              (let a := addr_off (@term_var _ (cell_base_var c) _
                                    (ctx.in_succ (ctx.in_succ (ctx.in_succ (cell_base_in c)))))
                         (cell_offset c) in
               let v := @term_var _ (cell_binder c) _ ctx.in_zero in
               if cell_is_public c then (a ↦ₘ v ∗ asn.formula (formula_secLeak v))%asn
               else (a ↦ₘ v)%asn)
        end
        ∗ acc)%asn)
    ⊤%asn cs.
```

### lines 2097-2101 (gen_pures)

```coq
(* the pure facts the PRECONDITION carries and the postcondition drops --
   disjointness of two pointers, a lower bound on one, and so on. *)
Definition gen_pures {Σ : LCtx} (fs : list (Formula (Σ ▻ "a"∷ty_xlenbits)))
    (tail : Assertion (Σ ▻ "a"∷ty_xlenbits)) : Assertion (Σ ▻ "a"∷ty_xlenbits) :=
  List.fold_right (fun f acc => (asn.formula f ∗ acc)%asn) tail fs.
```

### lines 2103-2111 (gen_extra_pre)

```coq
(* THE THREE PARTS STAY SEPARATE CONJUNCTS.  Threading a tail through the
   folds instead would interleave the reservoir with the walk in every proof;
   keeping them apart is what lets the step across the back edge be the
   composition of three independent lemmas (GenCompose: gen_walk_step,
   gen_pures_interp, and the caller's cell trade). *)
Definition gen_extra_pre {Σ : LCtx} (ws : list (walk_reg Σ))
    (fs : list (Formula (Σ ▻ "a"∷ty_xlenbits))) (cs : list (cell_spec Σ))
    : Assertion (Σ ▻ "a"∷ty_xlenbits) :=
  (gen_walk_pre ws ∗ gen_pures fs (gen_cells_pre cs))%asn.
```

### lines 2113-2116 (gen_extra_post)

```coq
Definition gen_extra_post {Σ : LCtx} (ws : list (walk_reg Σ))
    (cs : list (cell_spec Σ))
    : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  (gen_walk_post ws ∗ gen_cells_post cs)%asn.
```

### lines 2192-2211 (gen_reg_asn_q_post)

```coq
(* The same at the POST context (Σ |> "a" |> "an").  A cut assertion needs it:
   gen_regs_q lives at Σ |> "a" and an Assertion does not weaken, the same
   reason ZZMladCommon carries gen_post_rel beside gen_pre_rel.  Two in_succ
   to cross "a" and "an", three inside the existential's own binder. *)
Definition gen_reg_asn_q_post {Σ : LCtx} (s : reg_spec_q Σ)
    : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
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
      let a := addr_off (@term_var _ b _ (ctx.in_succ (ctx.in_succ bIn))) (bv.of_N k) in
      (r ↦ᵣ a ∗ asn.formula (formula_secLeak a))%asn
  end.
```

### lines 2213-2215 (gen_regs_q_post)

```coq
Definition gen_regs_q_post {Σ : LCtx} (specs : list (reg_spec_q Σ))
    : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) :=
  List.fold_right (fun s acc => (gen_reg_asn_q_post s ∗ acc)%asn) ⊤%asn specs.
```

## case_study/RiscvPmp/CFGVer/Spec.v

### lines 131-132 (term_eqb_1)

```coq
  Definition term_eqb_1 {Σ} (e1 e2 : Term Σ (ty.bvec 1)) : Term Σ ty.bool :=
    term_binop (bop.relop bop.eq) e1 e2.
```

### lines 201-203 (asn_with_reg_1)

```coq
    Definition asn_with_reg_1 {Σ} (r : Term Σ (ty.bvec 1)) (asn : Reg ty_xlenbits -> Assertion Σ) (asn_default : Assertion Σ) : Assertion Σ :=
     asn.match_bool (term_eqb_1 r (term_val (ty.bvec 1) (bv.of_N 0))) (asn_default)
    (asn.match_bool (term_eqb_1 r (term_val (ty.bvec 1) (bv.of_N 1))) (asn x1)⊥).
```

### lines 208-209 (asn_reg_ptsto_1)

```coq
  Definition asn_reg_ptsto_1 {Σ} (r : Term Σ (ty.bvec 1)) (w : Term Σ ty_word) : Assertion Σ :=
    asn_with_reg_1 r (fun r => asn.chunk (chunk_ptsreg r w)) (w = term_val ty_word bv.zero).
```

## case_study/RiscvPmp/CFGVer/SpecIris.v

### lines 193-195 (mmio_pred_cons)

```coq
  (* Important sanity condition on mmio predicates - NOTE: could be in typeclass, together with the condition that reads are either all accepted, or none of them are *)
  Lemma mmio_pred_cons {bytes : nat} t e: event_pred bytes e → mmio_pred bytes t → mmio_pred bytes (cons e t).
  Proof. now apply List.Forall_cons. Qed.
```

## case_study/RiscvPmp/CFGVer/Tables.v

### lines 285-295 (instrs_of_list_prefix)

```coq
  (* A prefix of the list occupies a sub-map: same base, fewer entries.
     No bound needed -- insert_mono is structural, and any address
     collision from wraparound would only make the RIGHT side smaller in
     the same way. *)
  Lemma instrs_of_list_prefix {A} (l1 l2 : list A) (base : bv xlenbits) :
    instrs_of_list base l1 ⊆ instrs_of_list base (l1 ++ l2).
  Proof.
    revert base. induction l1 as [|i rest IH]; intros base; cbn [instrs_of_list app].
    - apply map_empty_subseteq.
    - apply insert_mono. apply IH.
  Qed.
```

### lines 297-326 (instrs_of_list_suffix)

```coq
  (* Dropping l1 from the front shifts the base by 4*|l1| and lands inside
     the full map.  The no-wrap bound is the same one instrs_of_list_fresh
     needs, and is used for exactly that: to peel each head insert. *)
  Lemma instrs_of_list_suffix {A} (l1 l2 : list A) (base : bv xlenbits) :
    (bv.bin base + 4 * N.of_nat (length l1 + length l2) < bv.exp2 xlenbits)%N ->
    instrs_of_list (bv.add base (bv.of_N (4 * N.of_nat (length l1)))) l2
      ⊆ instrs_of_list base (l1 ++ l2).
  Proof.
    revert base. induction l1 as [|i rest IH]; intros base Hbound;
      cbn [instrs_of_list app length] in *.
    - (* bv.of_N 0 is only CONVERTIBLE to bv.zero, so rewrite bv.add_zero_r
         finds no subterm; apply does, through conversion. *)
      replace (bv.add base (bv.of_N (4 * N.of_nat 0))) with base
        by (symmetry; apply bv.add_zero_r).
      reflexivity.
    - replace (4 * N.of_nat (S (length rest)))%N
        with (4 + 4 * N.of_nat (length rest))%N by lia.
      rewrite <- bv.of_N_add, bv.add_assoc.
      assert (Hb1 : (bv.bin (bv.add base (bv.of_N 4)) <= bv.bin base + 4)%N).
      { rewrite bv.bin_add. etransitivity; [apply N.Div0.mod_le|].
        apply N.add_le_mono_l. apply bv.bin_of_N_decr. }
      etransitivity.
      + apply IH.
        (* lia chokes on 2^32; make bv.exp2 xlenbits an opaque atom first. *)
        set (E := bv.exp2 xlenbits) in *; clearbody E. lia.
      + apply insert_subseteq.
        apply (instrs_of_list_fresh (rest ++ l2) base (d := 4)); [lia|].
        rewrite length_app.
        set (E := bv.exp2 xlenbits) in *; clearbody E. lia.
  Qed.
```

### lines 328-341 (instrs_of_list_segment)

```coq
  (* The combination a segment contract needs: the store of the segment,
     based at its own address, sits inside the store of the whole program.
     `off` is 4 * |pre|, i.e. the segment's byte offset -- which a segment
     contract carries in its PLACEMENT term rather than as a table prefix. *)
  Lemma instrs_of_list_segment {A} (pre seg post : list A) (base : bv xlenbits) :
    (bv.bin base + 4 * N.of_nat (length (pre ++ seg ++ post)) < bv.exp2 xlenbits)%N ->
    instrs_of_list (bv.add base (bv.of_N (4 * N.of_nat (length pre)))) seg
      ⊆ instrs_of_list base (pre ++ seg ++ post).
  Proof.
    intros Hbound.
    etransitivity; [apply (instrs_of_list_prefix seg post)|].
    apply instrs_of_list_suffix.
    rewrite !length_app in *. lia.
  Qed.
```

## case_study/RiscvPmp/CFGVer/TablesRel.v

### lines 194-206 (forgetting_itable_rel)

```coq
  Lemma forgetting_itable_rel {w1 w2} (θ : Acc w1 w2)
      (instrs : gmap (bv xlenbits) AnnotInstr) (tbl : SInstrTable w1) :
    (forgetting θ (itable_rel instrs tbl) ⊣⊢ itable_rel instrs (persist_itable θ tbl))%I.
  Proof.
    constructor.
    intros ι.
    unfold forgetting, itable_rel, persist_itable.
    rewrite List.Forall_map.
    cbn.
    split; apply List.Forall_impl; intros [t i] (v & Hv & Hm);
      exists v; (split; [|exact Hm]); cbn in *;
      rewrite inst_persist in Hv + rewrite inst_persist; exact Hv.
  Qed.
```

### lines 256-264 (persist_itable_refl)

```coq
  Lemma persist_itable_refl {w} (tbl : SInstrTable w) :
    persist_itable acc_refl tbl = tbl.
  Proof.
    unfold persist_itable.
    induction tbl as [|[t i] tbl' IH]; cbn; [reflexivity|].
    cbn in IH.
    f_equal.
    exact IH.
  Qed.
```

### lines 272-280 (persist_itable_trans)

```coq
  Lemma persist_itable_trans {w1 w2 w3} (θ12 : Acc w1 w2) (θ23 : Acc w2 w3) (tbl : SInstrTable w1) :
    persist_itable θ23 (persist_itable θ12 tbl) = persist_itable (acc_trans θ12 θ23) tbl.
  Proof.
    unfold persist_itable.
    rewrite List.map_map.
    apply List.map_ext.
    intros [t i].
    now rewrite persist_trans.
  Qed.
```

## case_study/RiscvPmp/CFGVer/Verifier.v

### lines 599-604 (ai_block_none_of_AST)

```coq
(* Every program written as a plain list of ASTs carries NO block contracts.
   This is what lets each existing example discharge blocksSound (Adequacy.v)
   in one line without its statement being restricted. *)
Lemma ai_block_none_of_AST (l : list AST) :
  List.Forall (fun ai => ai_block ai = None) (list_AST_AnnotInstr l).
Proof. apply List.Forall_map, List.Forall_forall. reflexivity. Qed.
```

### lines 657-663 (strip_firstn)

```coq
(* `strip` commutes with slicing, so a SEGMENT of the annotated program strips
   to the same segment of the AST program.  This is what lets the soundness
   bridge discharge `strip a = cfg_instrs c` for a generated segment contract,
   whose cfg_instrs is `firstn take (skipn skip (strip prog))`. *)
Lemma strip_firstn (n : nat) (l : list AnnotInstr) :
  strip (List.firstn n l) = List.firstn n (strip l).
Proof. unfold strip. now rewrite List.firstn_map. Qed.
```

### lines 665-667 (strip_skipn)

```coq
Lemma strip_skipn (n : nat) (l : list AnnotInstr) :
  strip (List.skipn n l) = List.skipn n (strip l).
Proof. unfold strip. now rewrite List.skipn_map. Qed.
```

### lines 917-918 (persist_itable)

```coq
    Definition persist_itable {w1 w2} (θ : w1 ⊒ w2) : SInstrTable w1 -> SInstrTable w2 :=
      List.map (fun '(t,i) => (persist__term t θ, i)).
```

### lines 1547-1553 (itableW_free_forallb)

```coq
    Lemma itableW_free_forallb {w : World} {b} (bIn : (b ∈ w)%katamaran)
        (tbl : SInstrTableW w) :
      itableW_free bIn tbl =
      List.forallb (fun e => match e with (t, x, _) =>
                      oc_ok (AT := STerm ty_xlenbits) bIn t
                      && oc_ok (AT := STerm ty_word) bIn x end) tbl.
    Proof. apply forallb_sc_spec. Qed.
```

## case_study/RiscvPmp/CFGVer/VerifierRel.v

### lines 852-875 (factors_witness_indep)

```coq
    (* SUFFICIENT: an x-free carrier makes the continuation blind to the drop's
       witness, which is the whole gap Phase 0's Hindep had to bridge.  The
       x-freeness premise is `occurs_check xIn a = Some a'` -- precisely what
       var_dead computes. *)
    Lemma factors_witness_indep {V : TYPE} {w : World} {x : LVar} {σ : Ty}
        {xIn : (x∷σ ∈ w)%katamaran} {pc' : PathCondition (wctx w - x∷σ)}
        (Hpc : occurs_check xIn (wco w) = Some pc')
        (a : A (wctx w)) (a' : A (wctx w - x∷σ))
        (Ha : occurs_check xIn a = Some a')
        (sPhi : forall w2 : World, Acc w w2 -> V w2 -> SHeap w2 -> 𝕊 w2)
        (Hfac : Factors a sPhi)
        (t1 t2 : Term (wctx w - x∷σ) σ) (w2 : World)
        (om2 : Acc (@wdrop w x σ xIn) w2) (v : V w2) (h : SHeap w2) :
      sPhi w2 (acc_trans (@acc_drop w x σ xIn pc' Hpc t1) om2) v h
      = sPhi w2 (acc_trans (@acc_drop w x σ xIn pc' Hpc t2) om2) v h.
    Proof.
      destruct Hfac as [g Hg]. rewrite !Hg. f_equal.
      rewrite !persist_trans. f_equal.
      rewrite !persist_subst. cbn.
      pose proof (occurs_check_sound xIn a) as HH.
      unfold OccursCheckSoundPoint in HH. rewrite Ha in HH.
      inversion HH as [? Heq|]. rewrite Heq.
      now rewrite !subst_shift_single.
    Qed.
```

### lines 1085-1110 (rdrop_dead_base)

```coq
  Lemma rdrop_dead_base {Sg0 : LCtx} : forall (w : World)
      (trans : Sub Sg0 w) (tbl : SInstrTableW w) (exits : SExitTable w)
      (os : SOpened w) (apc anp : Term (wctx w) ty_xlenbits) (wd : Term (wctx w) ty_word)
      (cPhi : unit -> SCHeap -> Prop)
      (sPhi : forall w2 : World, Acc w w2 -> Unit w2 -> SHeap w2 -> 𝕊 w2)
      (ch : SCHeap) (sh : SHeap (wctx w))
      (iota : Valuation w) (Hpc : instprop (wco w) iota),
      ℛ⟦RBox (RImpl RUnit (RImpl RHeap LogicalSoundness.RProp))⟧ cPhi sPhi iota ->
      ℛ⟦RHeap⟧ ch sh iota ->
      LogicalSoundness.psafe (drop_dead 0 trans tbl exits os apc anp wd sPhi sh) iota ->
      cPhi tt ch.
  Proof.
    intros. cbn in *.
    unfold RBox, RImpl in H. cbn in H.
    unfold unconditionally, assuming in H.
    specialize (H w acc_refl iota (inst_sub_id iota) Hpc).
    cbn in H, H1.
    specialize (H tt tt).
    rewrite wand_unfold in H.
    specialize (H eq_refl ch sh).
    rewrite wand_unfold in H.
    specialize (H H0).
    unfold LogicalSoundness.RProp in H. cbn in H.
    rewrite wand_unfold in H. apply H.
    unfold SHeapSpec.pure, T in H1. exact H1.
  Qed.
```

### lines 1444-1457 (dbundle5_persist)

```coq
  Lemma dbundle5_persist {Sg0 : LCtx} {w1 w2 : World} (om : Acc w1 w2)
      (trans : Sub Sg0 w1) (tbl : SInstrTableW w1) (exits : SExitTable w1)
      (os : SOpened w1)
      (apc anp : Term (wctx w1) ty_xlenbits) :
    persist (A := dcarrier5 Sg0) (dbundle5 trans tbl exits os apc anp) om
    = dbundle5 (persist (A := Sub Sg0) trans om) (persist_itableW om tbl)
        (persist_etable om exits) (persist_opened om os)
        (persist__term apc om) (persist__term anp om).
  Proof.
    unfold dbundle5, dcarrier5.
    rewrite zz_persist_itableW_subst. rewrite zz_persist_etable_subst.
    rewrite zz_persist_opened_subst.
    unfold persist__term. destruct om; cbn; now rewrite ?subst_sub_id.
  Qed.
```

### lines 1558-1562 (factors_of_omega_indep)

```coq
    Lemma factors_of_omega_indep {A : LCtx -> Type} {SubstA : Subst A}
        {V : TYPE} {w : World} (a : A (wctx w))
        (sPhi : forall w2 : World, Acc w w2 -> V w2 -> SHeap w2 -> 𝕊 w2) :
      OmegaIndep sPhi -> Factors (A := A) a sPhi.
    Proof. intros [g Hg]. exists (fun w2 _ v h => g w2 v h). exact Hg. Qed.
```

### lines 1593-1595 (rprop_error)

```coq
    Lemma rprop_error {w : World} (c : Prop) (msg : AMessage w) :
      ⊢ ℛ⟦LogicalSoundness.RProp⟧ c (SymProp.error msg).
    Proof. unfold LogicalSoundness.RProp; cbn. iIntros "%HF". destruct HF. Qed.
```

### lines 1597-1606 (rprop_or)

```coq
    Lemma rprop_or {w : World} (c1 c2 : Prop) (s1 s2 : 𝕊 w) :
      ℛ⟦LogicalSoundness.RProp⟧ c1 s1 -∗
      ℛ⟦LogicalSoundness.RProp⟧ c2 s2 -∗
      ℛ⟦LogicalSoundness.RProp⟧ (c1 \/ c2) (SymProp.angelic_binary s1 s2).
    Proof.
      unfold LogicalSoundness.RProp; cbn.
      iIntros "H1 H2 [Hs|Hs]".
      - iDestruct ("H1" with "Hs") as "%Hc". iPureIntro. now left.
      - iDestruct ("H2" with "Hs") as "%Hc". iPureIntro. now right.
    Qed.
```

### lines 2198-2213 (refine_guard)

```coq
    (* not moved now (core-theories churn is out of scope for this pass). *)
    Lemma refine_guard {SA CA} (RA : Rel SA CA) (P : Prop)
        (c : CHeapSpec CA) {w} (s : SHeapSpec SA w) :
      ((⌜P⌝ -∗ ℛ⟦RHeapSpec RA⟧ c s) ⊢
       ℛ⟦RHeapSpec RA⟧
         (CHeapSpec.bind (CHeapSpec.lift_purespec (CPureSpec.assume_formula P)) (fun _ => c))
         s)%I.
    Proof.
      constructor.
      intros ι Hpc H.
      cbn in H |- *.
      cbv [RSat RImpl RHeapSpec LogicalSoundness.RProp CHeapSpec.bind CHeapSpec.lift_purespec CPureSpec.assume_formula CPureSpec.assume_pathcondition] in H |- *.
      cbn in H |- *.
      intros cΦ sΦ HΦ ch sh Hh Hs HP.
      exact (H HP cΦ sΦ HΦ ch sh Hh Hs).
    Qed.
```

### lines 2570-2573 (cws_of_length)

```coq
    Lemma cws_of_length (words : bv xlenbits -> bv word) {w} (tbl : SInstrTable w)
        (ι : Valuation w) :
      length (cws_of words tbl ι) = length tbl.
    Proof. apply List.map_length. Qed.
```

## case_study/RiscvPmp/CFGVer/GenSegment.v (manual, orphaned scaffolding left by the dead declarations)

### after pruning, lines 611-876 of the pruned file: reg_convert header, COUNTED LOOPS / LoopSpec record and its comments, GenSegProjections (empty), THE EXTRA AS DATA header, Arguments of the deleted walk_reg / cell_spec records

```coq
(* ========================================================================== *)
(* 4. THE reg_convert TABLE — CANONICAL EQUATIONS                              *)
(* ========================================================================== *)

(* `asn_regidx_pts` dispatches through `reg_convert`, which matches on
   `bv.to_bitstring`: cbn will NOT reduce it at ANY delta setting -- only
   vm_compute does.  So every Iris-side segment proof needs these equations to
   get from `T4 ↦ᵣ _` to `x29 ↦ᵣ _`.

   Note X0 is None: x0 is hardwired zero and has no ghost cell, so
   `asn_regidx_pts X0 v` is Top. These lemmas were historically re-proved
   per file. Now centralized here as the canonical equations. *)

(* ========================================================================== *)
(* 4. COUNTED LOOPS                                                            *)
(* ========================================================================== *)

(* A loop is stated ONCE, as data, and BOTH its segment contracts plus its
   invariant are generated from that.

   THE CONTEXT IS A PARAMETER.  An earlier version fixed it at ["q";"d";"k"],
   which bought a large simplification -- `term_var "d"` resolves at whatever
   context it is written in, so no term has to be passed twice and nothing
   needs weakening under `asn.exist`.  It also made the framework fit exactly
   ONE of muladd's seven loops: six of them compare the counter against a
   REGISTER (needing a limit variable) and every one walks a POINTER (needing
   a pointer variable), and a fixed context has no room for either.  So Sigma
   is a parameter and the counter and the bases are explicit terms.

   THE PRICE is that a term must be supplied once per context it appears in --
   `gen_seg_contract` already pays this with base/base_a, and here the counter
   needs FOUR copies because the post binds a fresh variable and a
   `Term (Σ ▻ "a" ▻ "an")` does not weaken under `asn.exist "c"`.  Writing
   `term_var "k"` four times is tedious but it is resolution, not proof.

   THE CODE BASE CARRIES NO OFFSET: cfg_placement is `loop_base`, so the contract
   never mentions where the loop sits in the program.  Composition supplies
   q = programBase + head. *)

(* ========================================================================= *)
(*  C1 (PLAN-loop-automation.md) -- THE MECHANICAL LoopSpec FIELDS, DERIVED.  *)
(*                                                                           *)
(*  Six of a LoopSpec's fields state nothing a reader could not read off the  *)
(*  instruction list: where the body starts, how long it is, where the        *)
(*  fall-through goes, how much fuel it needs, and which way the branch       *)
(*  tests.  Written by hand they are that many separate opportunities to be   *)
(*  off by one -- and the part that actually bites is that a wrong one does   *)
(*  NOT fail where it was written.  It surfaces as a bare `False` deep in a   *)
(*  VC (cfgver-solve-vc's third entry is exactly this: a hand-authored        *)
(*  backward branch offset), or, worse, verifies a real loop that is not the  *)
(*  one in the program.                                                       *)
(*                                                                           *)
(*  NARROW form: the BACK EDGE's list index is an INPUT.  The wide form would *)
(*  find it by scanning for a branch whose target is at most its own address, *)
(*  which is the whole CFG pass; the caller always knows which loop they      *)
(*  mean, so naming its back edge costs them one number and buys the other    *)
(*  six fields.                                                               *)
(*                                                                           *)
(*  NOTHING HERE IS TRUSTED.  Every field this computes is re-checked         *)
(*  downstream -- the instruction table by the call site's containment, the  *)
(*  extent and                                                                *)
(*  both guards by the VC itself.  A wrong derivation therefore cannot make a *)
(*  false theorem; it can only fail to prove a true one.  That is what buys   *)
(*  the convenience below: `loop_shape` is TOTAL, answering with an empty     *)
(*  body (shape_num_instrs = 0) rather than threading an option through every *)
(*  LoopSpec literal, and `loop_shape_found` is the vm_compute-checkable      *)
(*  early error for the cases where that happened.                            *)

Record LoopSpec {Σ : LCtx} : Type := MkLoopSpec
  { loop_head_addr     : N            (* the LOOP's own load address (its head)         *)
    (* The loop's OWN annotated code, and nothing else (2026-09-25,
       PLAN-self-contained-segments.md).  Was `loop_prog` (the whole enclosing
       program) + `loop_first_instr` (an index into it) + `loop_num_instrs`,
       which made every loop contract name the program it sits in.  Where the
       loop sits is now a composition fact (loop_enter_from_seg's span swap). *)
  ; loop_code   : list AnnotInstr
  ; loop_exit_off   : N            (* fall-through target, RELATIVE to the head      *)
  ; loop_fuel   : nat

    (* C4: the loop's own CODE base, as a NAME plus its membership proof.  It
       used to be three fields -- loop_base / loop_base_pre / loop_base_post -- because a Term
       does not weaken, so the same variable had to be written once per
       context.  Storing the name and the In-proof instead lets the three
       Terms be DERIVED (below), which makes them agree by construction rather
       than by a convention nothing checked, and makes the composition lemmas'
       Hpa premise follow from Hpl by reflexivity.  In a LoopSpec literal the
       proof is written `_` and resolved by ctx.resolution. *)
  ; loop_base_var   : string
  ; loop_base_in    : (loop_base_var∷ty_xlenbits ∈ Σ)%katamaran

    (* THE COUNTER: its register, its variable (same treatment as loop_base_var --
       loop_counter_pre / loop_counter_post / loop_counter_post_ex were one variable at three weakenings), and
       its per-trip update. *)
  ; loop_counter_reg    : RegIdx
  ; loop_counter_var   : string
  ; loop_counter_in    : (loop_counter_var∷ty_xlenbits ∈ Σ)%katamaran
  ; loop_counter_step    : Val ty_xlenbits

    (* the classification: registers by spec list, every base with its bound,
       and an escape hatch for what a spec list cannot say -- a walking
       pointer's value, memory cells, anything loop-specific. *)
  ; loop_regs     : list reg_spec_rel
  ; loop_data_bounds_pre  : list (Term (Σ ▻ "a"∷ty_xlenbits) ty_xlenbits * N)
  ; loop_data_bounds_post : list (Term (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits) ty_xlenbits * N)
  ; loop_extra_pre  : Assertion (Σ ▻ "a"∷ty_xlenbits)
  ; loop_extra_post : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits)

    (* the branch, as a predicate on the counter's POST-decrement value.  Two
       fields rather than one plus a negation: Formula is not usefully closed
       under negation, and flipping a relop mechanically would be wrong for
       some comparison. *)
  ; loop_guard  : Term (Σ ▻ "a"∷ty_xlenbits) ty_xlenbits
                -> Formula (Σ ▻ "a"∷ty_xlenbits)
  ; loop_exit_guard  : Term (Σ ▻ "a"∷ty_xlenbits) ty_xlenbits
                -> Formula (Σ ▻ "a"∷ty_xlenbits)
  }.
Arguments LoopSpec : clear implicits.
Arguments MkLoopSpec {Σ}.

(* NOT `Arguments … : simpl never`, though that is the obvious way to make
   these behave like the record PROJECTIONS they replace.  It is too blunt:
   the examples' proofs rely on `cbn` reducing `loop_counter_pre (ldSpec iq)` -- a
   projection of a CONCRETE record -- down to `term_var "p1"`, and blocking
   the definition blocks that too.  The problem is only the VARIABLE case, in
   this file's own latch lemmas, where `cbn` would unfold `loop_counter_pre ls` into
   `term_var (loop_counter_var ls) …` and strand a `rewrite Hk` written against the
   folded form.  Those few sites say `cbn -[loop_counter_pre]` instead. *)

(* ...and the branch decision is the ONLY thing a contract adds.  Note it is
   applied to counter_after_step, never to the raw counter: the head decrements, THEN the
   branch tests, and that off-by-one is now unstateable. *)

(* ---- A1' : THE SEGMENT PROJECTIONS, so a hand-cut segment is solved the
       SAME WAY a loop is --------------------------------------------------

   `gen_loop_contract` has had `gen_loop_place`/`_instrs`/`_exit`
   since A3, and they are what let `loop_runs` discharge `itable_rel` and
   `etable_rel` inline -- a loop's caller never sees either obligation.  The
   SEGMENT generator had no such projections, so a hand-cut segment had to
   re-spell `gen_seg_contract`'s internals to reach the (since deleted) `seg_instr_table_ok` /
   `seg_exit_table_ok_at`.  Same contract shape, two different ways to use it.

   WHAT A1 WAS SUPPOSED TO BE.  The plan scoped A1 as "cfg_exits and
   cfg_exitCond are one datum stored twice -- replace both and derive".  That
   was rejected here because cfg_exits is SYMBOLIC and cfg_exitCond CONCRETE,
   related by etable_rel under a valuation.  PLAN-exit-targets.md (2026-09-25)
   resolved it the other way: there is no concrete copy in the contract at all.
   Soundness speaks about `inst cfg_exit ι` inside the ∀ ι that already scopes
   the precondition, and only the top-level bridge concretises it, at the ι it
   chooses itself.  So cfg_exitCond, etable_rel and the agreement obligation
   are all gone, and the PaddedLoop objection (cfg_init_addr ≠ placement) no
   longer arises: that field is gone too (PLAN-valid-blk-annot §8.2).

   So the real win is not removing a field; it is that the obligation is
   already DISCHARGED ONCE for everything the generators build, and the
   projections below extend that from loops to plain segments. *)
Section GenSegProjections.
  Context {Σ : LCtx}
    (base : Term Σ ty_xlenbits)
    (base_a : Term (Σ ▻ "a"∷ty_xlenbits) ty_xlenbits)
    (code : list AST)
    (target : N) (fl : nat) (regs : list reg_spec_rel)
    (extra_pre : Assertion (Σ ▻ "a"∷ty_xlenbits))
    (post : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits)).

  Let c : @CFGVerifierContract Σ :=
    gen_seg_contract base base_a code target fl regs extra_pre post.

End GenSegProjections.

(* ---- THE LATCH ------------------------------------------------------------

   `loop_body_trip`/`loop_final_trip` each leave one obligation about the BRANCH: the
   guard holds at trip S n, the exit guard holds at trip 0.  Both are the same
   three moves -- read the counter off the valuation, apply the machine's
   step, compare -- so they are proved ONCE here and instantiated per loop.

   There is a pair per relop family, not one relop-parametric lemma: a
   parametric version would need the two formulas' complementarity as a
   per-loop side condition, which is most of what these exist to delete.  The
   seven muladd loops use exactly two families:

     neq/eq    -- the counter (usually a walking POINTER) against a sentinel,
                  either a limit variable or a literal.  5 of 7.
     ult/ule   -- a countdown against a literal bound.  2 of 7.

   `Hstep` is the one place the machine's arithmetic enters: supply
   `bv_of_N_wrap_dec` for a decrement and `eq_sym (bv.of_N_add ..)` for an
   increment.  Everything else is bounds, stated in N so the caller never
   touches `bv.bin`. *)

(* Both builders take their facts as `forall n, P n -> ...`.  That is not
   decoration: a COUNTDOWN's no-wrap bound is FALSE for large n, so an
   unconditional hypothesis could not be discharged at all.  The two
   obligations only ever look at trip `S n` (where the guard half has
   `P (S n)`) and trip 0 (hence `HP0`, which `loop_runs` already carries), so
   this is exactly as strong as it needs to be. *)

(* ---- C2: THE AFFINE LATCH, SO A LOOP STATES ITS RECURRENCE ONCE ----------

   Spike (a) found that every `iota` in the tree is `anchor + n·stride` with
   every stride already a field of the `LoopSpec`, and -- the part that
   matters -- that the counter's ANCHOR IS FORCED rather than chosen: writing
   `counter n = sentinel − (n+1)·imm` reproduces all seven hand-written
   families exactly, because that is precisely what `loop_latch_obligation`
   demands.  It is two-sided (exit at trip 0, guard above it), which is what
   pins the `+1`.

   So the `+1` is the thing worth removing from user code: it is forced, it is
   invisible in the goal, and getting it wrong fails late.  The two lemmas
   below take the closed form as DATA -- an anchor and a stride -- and
   discharge every one of `loop_latch_ptr`/`_ctr`'s seven remaining premises
   from three N-level facts.  A loop then names its recurrence once, in
   `loop_ctr_down`/`loop_ctr_up`, and never writes `kv`, `w`, `ev`, or the
   wrap-around step again.

   WHY THE LATCH AND NOT JUST `iota`.  Deriving `iota` alone would have left
   each loop's `refine (loop_latch_ptr ...)` and its seven bullets standing --
   `mulinner_latch` and `walkup_latch` are byte-identical apart from variable
   names -- and would have forced ONE arithmetic on both families, where the
   pointer family wants N-subtraction and the counter family N-addition.  At
   this level each family keeps its own form and the user never writes either.

   NOT DERIVED, deliberately: the non-counter walking pointers.  They do not
   appear in `loop_latch_obligation` at all (only the counter and the limit
   do), so asking for them here would be asking for data the obligation
   cannot use. *)

(* NO tactic for the bounds block.  `loop_bound_le` above already IS the
   lemma; the only thing a tactic added was INFERRING the per-base value from
   the goal, and `refine` does that:

     repeat constructor;
     all: refine (loop_bound_le _ _ _ _ _ _ _); [cbn; reflexivity | lia | lia].

   `reflexivity` unifies the value evar against the valuation, so nothing has
   to be written out per base, and the reasoning stays in the lemma where it
   can be read and reused. *)

(* ========================================================================== *)
(* 5. THE EXTRA, AS DATA                                                       *)
(* ========================================================================== *)

(* §4 said a Sigma-generic memory builder was NOT worth building, because the
   base has to be weakened under `asn.exist` and the only weakening to hand is
   `subst _ sub_wk1` -- a recorded Theta(|Sigma|^2) driver, and opaque to
   `iFrame`.  That is true of a builder that takes TERMS.  A builder that takes
   a variable's NAME together with its In-proof does not weaken anything: it
   re-derives the variable at the wider context with `ctx.in_succ`, which is
   structural, transparent, and CONVERTIBLE with what the hand-written
   assertion produces.  Measured 2026-09-12: a hand-written extra and the
   built one are equal by `reflexivity`.

   So the loop's `ls_extra_*` can be DATA, and the step across the back edge
   becomes one lemma (`loop_extra_transfer`, GenCompose) instead of the same
   `iSplit` walk written once per loop. *)

Arguments MkWalkReg {Σ} walk_register walk_var {walk_var_in} walk_step walk_is_public.
Arguments walk_register {Σ}. Arguments walk_var {Σ}. Arguments walk_var_in {Σ}.
Arguments walk_step {Σ}. Arguments walk_is_public {Σ}.

Arguments MkCellSpecFull {Σ} cell_binder cell_base_var {cell_base_in} cell_offset
  cell_is_public cell_value.
Arguments cell_binder {Σ}. Arguments cell_base_var {Σ}. Arguments cell_base_in {Σ}.
Arguments cell_offset {Σ}. Arguments cell_is_public {Σ}. Arguments cell_value {Σ}.

```

## GenSegment.v history comment (GONE note), commit c3ec08b0 + Phase 2 edits
```
(* 2. THE SEGMENT EXIT CONDITION -- GONE (PLAN-exit-targets.md, 2026-09-25).
   `seg_exitCond ia targets` was the concrete copy of the exit; a contract now
   has ONE exit term (cfg_exit = exit_of_off base target) and no concrete copy,
   so seg_exitCond, seg_exitCond_hit/_inv/_inv1 and seg_exit_table_ok went with
   it.  The concrete exit address is `seg_addr ia target` below. *)

```

## GenCompose.v orphaned comments (sections 3-5 headings and notes of deleted lemmas), lines 428-536 after Phase 2 pruning, based on c3ec08b0
```
  (* seg_run_pinned_exit (a segment with more DECLARED exits than reachable
     ones, pinned by its postcondition) is GONE with PLAN-exit-targets.md: a
     contract has exactly one exit now, so seg_run_single_exit covers it.  Its
     only callers were the untracked two-exit muladd probes (sgL). *)

  (* ======================================================================== *)
  (* 3. THE LOOP COMBINATOR                                                   *)
  (* ======================================================================== *)

  (* ======================================================================== *)
  (* 4. CROSSING A CUT: WHEN THE VALUATION CHANGES                            *)
  (* ======================================================================== *)

  (* PERFORMANCE, and it is not a detail: SPLIT THE GOAL BEFORE FRAMING.
     `iFrame` searches every conjunct of the goal for each named hypothesis,
     so framing the ambient resources (F / pc / nextpc / the instruction
     store) while the generated blocks are still in the goal costs 46-66 s on
     segment G -- and framing them ONE at a time is worse still (`iFrame "Hpc"`
     alone did not finish in 300 s).  Peel the ambient half off first with
     `iSplitR "HF Hpc Hnpc Hinstrs"; [| iFrame]` and the same work is 0.4 s.
     Measured on ZZMladDvLoop2.v: 47.8 s -> 28.5 s for the whole file. *)


  (* ======================================================================== *)
  (* 5. COUNTED LOOPS                                                         *)
  (* ======================================================================== *)

  (* ---- ONE TRIP ---------------------------------------------------------- *)

  (* ---- THE ENTRY OBLIGATION, DISCHARGED BY SUBSTITUTION -------------------

     The first attempt at an entry proof reconciled a hand-written cut
     assertion with the loop's invariant resource by resource: fifteen
     cross-context `iApply`s of loop_reg_shift / loop_cell_shift.  It did not
     finish in four and a half minutes, and the diagnosis was that the whole
     activity is at the wrong layer.  A cut assertion is determined by its
     SUCCESSOR's precondition (PLAN-loop-automation F2), so it should be
     GENERATED from it -- and then the obligation is not a separation-logic
     proof at all but a VALUATION EQUALITY.

     One substitution does both jobs at once: `ζ` carries the predecessor's
     context S to the loop's R (muladd's segments live at ["p"], the tail loop
     at ["q";"ap";"bp";"e"]) AND absorbs the extra "an" binder, so no separate
     shifted copy of gen_loop_at_head is needed.  `Fin` is `Fr n` because with the
     post generated there is nothing left to transfer.

     Hval is `reflexivity` / `vm_compute` whenever ζ and the valuations are
     concrete, which they are at every call site.

     `Rest` is NOT optional and not a generalisation for its own sake: a
     predecessor's postcondition has to return everything its PREcondition
     consumed, or the executor drops it (sgL owns ten data cells and hands the
     loop two).  So the cut assertion is `successor's precondition ∗ frame`,
     and the frame is exactly what the loop never touches.  Pass `⊤%asn` when
     there is none. *)
  (* The `Subst Assertion` instance lives inside `Module Import asn` and is
     not in scope here, so `subst` on an Assertion does not resolve. *)
  #[local] Existing Instance asn.sub_assertion.

  (* ---- THE WHOLE LOOP ----------------------------------------------------- *)

  (* ---- THE EXTRA, STEPPED GENERICALLY ------------------------------------

     With `ls_extra_*` built from data (GenSegment §5), the walk of iSplits
     that every loop's frame proof used to spell out becomes one lemma.  What
     a caller supplies is three things, and each is exactly the loop's own
     content:

       Hw : per walking register, what both sides evaluate to and why equal;
       Hf : the pure facts the postcondition DROPS, at trip n;
       Hc : the cell trade with the reservoir.

     Nothing else survives -- the registers, their secLeak facts and the
     nesting are all discharged here, once. *)

  (* ---- WHERE THE RESERVOIR COMES FROM ------------------------------------

     Everything above ASSUMES the reservoir: `loop_invariant` carries `Fr n`, the
     trip step trades with it, and at trip 0 it is empty.  Nothing so far said
     where a caller GETS one, which is what a real program proof has to supply
     before it can instantiate any of this.

     `loop_reservoir_intro` is the general answer: a reservoir IS a block of per-trip
     resources, so producing one is producing `A` at each future trip's
     valuation.  `loop_reservoir_words` is the case that actually occurs -- a loop
     walking an array of words -- where the block is n memory cells at
     addresses the caller computes, and the per-trip obligation collapses to
     one arithmetic fact about `addr i`. *)

  (* ---- CARRYING THE ARRAY ACROSS THE TRIPS -------------------------------

     Everything above builds the reservoir and files finished trips away, but
     never JOINED the two: every loop so far instantiated `Hc` by DISCARDING
     the cells it wrote.  That is fatal for a loop whose whole point is the
     array it writes, and it is the last hand-written premise of
     `loop_back_edge_std`.

     `loop_carry` is the frame that does both halves at once, and
     `loop_cells_trade` IS `Hc` for it.  The trade turns out to be a PURE
     PERMUTATION -- peel one cell off the reservoir, push the finished one onto
     the done block, and the two sides are the same resources -- so it carries
     no arithmetic and no per-loop content.  That is what makes it machinery:
     one lemma serves every loop, for any number of cells, at any publicness.

     Publicness is a FIELD of `cell_spec`, so the reservoir's per-cell resource
     has to branch on it too: `mem_cell_res true` additionally knows its contents
     are public, which is what a loop reading a public array (muladd's I, K, M
     all read one) needs.  `mem_cell_res false` IS `mem_word`, by conversion. *)

```
