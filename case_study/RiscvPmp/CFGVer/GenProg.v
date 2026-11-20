(* ========================================================================= *)
(* CFGVer/GenProg.v -- THE generic whole-program bridge                       *)
(* (PLAN-general-endtoend.md A3).  gen_prog_contract states a program's       *)
(* precondition in generator form (reg_spec_q registers, caller-proved facts, *)
(* gen_data_at data incl. DPtr pointer arguments); gen_prog_noninterferent   *)
(* turns its VC into noninterferent_strong with the ImplPre done once, via   *)
(* EndToEnd.cfg_instrs_endToEnd_gen.  Needs both GenCompose (exit fact) and  *)
(* EndToEnd (the core), which are otherwise independent -- hence its own     *)
(* file.                                                                     *)
(* ========================================================================= *)
From Coq Require Import
     ZArith.ZArith Lists.List micromega.Lia Strings.String.
From Katamaran Require Import
     Notations Bitvector Semantics
     RiscvPmp.CFGVer.Spec RiscvPmp.Machine RiscvPmp.Sig.
From stdpp Require Import gmap.
From Katamaran Require Import
     RiscvPmp.CFGVer.Verifier
     RiscvPmp.CFGVer.VerifierRel
     RiscvPmp.CFGVer.SpecIris
     RiscvPmp.CFGVer.TablesRel
     RiscvPmp.CFGVer.Noninterference
     RiscvPmp.CFGVer.SpecLists
     RiscvPmp.CFGVer.Tables
     RiscvPmp.CFGVer.Contracts
     RiscvPmp.CFGVer.GenSegment
     RiscvPmp.CFGVer.Adequacy
     RiscvPmp.CFGVer.Validity
     RiscvPmp.CFGVer.GenCompose
     RiscvPmp.CFGVer.EndToEnd.
From iris.base_logic Require Import lib.gen_heap lib.iprop invariants.
From iris.proofmode Require string_ident tactics.

Import RiscvPmpProgram.
Local Unset Implicit Arguments.
Import ctx.resolution.
Import ctx.notations.
Import bv.notations.
Import env.notations.
Import ListNotations.
Import RiscvPmpCFGVerifExecutor.
Import Assembly.
Import RiscvPmp.Sig.
Import iris.proofmode.tactics.
Import IrisInstanceBinary.
Import RiscvPmpIrisInstance2.
Import RiscvPmpSemantics.
Import RiscvPmpIrisAdeqParams2.
Import IrisModelBinary.RiscvPmpIrisBase2.

(* ========================================================================== *)
(* gen_prog_noninterferent: ONE bridge for a whole program, ImplPre done once *)
(* (PLAN-general-endtoend.md A3).                                             *)
(* ========================================================================== *)
(* A whole-program contract in generator form: the code at the base variable
   `pb`, its exit the fall-through, and a precondition made of
     - registers as reg_spec_q (PQExist / PQConst / PQAt "x" k: the register
       holds a logic variable plus an offset -- pointer arguments, lengths),
     - arbitrary `facts` the caller proves at the statement's valuation,
     - the data, through gen_data_at from base + doff (DPtr for data that
       lives behind a pointer argument, anywhere).
   The bridge concludes noninterferent_strong at the statement the generator
   determines; its premises are a valuation, sync-ness of the register
   variables, NoDup, data_ok, and data_layout_ok (the cells disjoint from
   each other and from the code) -- no hand-written ImplPre.  The valuation
   is of R only: the arrays' VALUES (the contract's data_vctx variables) are
   chosen by the bridge itself, after the runs, from the two memories
   (EndToEnd.data_vals, PLAN-arrv D9), so no premise can mention them. *)



Lemma gen_regs_q_concretize `{sailGS2 Σ'} {Σ} (ι : Valuation Σ) (va : RelVal ty_xlenbits)
    (specs : list (reg_spec_q Σ)) :
  Forall (reg_q_sync ι) specs ->
  asn.interpret (gen_pre (map (concretize_reg_q ι) specs)) ι.["a"∷ty_xlenbits ↦ va]
  ⊢ asn.interpret (gen_regs_q specs) ι.["a"∷ty_xlenbits ↦ va].
Proof.
  induction specs as [|[r sp] rest IH]; intros Hs; [done|].
  inversion Hs as [|? ? Hh Ht]; subst.
  cbn [gen_pre gen_regs_q map List.fold_right asn.interpret].
  iIntros "[Hh Hr]". iSplitL "Hh"; [|iApply (IH Ht with "Hr")].
  destruct sp as [| |[v|b bIn k]]; cbn [concretize_reg_q gen_reg_asn gen_reg_asn_q val_spec_map].
  - cbn; iExact "Hh".
  - cbn; iExact "Hh".
  - iExact "Hh".
  - cbn in Hh. unfold addr_off.
    assert (Hreg : forall {Γ} (ι0 : Valuation Γ) (t1 t2 : Term Γ ty_xlenbits),
        inst (T := fun Σ => Term Σ ty_xlenbits) t1 ι0 = inst (T := fun Σ => Term Σ ty_xlenbits) t2 ι0 ->
        asn.interpret (asn_regidx_pts r t1) ι0 ⊣⊢ asn.interpret (asn_regidx_pts r t2) ι0).
    { intros Γ ι0 t1 t2 E. unfold asn_regidx_pts. destruct (reg_convert r); cbn; [rewrite E|]; reflexivity. }
    match goal with |- context [asn_regidx_pts (gpr_idx r) ?t] => remember t as T eqn:ET end.
    assert (Hi : inst (T := fun Σ => Term Σ ty_xlenbits) T ι.["a"∷ty_xlenbits ↦ va]
                 = SyncVal (if bv.eqb (@bv.of_N xlenbits k) bv.zero then rv_val (env.lookup ι bIn)
                            else bv.add (rv_val (env.lookup ι bIn)) (bv.of_N k))).
    { subst T. destruct (bv.eqb (bv.of_N k) bv.zero); cbn [inst inst_term env.lookup]; rewrite Hh; reflexivity. }
    match goal with |- context [asn_regidx_pts (gpr_idx r) (if ?c then ?x else ?y)] =>
      remember (if c then x else y) as T2 eqn:ET2 end.
    assert (Hi2 : inst (T := fun Σ => Term Σ ty_xlenbits) T2 ι.["a"∷ty_xlenbits ↦ va]
                  = SyncVal (if bv.eqb (@bv.of_N xlenbits k) bv.zero then rv_val (env.lookup ι bIn)
                             else bv.add (rv_val (env.lookup ι bIn)) (bv.of_N k))).
    { subst T2. destruct (bv.eqb (bv.of_N k) bv.zero); cbn [inst inst_term];
      change (env.lookup (ι.["a"∷ty_xlenbits ↦ va]) (ctx.in_succ bIn)) with (env.lookup ι bIn);
      rewrite Hh; cbn [rv_val ty.projLeft]; reflexivity. }
    iPoseProof (proj1 (proj1 (bi.equiv_entails _ _) (Hreg _ _ T T2 (eq_trans Hi (eq_sym Hi2)))) with "Hh") as "Hh".
    cbn [asn.interpret]. iFrame "Hh". cbn. rewrite Hi2. done.
Qed.


#[local] Existing Instance asn.sub_assertion.

Lemma gen_prog_noninterferent {R : LCtx} (pb : string) (pIn : (pb∷ty_xlenbits ∈ R)%katamaran)
    regs facts doff data instrs fuel post (ι : Valuation R) (init_addr : N)
    (Hp : env.lookup ι pIn = SyncVal (bv.of_N init_addr))
    (Hsync : Forall (reg_q_sync ι) regs)
    (HND : NoDup (map reg_spec_idx (map (concretize_reg_q ι) regs)))
    (Hfacts : forall `{sailGS2 Σ}, ⊢ asn.interpret facts ι.["a"∷ty_xlenbits ↦ SyncVal (bv.of_N init_addr)])
    (Hok : data_ok ι (init_addr + doff) data)
    (HLayout : data_layout_ok init_addr (length instrs) (concretize_data ι (init_addr + doff) data))
    (Hlen : (init_addr + 4 * N.of_nat (length instrs) < lenAddr)%N)
    (valid : ValidCFGVerifierContract (gen_prog_contract pb pIn regs facts doff data instrs fuel post)) :
  ni_cells init_addr instrs (init_addr + 4 * N.of_nat (length instrs))%N
    (map (concretize_reg_q ι) regs) (concretize_data ι (init_addr + doff) data).
Proof.
  intros γ1 γ2 μ1 μ2 ws Hmem1 Hmem2 HpubReg HpubMem
    HInitReg1 HInitReg2 HInitMem1 HInitMem2
    γ1curpriv γ2curpriv γ1pc γ2pc Htrace n γ1' μ1' steps1.
  (* the arrays' values, chosen now that the runs are fixed (PLAN-arrv D9) *)
  set (V := data_vctx data).
  set (ιV := data_vals ι (init_addr + doff) μ1 μ2 data : Valuation V).
  assert (Hpl : inst (T := fun Σ => Term Σ ty_xlenbits) (subst (@term_var R pb _ pIn) (sub_cat_left V)) (ι ►► ιV)
                = SyncVal (@bv.of_N xlenbits init_addr)).
  { rewrite inst_subst inst_sub_cat_left. exact Hp. }
  eapply (@cfg_instrs_endToEnd_gen γ1 γ2 γ1' μ1 μ2 μ1' instrs
    (init_addr + 4 * N.of_nat (length instrs))%N n ws (R ▻▻ V) (ι ►► ιV)
    _ HpubReg (concretize_data ι (init_addr + doff) data) HpubMem
    _ valid eq_refl init_addr).
  all: try assumption.
  - unfold gen_prog_contract, gen_seg_contract. cbn [cfg_exit].
    apply (seg_exit_table_ok _ _ init_addr (4 * N.of_nat (length instrs))). exact Hpl.
  - intros Σ' GS'.
    set (ιa := (ι ►► ιV).["a"∷ty_xlenbits ↦ SyncVal (@bv.of_N xlenbits init_addr)]).
    assert (Hup : inst (sub_up1 (b := "a"∷ty_xlenbits) (sub_cat_left V)) ιa
                  = ι.["a"∷ty_xlenbits ↦ SyncVal (@bv.of_N xlenbits init_addr)]).
    { unfold ιa. rewrite inst_sub_up1 inst_sub_cat_left. reflexivity. }
    assert (Hζ : inst (gen_prog_ζ V) ιa = ι).
    { unfold gen_prog_ζ, ιa. rewrite inst_subst inst_sub_wk1 inst_sub_cat_left. reflexivity. }
    assert (Hν : inst (gen_prog_ν V) ιa = ιV).
    { unfold gen_prog_ν, ιa. rewrite inst_subst inst_sub_wk1 inst_sub_cat_right. reflexivity. }
    iIntros "(Hregs & Hmem & Hpriv & #Hinv)".
    iPoseProof (gen_implpre (map (concretize_reg_q ι) regs) ι.["a"∷ty_xlenbits ↦ SyncVal (@bv.of_N xlenbits init_addr)]
                  HpubReg HND HInitReg1 HInitReg2 with "Hregs") as "Hpre".
    iPoseProof (gen_regs_q_concretize ι _ regs Hsync with "Hpre") as "Hregs".
    assert (Ha : inst (T := fun Σ => Term Σ ty_xlenbits)
                   (subst (t_add (@term_var R pb _ pIn) (Z.of_N doff)) (gen_prog_ζ V)) ιa
                 = SyncVal (@bv.of_N xlenbits (init_addr + doff))).
    { rewrite inst_subst Hζ. unfold t_add. cbn [inst inst_term].
      rewrite Hp. cbn. f_equal; rewrite bv.of_Z_N -bv.of_N_add; reflexivity. }
    iPoseProof (@gen_implpre_data _ _ _ _ (gen_prog_ζ V) ιa ι Hζ μ1 μ2 data _
                  (init_addr + doff)%N (gen_prog_ν V) Ha Hν Hok HInitMem1 HInitMem2 with "Hmem") as "Hdata".
    iPoseProof (Hfacts Σ' GS') as "Hf".
    unfold gen_prog_contract, gen_seg_contract, gen_seg_contract_at, extend_to_minimal_pre.
    cbn [cfg_precondition asn.interpret].
    rewrite asn_canon_interp. cbn [asn.interpret].
    rewrite !asn.interpret_subst Hup.
    iFrame "Hpriv Hinv Hdata Hregs Hf".
    assert (Hpa : inst (T := fun Σ => Term Σ ty_xlenbits) (subst (@term_var R pb _ pIn) (gen_prog_ζ V)) ιa
                  = SyncVal (@bv.of_N xlenbits init_addr)) by (rewrite inst_subst Hζ; exact Hp).
    unfold asn_pc_eq, gen_base_bound, gen_regs_at. cbn [asn.interpret List.fold_right].
    iSplitR; [iSplit; [iPureIntro|done]|].
    { cbn [instprop instprop_formula].
      transitivity (SyncVal (@bv.of_N xlenbits init_addr)); [reflexivity|symmetry; exact Hpa]. }
    iSplitR; [iSplit; [iPureIntro|done]|].
    { cbn [instprop instprop_formula inst inst_term].
      (* the base's inst carries the chunk's instance, not Hpa's: restate Hpa at it *)
      match goal with |- context [uop.evalRel uop.unsigned ?X] => pose proof (Hpa : X = _) as EX; rewrite EX end.
      cbn. rewrite data_unsigned_of_N_small; [|unfold lenAddr in Hlen; lia]. lia. }
    iSplit; [iPureIntro; cbn; repeat split; reflexivity|done].
Qed.

(* ---- gen_prog_ni: the bridge composed with ni_of_cells (PLAN-cleanup-2 C5)
   Concludes the kernel statement noninterferent_strong directly.  After
   `apply (gen_prog_ni pb _ regs facts doff data instrs fuel post ι init_addr)`
   the goals come in this order: clear_of_code, in_range, the two ≡ₚ
   (registers, cells), then gen_prog_noninterferent's eight premises. *)
Lemma gen_prog_ni {R : LCtx} (pb : string) (pIn : (pb∷ty_xlenbits ∈ R)%katamaran)
    regs facts doff data instrs fuel post (ι : Valuation R) (init_addr : N)
    (rs : list reg_spec) (m : mem_layout)
    (Hclear : clear_of_code init_addr instrs m)
    (Hrange : in_range init_addr instrs m)
    (Hregs : rs ≡ₚ map (concretize_reg_q ι) regs)
    (Hcells : cells m ≡ₚ concretize_data ι (init_addr + doff) data)
    (Hp : env.lookup ι pIn = SyncVal (bv.of_N init_addr))
    (Hsync : Forall (reg_q_sync ι) regs)
    (HND : NoDup (map reg_spec_idx (map (concretize_reg_q ι) regs)))
    (Hfacts : forall `{sailGS2 Σ}, ⊢ asn.interpret facts ι.["a"∷ty_xlenbits ↦ SyncVal (bv.of_N init_addr)])
    (Hok : data_ok ι (init_addr + doff) data)
    (HLayout : data_layout_ok init_addr (length instrs) (concretize_data ι (init_addr + doff) data))
    (Hlen : (init_addr + 4 * N.of_nat (length instrs) < lenAddr)%N)
    (valid : ValidCFGVerifierContract (gen_prog_contract pb pIn regs facts doff data instrs fuel post)) :
  noninterferent_strong init_addr instrs (init_addr + 4 * N.of_nat (length instrs))%N rs m.
Proof.
  apply (ni_of_cells init_addr instrs _ rs (map (concretize_reg_q ι) regs) m
           (concretize_data ι (init_addr + doff) data) Hclear Hrange Hregs Hcells).
  exact (gen_prog_noninterferent pb pIn regs facts doff data instrs fuel post ι init_addr
           Hp Hsync HND Hfacts Hok HLayout Hlen valid).
Qed.

(* ---- data_layout_ok from INTERVALS -------------------------------------- *)
(* A concretized layout is a list of contiguous RUNS of statement words (one
   per DCell/DArr/DBytes stretch between pointers).  data_layout_runs turns
   the bridge's data_layout_ok into interval arithmetic: each run in range
   and clear of the code, the runs pairwise disjoint.  A caller rewrites its
   concretized data to data_runs (concretize_run_map) and finishes with lia. *)

(* the statement cells of one run: m words from off *)
Definition data_run (off : N) (m : nat) (pub : bool) : list mem_cell :=
  List.map (fun i => ((off + 4 * N.of_nat i)%N, pub_spec pub)) (seq 0 m).

Definition data_runs (rs : list (N * nat * bool)) : list mem_cell :=
  concat (List.map (fun '(off, m, pub) => data_run off m pub) rs).

(* how concretize_data's arrays meet data_run *)
Lemma concretize_run_map (off : N) (m : nat) (pub : bool) :
  List.map (fun i => ((off + 4 * N.of_nat i)%N, pub_spec pub)) (seq 0 m)
  = data_run off m pub.
Proof. reflexivity. Qed.

Lemma data_run_bin (off : N) (m : nat) (pub : bool) :
  (off + 4 * N.of_nat m <= lenAddr)%N ->
  forall i s, data_run off m pub !! i = Some s -> bv.bin (cell_addr s) = (off + 4 * N.of_nat i)%N.
Proof.
  intros Hm i s Hs. unfold data_run in Hs.
  change (List.map ?f (seq 0 m)) with (f <$> seq 0 m) in Hs.
  rewrite list_lookup_fmap in Hs.
  destruct (seq 0 m !! i) as [j|] eqn:E; [|discriminate]. cbn in Hs. injection Hs as <-.
  apply lookup_seq in E as [-> Hj]. unfold cell_addr. cbn [fst]. apply bv.bin_of_N_small.
  pose proof lenAddr_small_word as HL. change word with xlenbits in HL.
  change xlenbits with 32%nat in HL. change word with 32%nat. lia.
Qed.

Lemma data_run_cells (off : N) (m : nat) (pub : bool) :
  (off + 4 * N.of_nat m <= lenAddr)%N ->
  Forall (fun s : mem_cell => (off <= bv.bin (cell_addr s) /\ bv.bin (cell_addr s) + 4 <= off + 4 * N.of_nat m)%N) (data_run off m pub)
  /\ ForallOrdPairs data_cell_sep (data_run off m pub).
Proof.
  intros Hm. assert (Hl : length (data_run off m pub) = m) by (unfold data_run; rewrite length_map length_seq; reflexivity).
  pose proof (contig_data_cells off (data_run off m pub)) as H. rewrite Hl in H.
  apply H; [exact Hm|]. apply data_run_bin. exact Hm.
Qed.

Lemma ForallOrdPairs_app {A} (R : A -> A -> Prop) (l1 l2 : list A) :
  ForallOrdPairs R l1 -> ForallOrdPairs R l2 ->
  (forall a b, In a l1 -> In b l2 -> R a b) -> ForallOrdPairs R (l1 ++ l2).
Proof.
  induction l1 as [|a l1 IH]; intros H1 H2 Hx; [exact H2|].
  inversion H1 as [|? ? Ha H1']; subst. cbn. constructor.
  - apply List.Forall_app. split; [exact Ha|]. apply List.Forall_forall. intros b Hb. apply Hx; [left; reflexivity|exact Hb].
  - apply IH; [exact H1'|exact H2|]. intros x y Hx' Hy. apply Hx; [right; exact Hx'|exact Hy].
Qed.

Lemma data_run_in (off : N) (m : nat) (pub : bool) s :
  (off + 4 * N.of_nat m <= lenAddr)%N -> In s (data_run off m pub) ->
  (off <= bv.bin (cell_addr s) /\ bv.bin (cell_addr s) + 4 <= off + 4 * N.of_nat m)%N.
Proof.
  intros Hm Hs. destruct (data_run_cells off m pub Hm) as [Hf _].
  rewrite List.Forall_forall in Hf. exact (Hf s Hs).
Qed.

Lemma data_layout_runs (start : N) (ncode : nat) (rs : list (N * nat * bool)) :
  Forall (fun '(off, m, _) => (off + 4 * N.of_nat m <= lenAddr)%N /\
            (off + 4 * N.of_nat m <= start \/ start + 4 * N.of_nat ncode <= off)%N) rs ->
  ForallOrdPairs (fun '(o1, m1, _) '(o2, m2, _) =>
            (o1 + 4 * N.of_nat m1 <= o2 \/ o2 + 4 * N.of_nat m2 <= o1)%N) rs ->
  data_layout_ok start ncode (data_runs rs).
Proof.
  induction rs as [|[[off m] pub] rs IH]; intros Hr Hd; [split; constructor|].
  inversion Hr as [|? ? Hh Hr']; subst. cbn in Hh. destruct Hh as [Hm Hc].
  inversion Hd as [|? ? Hd1 Hd']; subst.
  destruct (IH Hr' Hd') as [IHf IHp].
  destruct (data_run_cells off m pub Hm) as [Hf Hp].
  unfold data_runs. cbn [List.map concat]. fold (data_runs rs).
  split.
  - apply List.Forall_app. split; [|exact IHf].
    eapply Forall_impl; [exact Hf|]. intros s Hs. cbv beta in Hs |- *.
    change (ty.Val ty_word) with (bv word) in *. lia.
  - apply ForallOrdPairs_app; [exact Hp|exact IHp|].
    intros a b Ha Hb. pose proof (data_run_in off m pub a Hm Ha) as Ia.
    unfold data_runs in Hb. apply in_concat in Hb as [l [Hl Hb]].
    apply in_map_iff in Hl as [[[o2 m2] p2] [<- Hin]].
    rewrite List.Forall_forall in Hd1. pose proof (Hd1 _ Hin) as Hsep. cbn in Hsep.
    rewrite List.Forall_forall in Hr'. pose proof (Hr' _ Hin) as Hm2'. cbn in Hm2'. destruct Hm2' as [Hm2 _].
    pose proof (data_run_in o2 m2 p2 b Hm2 Hb) as Ib.
    unfold data_cell_sep. change (ty.Val ty_word) with (bv word) in *. lia.
Qed.

(* ---- consing one cell onto a layout (PLAN-cleanup-2 C4) -------------------
   One copy of the helpers RsaSpikeSubResult.v (data_layout_cell_cons) and
   RsaCcopyGateResult.v (data_layout_cons + cell_sep_runs) each carried. *)
Lemma data_layout_cons (start : N) (ncode : nat) (c : mem_cell) cs :
  (bv.bin (cell_addr c) + 4 <= lenAddr)%N ->
  (bv.bin (cell_addr c) + 4 <= start \/ start + 4 * N.of_nat ncode <= bv.bin (cell_addr c))%N ->
  Forall (data_cell_sep c) cs ->
  data_layout_ok start ncode cs -> data_layout_ok start ncode (c :: cs).
Proof. intros H1 H2 H3 [Hf Hp]. split; [constructor; [split; assumption | exact Hf] | constructor; assumption]. Qed.

(* a cell clear of every run is clear of every cell of the runs *)
Lemma cell_sep_runs (a : N) s (rs : list (N * nat * bool)) :
  (a + 4 <= lenAddr)%N ->
  Forall (fun '(off, m, _) => (off + 4 * N.of_nat m <= lenAddr)%N /\
            (a + 4 <= off \/ off + 4 * N.of_nat m <= a)%N) rs ->
  Forall (data_cell_sep (a, s)) (data_runs rs).
Proof.
  intros Ha Hr.
  pose proof lenAddr_small_word as HL. change word with xlenbits in HL. change xlenbits with 32%nat in HL.
  assert (Hb : bv.bin (cell_addr (a, s)) = a).
  { unfold cell_addr. cbn [fst]. apply bv.bin_of_N_small. change word with 32%nat. lia. }
  apply List.Forall_forall. intros b Hin.
  unfold data_runs in Hin. apply in_concat in Hin as [l [Hl Hin]].
  apply in_map_iff in Hl as [[[o2 m2] p2] [<- Hin2]].
  rewrite List.Forall_forall in Hr. destruct (Hr _ Hin2) as [Hm2 Hsep].
  pose proof (data_run_in o2 m2 p2 b Hm2 Hin) as Ib.
  unfold data_cell_sep. rewrite Hb. try change (ty.Val ty_word) with (bv word) in *. lia.
Qed.

(* a cell at a, then runs: the two lemmas above together *)
Lemma data_layout_cell_cons (start : N) (ncode : nat) (a : N) s (rs : list (N * nat * bool)) :
  (a + 4 <= lenAddr)%N ->
  (a + 4 <= start \/ start + 4 * N.of_nat ncode <= a)%N ->
  Forall (fun '(off, m, _) => (off + 4 * N.of_nat m <= lenAddr)%N /\
            (a + 4 <= off \/ off + 4 * N.of_nat m <= a)%N) rs ->
  data_layout_ok start ncode (data_runs rs) ->
  data_layout_ok start ncode ((a, s) :: data_runs rs).
Proof.
  intros Ha Hc Hr Hl.
  pose proof lenAddr_small_word as HL. change word with xlenbits in HL. change xlenbits with 32%nat in HL.
  assert (Hb : bv.bin (cell_addr (a, s)) = a).
  { unfold cell_addr. cbn [fst]. apply bv.bin_of_N_small. change word with 32%nat. lia. }
  apply data_layout_cons;
    [rewrite Hb; exact Ha | rewrite Hb; exact Hc | exact (cell_sep_runs a s rs Ha Hr) | exact Hl].
Qed.

(* ---- blocks_disjoint for a statement's literal block list (C4) ------------
   Unfold the caller's block-list definition first; the premises in context
   must give the pairwise separation as linear N facts. *)
Ltac solve_blocks_disjoint :=
  unfold blocks_disjoint, blk_end; cbn [blk_addr blk_words];
  repeat (first [apply FOP_cons | apply FOP_nil | apply List.Forall_cons | apply List.Forall_nil]);
  cbn [blk_addr blk_words length]; rewrite ?repeat_length;
  cbn [N.of_nat Pos.of_succ_nat Pos.succ]; lia.
