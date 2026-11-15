(* ZZ probe: print the leaves rv_leaf cannot close in ZZHoistD0.zz_d0_late_or *)
From Katamaran Require Import RiscvPmp.CFGVer.Example.Prelude.
From Katamaran Require Import RiscvPmp.CFGVer.GenSegment.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamLoopD.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamClose.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.MuladdParamLoopD0.
From Katamaran Require Import RiscvPmp.CFGVer.Example.Muladd.ZZHoistD0.

Ltac print_ctx :=
  try (match reverse goal with H : ?T |- _ => idtac "  " H ":" T; fail end);
  match goal with |- ?G => idtac "  ⊢" G end.

Ltac rv_prep :=
  cbn -[Erasure.inst_symprop] in *;
  repeat match goal with v : RelVal _ |- _ =>
    is_var v; let l := fresh "l" in let r := fresh "r" in destruct v as [l r] end;
  cbn -[Erasure.inst_symprop bv.add bv.mul bv.shiftl bv.shiftr bv.land bv.sext bv.unsigned bv.of_N bv.ult bv.ule] in *;
  repeat match goal with H : ?A /\ ?A |- _ => destruct H as [H _]
                       | H : _ /\ _ |- _ => destruct H end;
  repeat match goal with H : @eq (RelVal _) _ _ |- _ =>
    pose proof (f_equal ty.projLeftRV H); pose proof (f_equal ty.projRightRV H); clear H end;
  cbn -[Erasure.inst_symprop bv.add bv.mul bv.shiftl bv.shiftr bv.land bv.sext bv.unsigned bv.of_N bv.ult bv.ule] in *;
  repeat match goal with x : bv _ |- _ => clear x end;
  repeat match goal with |- _ /\ _ => split end.

Ltac mb_search_dbg :=
  lazymatch goal with
  | |- exists _, _ =>
      (repeat eexists; repeat split;
       try (lazymatch goal with
            | |- Erasure.inst_eformula' _ _ => cbn -[Erasure.inst_symprop ty.SyncVal]
            | |- Erasure.inst_eq _ _ => cbn -[Erasure.inst_symprop ty.SyncVal] end);
       try mb_eq_evar); mb_search_dbg
  | |- _ /\ _ => split; mb_search_dbg
  | |- True => exact I
  | |- forall _, _ => intro; mb_search_dbg
  | |- _ \/ _ => first [ left; mb_search_dbg | right; mb_search_dbg ]
  | |- _ => first [ solve [ rv_leaf ]
                  | idtac "==== LEAF FAIL (raw) ===="; print_ctx;
                    rv_prep; idtac "==== after rv_leaf prep ===="; print_ctx; fail ]
  end.

Lemma zz_d0_late_or_dbg :
  cfg_vc_loop (selfBlk (d0RecRaw (fun a => asn.or a (asn.formula formula_false)))) d0_annot.
Proof.
  intros; vm_compute; solve_vc;
  try solve_symbase_fetch;
  cbn [Erasure.inst_symprop];
  cbn -[Erasure.inst_symprop] in * |- ;
  erasure_norm; cbn -[Erasure.inst_symprop ty.SyncVal].
  all: try mb_search_dbg.
  idtac "==== REMAINING ====". Show.
Admitted.
