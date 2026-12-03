(******************************************************************************)
(* Copyright (c) 2020 Steven Keuchel, Dominique Devriese, Sander Huyghebaert  *)
(* All rights reserved.                                                       *)
(*                                                                            *)
(* Redistribution and use in source and binary forms, with or without         *)
(* modification, are permitted provided that the following conditions are     *)
(* met:                                                                       *)
(*                                                                            *)
(* 1. Redistributions of source code must retain the above copyright notice,  *)
(*    this list of conditions and the following disclaimer.                   *)
(*                                                                            *)
(* 2. Redistributions in binary form must reproduce the above copyright       *)
(*    notice, this list of conditions and the following disclaimer in the     *)
(*    documentation and/or other materials provided with the distribution.    *)
(*                                                                            *)
(* THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS        *)
(* "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED  *)
(* TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR *)
(* PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR          *)
(* CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL,      *)
(* EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO,        *)
(* PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR         *)
(* PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF     *)
(* LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING       *)
(* NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS         *)
(* SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.               *)
(******************************************************************************)

(* The specification used by the MinimalCaps block verifier.

   Unlike the universal contract specification (Contracts/Definitions.v), it
   doesn't use the logical relation (the [safe] predicate): blocks are verified
   against ordinary separation logic pre- and postconditions about registers
   and memory. Therefore:

   - no function has a contract: every call is inlined;
   - memory reads and writes need a points-to chunk for the address;
   - the ghost lemmas, which only manipulate [safe], [gprs] and pure facts
     about permissions, are no-ops (⊤ ⊢ ⊤). In particular, the general purpose
     registers are not wrapped in [gprs]: a block's precondition has to own
     the registers its instructions use directly (reg1 ↦ v, ...). *)

From Stdlib Require Import
     Strings.String
     ZArith.ZArith.
From Katamaran Require Import
     Notations
     Sep.Hoare
     MinimalCaps.Logic
     MinimalCaps.Machine
     MinimalCaps.Sig.

Set Implicit Arguments.
Import ctx.notations.
Import ctx.resolution.
Import env.notations.
Open Scope string_scope.
Open Scope ctx_scope.
Open Scope Z_scope.

Module MinCapsBlockVerifSpec.
  Import MinCapsSignature.
  Import MinCapsProgramLogic.
  Import MinCapsContractNotations.

  Section ContractDefKit.
    Import ContractNotations.

    Local Notation "a '↦ₘ' v" :=
      (asn.chunk (chunk_user ptsto [a; v])) (at level 70).

    Definition contract_environment : SepContractEnv :=
      fun Δ τ f => None.

    Definition sep_contract_rM : SepContractFunX rM :=
      {{ term_var "address" ↦ₘ term_var "v" }}
        fn rM ["address" :: ty.addr] ty.memval
      {{ "rM_result",
         term_var "rM_result" = term_var "v" ∗
         term_var "address" ↦ₘ term_var "v" }}
      with ["v" :: ty.memval].

    Definition sep_contract_wM : SepContractFunX wM :=
      {{ term_var "address" ↦ₘ term_var "v" }}
        fn wM ["address" :: ty.addr; "new_value" :: ty.memval] ty.unit
      {{ "wM_result",
         term_var "wM_result" = term_val ty.unit tt ∗
         term_var "address" ↦ₘ term_var "new_value" }}
      with ["v" :: ty.memval].

    (* Decoding is not used: the block verifier executes instructions that are
       given, rather than fetching and decoding them. Decoding can fail,
       which this specification does not allow ([fail_rule_pre := false]),
       so its precondition is false: a block that decodes doesn't verify. *)
    Definition sep_contract_dI : SepContractFunX dI :=
      {{ ⊥ }} fn dI ["code" :: ty.int] ty.instr {{ "_", ⊤ }}.

    Definition contract_environment_foreign : SepContractEnvEx :=
      fun Δ τ f =>
        match f with
        | rM => sep_contract_rM
        | wM => sep_contract_wM
        | dI => sep_contract_dI
        end.

    Lemma linted_contract_environment_foreign :
      forall Δ τ (f : FunX Δ τ),
        Linted (contract_environment_foreign f).
    Proof. intros ? ? []; try constructor. Qed.

    Definition lemma_open_gprs : SepLemma open_gprs :=
      {{ ⊤ }} lem open_gprs [] {{ ⊤ }}.
    Definition lemma_close_gprs : SepLemma close_gprs :=
      {{ ⊤ }} lem close_gprs [] {{ ⊤ }}.
    Definition lemma_safe_move_cursor : SepLemma safe_move_cursor :=
      {{ ⊤ }} lem safe_move_cursor ["c'" :: ty.cap; "c" :: ty.cap] {{ ⊤ }}.
    Definition lemma_safe_sub_perm : SepLemma safe_sub_perm :=
      {{ ⊤ }} lem safe_sub_perm ["c'" :: ty.cap; "c" :: ty.cap] {{ ⊤ }}.
    Definition lemma_safe_within_range : SepLemma safe_within_range :=
      {{ ⊤ }} lem safe_within_range ["c'" :: ty.cap; "c" :: ty.cap] {{ ⊤ }}.
    Definition lemma_int_safe : SepLemma int_safe :=
      {{ ⊤ }} lem int_safe ["i" :: ty.int] {{ ⊤ }}.
    Definition lemma_correctPC_subperm_R : SepLemma correctPC_subperm_R :=
      {{ ⊤ }} lem correctPC_subperm_R ["c" :: ty.cap] {{ ⊤ }}.
    Definition lemma_subperm_not_E : SepLemma subperm_not_E :=
      {{ ⊤ }} lem subperm_not_E ["p" :: ty.perm; "p'" :: ty.perm] {{ ⊤ }}.
    Definition lemma_safe_to_execute : SepLemma safe_to_execute :=
      {{ ⊤ }} lem safe_to_execute ["c" :: ty.cap] {{ ⊤ }}.

    Definition lemma_environment : LemmaEnv :=
      fun Δ l =>
        match l with
        | open_gprs           => lemma_open_gprs
        | close_gprs          => lemma_close_gprs
        | safe_move_cursor    => lemma_safe_move_cursor
        | safe_sub_perm       => lemma_safe_sub_perm
        | safe_within_range   => lemma_safe_within_range
        | int_safe            => lemma_int_safe
        | correctPC_subperm_R => lemma_correctPC_subperm_R
        | subperm_not_E       => lemma_subperm_not_E
        | safe_to_execute     => lemma_safe_to_execute
        end.

  End ContractDefKit.

  (* Not an instance, to avoid clashing with the universal contract
     specification; the block verifier is given it explicitly. A failure
     ([fail], or a failing [assert]) in a block is a verification error. *)
  Definition mincaps_blockverif_specification : Specification :=
    {| CEnv   := contract_environment;
       CEnvEx := contract_environment_foreign;
       LEnv   := lemma_environment;
       fail_rule_pre := false;
    |}.

End MinCapsBlockVerifSpec.
