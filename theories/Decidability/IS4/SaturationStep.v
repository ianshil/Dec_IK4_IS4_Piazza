From Stdlib Require Import Lists.List Bool.Bool.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus IS4.Nested.Subformula IS4.Decidability.FiniteBases
  IS4.Decidability.PredecessorBases IS4.Decidability.PredecessorSoundness.
Import ListNotations.

(** A saturation step retains the represented upward closure and adds every
    rule predecessor. Minimisation changes only its finite representation. *)
Definition saturation_step (Phi : list formula) (K : list tree) : list tree :=
  minimize_basis (K ++ predecessor_basis Phi K).

Definition saturation_stableb (Phi : list formula) (K : list tree) : bool :=
  basis_includedb (saturation_step Phi K) K.

Lemma basis_covers_app : forall K L C,
  basis_covers (K ++ L) C <-> basis_covers K C \/ basis_covers L C.
Proof.
  intros K L C. unfold basis_covers. split.
  - intros [B [HB HE]]. apply in_app_iff in HB as [HB|HB];
      [left|right]; exists B; auto.
  - intros [[B [HB HE]]|[B [HB HE]]]; exists B;
      split; [apply in_or_app; auto|exact HE|apply in_or_app; auto|exact HE].
Qed.

Theorem saturation_step_covers : forall Phi K C,
  basis_covers (saturation_step Phi K) C <->
  basis_covers K C \/ basis_covers (predecessor_basis Phi K) C.
Proof.
  intros Phi K C. unfold saturation_step.
  rewrite minimize_basis_covers. apply basis_covers_app.
Qed.

Theorem saturation_step_inflationary : forall Phi K,
  basis_included K (saturation_step Phi K).
Proof.
  intros Phi K C HC. apply saturation_step_covers. now left.
Qed.

Theorem saturation_step_predecessors : forall Phi K C,
  basis_covers (predecessor_basis Phi K) C ->
  basis_covers (saturation_step Phi K) C.
Proof. intros Phi K C HC. apply saturation_step_covers. now right. Qed.

Theorem saturation_step_full : forall Phi K,
  Forall full K -> Forall full (saturation_step Phi K).
Proof.
  intros Phi K HK. apply minimize_basis_full. apply Forall_app. split; auto.
  eapply Forall_impl; [|apply predecessor_basis_full_within].
  intros C [HF _]. exact HF.
Qed.

Theorem saturation_step_within : forall Phi K,
  Forall (tree_within Phi) K ->
  Forall (tree_within Phi) (saturation_step Phi K).
Proof.
  intros Phi K HK. apply minimize_basis_within. apply Forall_app. split; auto.
  eapply Forall_impl; [|apply predecessor_basis_full_within].
  intros C [_ HW]. exact HW.
Qed.

Theorem saturation_step_full_within : forall Phi K,
  Forall (fun C => full C /\ tree_within Phi C) K ->
  Forall (fun C => full C /\ tree_within Phi C) (saturation_step Phi K).
Proof.
  intros Phi K HK. apply minimize_basis_Forall. apply Forall_app.
  split; [exact HK|apply predecessor_basis_full_within].
Qed.

Theorem saturation_step_provable : forall Phi K,
  Forall provable K -> Forall provable (saturation_step Phi K).
Proof.
  intros Phi K HK. apply minimize_basis_Forall. apply Forall_app.
  split; [exact HK|now apply predecessor_basis_provable].
Qed.

Theorem saturation_step_antichain : forall Phi K,
  basis_antichain (saturation_step Phi K).
Proof. intros. apply minimize_basis_antichain. Qed.

Theorem saturation_stableb_spec : forall Phi K,
  Forall full K ->
  (saturation_stableb Phi K = true <->
   forall C, basis_covers (saturation_step Phi K) C -> basis_covers K C).
Proof.
  intros Phi K HK. apply basis_includedb_spec.
  now apply saturation_step_full.
Qed.

Theorem saturation_step_fixed : forall Phi K,
  Forall full K -> saturation_stableb Phi K = true ->
  basis_equivalent (saturation_step Phi K) K.
Proof.
  intros Phi K HK HS C. split.
  - now apply (proj1 (saturation_stableb_spec Phi K HK) HS).
  - apply saturation_step_inflationary.
Qed.

Theorem saturation_step_monotone : forall Phi K L,
  subformula_closed Phi -> basis_included K L ->
  basis_included (saturation_step Phi K) (saturation_step Phi L).
Proof.
  intros Phi K L HC HKL C H. apply saturation_step_covers in H as [H|H];
    apply saturation_step_covers.
  - left. now apply HKL.
  - right. eapply predecessor_basis_monotone; eassumption.
Qed.

Print Assumptions saturation_step_covers.
Print Assumptions saturation_step_full_within.
Print Assumptions saturation_step_provable.
Print Assumptions saturation_stableb_spec.
Print Assumptions saturation_step_fixed.
Print Assumptions saturation_step_monotone.
