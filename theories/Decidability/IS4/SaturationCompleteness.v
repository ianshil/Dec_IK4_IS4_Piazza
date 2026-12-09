From Stdlib Require Import Lists.List.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus IS4.Nested.Subformula IS4.Embedding.Embedding IS4.Decidability.FiniteBases
  IS4.Decidability.PredecessorBases IS4.Decidability.PredecessorSoundness IS4.Decidability.SaturationStep.
Import ListNotations.

(** Closure under rules refers to each ordered premise independently. In
    particular, nullary instances satisfy its premise condition vacuously. *)
Definition saturation_closed (Phi : list formula) (K : list tree) : Prop :=
  forall C, predecessor Phi K C -> basis_covers K C.

Theorem saturation_step_closed : forall Phi K,
  subformula_closed Phi ->
  (forall C, basis_covers (saturation_step Phi K) C -> basis_covers K C) ->
  saturation_closed Phi K.
Proof.
  intros Phi K HC HS C HP. apply HS, saturation_step_predecessors.
  now apply predecessor_basis_complete.
Qed.

Theorem saturation_closed_step : forall Phi K,
  saturation_closed Phi K ->
  forall C, basis_covers (saturation_step Phi K) C -> basis_covers K C.
Proof.
  intros Phi K HS C HE. apply saturation_step_covers in HE as [HE|HE]; auto.
  destruct HE as [D [HD HDC]]. eapply basis_covers_upward; [|exact HDC].
  apply HS. now apply predecessor_basis_members_sound.
Qed.

Theorem saturation_stableb_closed : forall Phi K,
  subformula_closed Phi -> Forall full K ->
  (saturation_stableb Phi K = true <-> saturation_closed Phi K).
Proof.
  intros Phi K HC HK. rewrite (saturation_stableb_spec Phi K HK). split.
  - now apply saturation_step_closed.
  - apply saturation_closed_step.
Qed.

(** This implication uses only rule closure, not provability of the members
    of K. Subformula preservation keeps the induction in the same vocabulary. *)
Theorem closed_derivation_complete : forall Phi K,
  subformula_closed Phi -> saturation_closed Phi K ->
  forall C h, derivation C h -> tree_within Phi C -> basis_covers K C.
Proof.
  intros Phi K HC HS C h d. induction d; intro HW.
  - apply HS. exists r. split; [exact HW|].
    exists []. split; [exact r0|constructor].
  - apply HS. exists r. split; [exact HW|].
    exists [P]. split; [exact r0|]. constructor; [|constructor].
    apply IHd. pose proof (rule_subformula _ _ _ r0 Phi HC HW) as HP.
    now inversion HP.
  - apply HS. exists r. split; [exact HW|].
    exists [P; Q]. split; [exact r0|].
    pose proof (rule_subformula _ _ _ r0 Phi HC HW) as HP.
    inversion HP as [|? ? HWP HQ]; subst.
    inversion HQ as [|? ? HWQ Hnil]; subst.
    constructor; [now apply IHd1|]. constructor; [now apply IHd2|constructor].
Qed.

Theorem closed_provable_complete : forall Phi K,
  subformula_closed Phi -> saturation_closed Phi K ->
  forall C, tree_within Phi C -> provable C -> basis_covers K C.
Proof.
  intros Phi K HC HS C HW [h [d]].
  eapply closed_derivation_complete; eassumption.
Qed.

Theorem stable_derivation_complete : forall Phi K,
  subformula_closed Phi ->
  (forall C, basis_covers (saturation_step Phi K) C -> basis_covers K C) ->
  forall C h, tree_within Phi C -> derivation C h -> basis_covers K C.
Proof.
  intros Phi K HC HS C h HW HD.
  eapply closed_derivation_complete; eauto using saturation_step_closed.
Qed.

Theorem stable_provable_complete : forall Phi K,
  subformula_closed Phi -> Forall full K ->
  saturation_stableb Phi K = true ->
  forall C, tree_within Phi C -> provable C -> basis_covers K C.
Proof.
  intros Phi K HC HK HS C HW HP. eapply closed_provable_complete; eauto.
  now apply (proj1 (saturation_stableb_closed Phi K HC HK)).
Qed.

Theorem stable_basis_provable_spec : forall Phi K,
  subformula_closed Phi -> Forall full K -> Forall provable K ->
  saturation_stableb Phi K = true ->
  forall C, tree_within Phi C -> (basis_covers K C <-> provable C).
Proof.
  intros Phi K HC HK HP HS C HW. split.
  - now apply basis_covers_provable.
  - now apply (stable_provable_complete Phi K HC HK HS C HW).
Qed.

Print Assumptions saturation_stableb_closed.
Print Assumptions closed_derivation_complete.
Print Assumptions closed_provable_complete.
Print Assumptions stable_derivation_complete.
Print Assumptions stable_provable_complete.
Print Assumptions stable_basis_provable_spec.
