From Stdlib Require Import Lists.List Bool.Bool.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus IS4.Nested.Subformula IS4.Decidability.FiniteBases IS4.Decidability.Saturation
  IS4.Decidability.SaturationCompleteness.
Import ListNotations.

Lemma saturated_basis_full : forall Phi, Forall full (saturated_basis Phi).
Proof.
  intro Phi. eapply Forall_impl; [|apply saturated_basis_valid].
  intros C [HF _]. exact HF.
Qed.

(** This is the exact fixed-point characterization, for every sequent in
    the working vocabulary, irrespective of its chosen display. *)
Theorem saturated_basis_correct : forall Phi C,
  subformula_closed Phi -> tree_within Phi C ->
  (basis_covers (saturated_basis Phi) C <-> provable C).
Proof.
  intros Phi C HC HW. apply (stable_basis_provable_spec Phi); auto using
    saturated_basis_full, saturated_basis_stable, saturated_basis_provable.
Qed.

Corollary saturated_basis_least : forall Phi K,
  subformula_closed Phi -> saturation_closed Phi K ->
  basis_included (saturated_basis Phi) K.
Proof.
  intros Phi K HC HK C [D [HD HE]]. eapply basis_covers_upward; [|exact HE].
  apply (closed_provable_complete Phi K HC HK D).
  - pose proof (saturated_basis_valid Phi) as HV.
    exact (proj2 (proj1 (Forall_forall _ _) HV D HD)).
  - exact (proj1 (Forall_forall _ _) (saturated_basis_provable Phi) D HD).
Qed.

Definition saturation_provableb (Phi : list formula) (C : tree) : bool :=
  basis_coversb (saturated_basis Phi) C.

Theorem saturation_provableb_spec : forall Phi C,
  subformula_closed Phi -> tree_within Phi C ->
  (saturation_provableb Phi C = true <-> provable C).
Proof.
  intros Phi C HC HW. unfold saturation_provableb.
  rewrite basis_coversb_spec. now apply saturated_basis_correct.
Qed.

Definition saturation_provable_dec Phi C
    (HC : subformula_closed Phi) (HW : tree_within Phi C) :
    {provable C} + {~ provable C}.
Proof.
  destruct (saturation_provableb Phi C) eqn:H.
  - left. now apply (proj1 (saturation_provableb_spec Phi C HC HW)).
  - right. intro HP. apply (proj2 (saturation_provableb_spec Phi C HC HW)) in HP.
    congruence.
Defined.

Definition sequent_provableb (C : tree) : bool :=
  saturation_provableb (sequent_vocabulary C) C.

Theorem sequent_provableb_spec : forall C,
  sequent_provableb C = true <-> provable C.
Proof.
  intro C. apply saturation_provableb_spec;
    auto using sequent_vocabulary_closed, tree_within_sequent_vocabulary.
Qed.

Definition sequent_provable_dec (C : tree) : {provable C} + {~ provable C} :=
  saturation_provable_dec (sequent_vocabulary C) C
    (sequent_vocabulary_closed C) (tree_within_sequent_vocabulary C).

Lemma formula_sequent_within : forall Phi A,
  In A Phi -> tree_within Phi (formula_sequent A).
Proof.
  intros Phi A HA. apply tree_within_node. split; [constructor|].
  split; [exact HA|constructor].
Qed.

Definition is4_theoremb (A : formula) : bool :=
  saturation_provableb (vocabulary A) (formula_sequent A).

Theorem is4_theoremb_spec : forall A, is4_theoremb A = true <-> theorem A.
Proof.
  intro A. apply saturation_provableb_spec; [apply vocabulary_closed|].
  apply formula_sequent_within, vocabulary_contains.
Qed.

Definition is4_theorem_dec (A : formula) : {theorem A} + {~ theorem A} :=
  saturation_provable_dec (vocabulary A) (formula_sequent A)
    (vocabulary_closed A) (formula_sequent_within _ _ (vocabulary_contains A)).

Print Assumptions saturated_basis_correct.
Print Assumptions sequent_provable_dec.
Print Assumptions is4_theorem_dec.
