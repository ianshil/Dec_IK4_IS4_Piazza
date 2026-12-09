From IK4V2 Require Import Foundations.Syntax.
From IK4V2 Require Import IS4.Axiomatic IS4.Translation.

(** Propositional congruence inside the IS4 Hilbert calculus. *)
Lemma s4_and_mono : forall A A' B B',
  is4_hilbert (A → A') -> is4_hilbert (B → B') ->
  is4_hilbert (A ∧ B → A' ∧ B').
Proof.
  intros A A' B B' HA HB. apply s4_deduction, s4c_and_intro.
  - eapply s4c_mp; [apply s4c_theorem; exact HA |].
    eapply s4c_and_left. apply s4c_assume. reflexivity.
  - eapply s4c_mp; [apply s4c_theorem; exact HB |].
    eapply s4c_and_right. apply s4c_assume. reflexivity.
Qed.

Lemma s4_or_mono : forall A A' B B',
  is4_hilbert (A → A') -> is4_hilbert (B → B') ->
  is4_hilbert (A ∨ B → A' ∨ B').
Proof.
  intros A A' B B' HA HB. apply s4_deduction.
  eapply s4c_or_elim; [apply s4c_assume; reflexivity | |].
  - apply s4c_or_left. eapply s4c_mp;
      [apply s4c_theorem; exact HA |apply s4c_assume; now right].
  - apply s4c_or_right. eapply s4c_mp;
      [apply s4c_theorem; exact HB |apply s4c_assume; now right].
Qed.

Lemma s4_imp_mono : forall A A' B B',
  is4_hilbert (A' → A) -> is4_hilbert (B → B') ->
  is4_hilbert ((A → B) → A' → B').
Proof.
  intros A A' B B' HA HB. apply s4_deduction, s4_consequence_deduction.
  eapply s4c_mp; [apply s4c_theorem; exact HB |].
  eapply s4c_mp; [apply s4c_assume; left; reflexivity |].
  eapply s4c_mp;
    [apply s4c_theorem; exact HA |apply s4c_assume; now right].
Qed.

Lemma s4_box_translation_identity : forall A B,
  is4_hilbert (A → B) -> is4_hilbert (B → A) ->
  is4_hilbert (□ A → reflexive_box B) /\
  is4_hilbert (reflexive_box B → □ A).
Proof.
  intros A B HAB HBA. unfold reflexive_box. split.
  - apply s4_deduction, s4c_and_intro.
    + eapply s4c_mp; [apply s4c_theorem, s4_axiom, is4_ax_t_box |].
      eapply s4c_mp; [apply s4c_theorem, s4_box_mono; exact HAB |].
      apply s4c_assume. reflexivity.
    + eapply s4c_mp; [apply s4c_theorem, s4_box_mono; exact HAB |].
      apply s4c_assume. reflexivity.
  - eapply s4_imp_trans;
      [apply ik4_is4, h_axiom, ax_and_right |now apply s4_box_mono].
Qed.

Lemma s4_diamond_translation_identity : forall A B,
  is4_hilbert (A → B) -> is4_hilbert (B → A) ->
  is4_hilbert (◊ A → reflexive_diamond B) /\
  is4_hilbert (reflexive_diamond B → ◊ A).
Proof.
  intros A B HAB HBA. unfold reflexive_diamond. split.
  - eapply s4_imp_trans;
      [apply s4_diamond_mono; exact HAB |apply ik4_is4, h_axiom, ax_or_right].
  - apply s4_deduction.
    eapply s4c_or_elim; [apply s4c_assume; reflexivity | |].
    + eapply s4c_mp; [apply s4c_theorem, s4_axiom, is4_ax_t_diamond |].
      eapply s4c_mp;
        [apply s4c_theorem; exact HBA |apply s4c_assume; now right].
    + eapply s4c_mp;
        [apply s4c_theorem, s4_diamond_mono; exact HBA
        |apply s4c_assume; now right].
Qed.

(** Every formula is equivalent to its reflexivity translation in IS4.
    This proof uses only the two Hilbert calculi; no semantic completeness
    theorem or classical metatheoretic assumption is needed. *)
Theorem is4_translation_equivalence : forall A,
  is4_hilbert (A → reflexive_translation A) /\
  is4_hilbert (reflexive_translation A → A).
Proof.
  induction A as [p | |A [HA HA'] B [HB HB']
    |A [HA HA'] B [HB HB'] |A [HA HA'] B [HB HB']
    |A [HA HA'] |A [HA HA']]; cbn [reflexive_translation].
  - split; apply s4_identity.
  - split; apply s4_identity.
  - split; now apply s4_and_mono.
  - split; now apply s4_or_mono.
  - split; now apply s4_imp_mono.
  - now apply s4_box_translation_identity.
  - now apply s4_diamond_translation_identity.
Qed.

Corollary is4_translation_reflection : forall A,
  hilbert (reflexive_translation A) -> is4_hilbert A.
Proof.
  intros A H. eapply s4_mp;
    [exact (proj2 (is4_translation_equivalence A)) |now apply ik4_is4].
Qed.
