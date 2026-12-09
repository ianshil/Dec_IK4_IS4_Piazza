From IK4V2 Require Import Foundations.Syntax.
From IK4V2 Require Import IK4.Axiomatic.Axiomatic.
From IK4V2 Require Import IS4.Translation IS4.Axiomatic IS4.TranslatedModalAxioms IS4.TranslationIdentity.

(** Each IK4 axiom remains derivable after translating its modalities. *)
Theorem translated_ik4_axiom : forall A,
  ik4_axiom A -> hilbert (reflexive_translation A).
Proof.
  intros A H. destruct H; simpl;
    try (apply h_axiom; constructor).
  - apply translated_box_k.
  - apply translated_diamond_k.
  - apply translated_diamond_or.
  - apply translated_diamond_bot.
  - apply translated_fischer_servi.
  - apply translated_box_four.
  - apply translated_diamond_four.
Qed.

(** The two added T schemes translate to propositional tautologies. *)
Theorem translated_is4_axiom : forall A,
  is4_axiom A -> hilbert (reflexive_translation A).
Proof.
  intros A H. destruct H.
  - now apply translated_ik4_axiom.
  - simpl. apply h_axiom, ax_and_left.
  - simpl. apply h_axiom, ax_or_left.
Qed.

Lemma translated_necessitation : forall A,
  hilbert (reflexive_translation A) ->
  hilbert (reflexive_translation (□ A)).
Proof.
  intros A H. simpl. unfold reflexive_box.
  eapply h_mp; [|apply h_nec; exact H].
  eapply h_mp; [apply h_axiom, ax_and_intro|exact H].
Qed.

(** The forward embedding is induction on the axiomatic derivation.
    Necessitation is used only on the translated theorem. *)
Theorem is4_derivation_translation : forall A,
  is4_hilbert A -> hilbert (reflexive_translation A).
Proof.
  intros A H. induction H.
  - now apply translated_is4_axiom.
  - simpl in IHis4_hilbert1. eapply h_mp; eassumption.
  - now apply translated_necessitation.
Qed.

Theorem is4_derivation_reflection : forall A,
  hilbert (reflexive_translation A) -> is4_hilbert A.
Proof.
  intros A H. eapply s4_mp.
  - exact (proj2 (is4_translation_equivalence A)).
  - now apply ik4_is4.
Qed.

Theorem is4_ik4_embedding : forall A,
  is4_hilbert A <-> hilbert (reflexive_translation A).
Proof.
  intro A. split; [apply is4_derivation_translation|apply is4_derivation_reflection].
Qed.

Corollary is4_unprovable_iff_translation_unprovable : forall A,
  ~ is4_hilbert A <-> ~ hilbert (reflexive_translation A).
Proof. intro A. rewrite is4_ik4_embedding. tauto. Qed.

Print Assumptions translated_is4_axiom.
Print Assumptions is4_derivation_translation.
Print Assumptions is4_derivation_reflection.
Print Assumptions is4_ik4_embedding.
