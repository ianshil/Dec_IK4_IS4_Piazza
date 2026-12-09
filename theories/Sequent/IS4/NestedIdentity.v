From Stdlib Require Import Lists.List Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus.
Import ListNotations.

(** Introduction lemmas for proofs of the existing calculus. *)
Lemma provable_initial : forall r C,
  raw_rule r C [] -> full C -> provable C.
Proof.
  intros r C Hr HC. exists 0. constructor. eapply d_initial.
  eapply rule_of_raw; eassumption.
Qed.

Lemma provable_unary : forall r C P,
  raw_rule r C [P] -> full C -> provable P -> provable C.
Proof.
  intros r C P Hr HC [h [d]]. exists (S h). constructor.
  eapply d_unary; [eapply rule_of_raw; eassumption |exact d].
Qed.

Lemma provable_binary : forall r C P Q,
  raw_rule r C [P; Q] -> full C -> provable P -> provable Q -> provable C.
Proof.
  intros r C P Q Hr HC [h [d]] [k [e]]. exists (S (Nat.max h k)). constructor.
  eapply d_binary; [eapply rule_of_raw; eassumption |exact d |exact e].
Qed.

Lemma provable_full : forall C, provable C -> full C.
Proof. intros C [h [d]]. exact (derivation_full C h d). Qed.

Lemma provable_display : forall C D, display C D -> provable C -> provable D.
Proof. intros C D H. now apply (proj1 (provable_change_display C D H)). Qed.

Lemma display_input_member : forall c Gamma o ts A,
  In A Gamma -> display (fill c (Node (A :: Gamma) o ts)) (fill c (Node Gamma o ts)).
Proof.
  intros c Gamma o ts A HA. apply display_inside, display_inputs.
  intro B. simpl. intuition congruence.
Qed.

Lemma full_output_change : forall c Gamma Delta ts A B,
  full (fill c (Node Gamma (Some A) ts)) ->
  full (fill c (Node Delta (Some B) ts)).
Proof.
  intros c Gamma Delta ts A B HC.
  eapply full_replace with (s := Node Gamma (Some A) ts); [reflexivity |exact HC].
Qed.

(** General identity expansion: atom-only initial sequents suffice for
    every formula, at every depth, with arbitrary side inputs and children.
    This is Lemma 4.1 of Lyon's direct cut-admissibility argument,
    specialised to the set-based IS4 calculus. *)
Theorem nested_identity : forall A c Gamma ts,
  In A Gamma -> full (fill c (Node Gamma (Some A) ts)) ->
  provable (fill c (Node Gamma (Some A) ts)).
Proof.
  induction A; intros c Gamma ts HA HC.
  - exists 0. constructor. eapply d_initial. now apply rule_id_member.
  - eapply provable_display; [apply display_input_member; exact HA |].
    eapply provable_initial; [apply r_bot |].
    eapply full_output_change; eassumption.
  - eapply provable_display; [apply display_input_member; exact HA |].
    eapply provable_unary; [apply r_and_input | |].
    + eapply full_output_change; eassumption.
    + eapply provable_binary; [apply r_and_output | | |].
      * eapply full_output_change; eassumption.
      * apply IHA1; [now left |eapply full_output_change; eassumption].
      * apply IHA2; [right; now left |eapply full_output_change; eassumption].
  - eapply provable_display; [apply display_input_member; exact HA |].
    eapply provable_binary; [apply r_or_input | | |].
    + eapply full_output_change; eassumption.
    + eapply provable_unary; [apply r_or_output_left | |].
      * eapply full_output_change; eassumption.
      * apply IHA1; [now left |eapply full_output_change; eassumption].
    + eapply provable_unary; [apply r_or_output_right | |].
      * eapply full_output_change; eassumption.
      * apply IHA2; [now left |eapply full_output_change; eassumption].
  - eapply provable_unary; [apply r_imp_output |exact HC |].
    eapply provable_display with
      (C := fill c (Node (Imp A1 A2 :: A1 :: Gamma) (Some A2) ts)).
    + apply display_input_member. right. exact HA.
    + eapply provable_binary; [apply r_imp_input | | |].
      * eapply full_output_change; eassumption.
      * apply IHA1; [right; now left |].
        unfold full. rewrite outputs_erased_context. simpl.
        now rewrite outputs_erased_children.
      * apply IHA2; [now left |eapply full_output_change; eassumption].
  - eapply provable_unary; [apply r_box_output |exact HC |].
    eapply provable_unary with (r := PropBox).
    + exact (r_prop_box c (Under Gamma None [] Hole ts) (formula_sequent A) A
        ltac:(apply reflexive_context_all) HA).
    + eapply full_replace; [|exact HC]. simpl. lia.
    + rewrite <- fill_compose.
      change (provable (fill (compose c (Under Gamma None [] Hole ts))
        (Node [A] (Some A) []))).
      apply IHA; [now left |].
      rewrite fill_compose. eapply full_replace; [|exact HC]. simpl. lia.
  - eapply provable_display; [apply display_input_member; exact HA |].
    eapply provable_unary; [apply r_diamond_input | |].
    + eapply full_output_change; eassumption.
    + eapply provable_unary with (r := PropDiamond).
      * exact (r_prop_diamond c (Under Gamma None [] Hole ts) (input_leaf [A]) A
          ltac:(apply reflexive_context_all) ltac:(
            unfold full in HC; unfold output_free;
            rewrite (outputs_fill c (Node Gamma (Some (Diamond A)) ts)) in HC;
            rewrite (outputs_fill c (fill (Under Gamma None [] Hole ts) (input_leaf [A])));
            simpl in *; lia)).
      * eapply full_replace; [|exact HC]. reflexivity.
      * rewrite <- fill_compose.
        change (provable (fill (compose c (Under Gamma None [] Hole ts))
          (Node [A] (Some A) []))).
        apply IHA; [now left |].
        rewrite fill_compose. eapply full_replace; [|exact HC]. simpl. lia.
Qed.

Corollary implication_identity : forall A, theorem (Imp A A).
Proof.
  intro A. eapply provable_unary; [exact (r_imp_output Hole [] [] A A) |reflexivity |].
  apply (nested_identity A Hole [A] []); [now left |reflexivity].
Qed.
