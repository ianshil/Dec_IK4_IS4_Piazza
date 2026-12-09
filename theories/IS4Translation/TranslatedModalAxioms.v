From IK4V2 Require Import Foundations.Syntax.
From IK4V2 Require Import IK4.Axiomatic.Consequence IK4.Axiomatic.ModalConsequence.
From IK4V2 Require Import IS4.Translation.

(** The reflexive modalities satisfy every IK4 modal axiom already in
    IK4. These are purely axiomatic derivations; necessitation is applied
    only to theorems, never to an open assumption. *)

Local Ltac context_formula :=
  apply c_assume; unfold add_assumption; tauto.

Lemma c_reflexive_box_k : forall Gamma A B,
  consequence Gamma (reflexive_box (A → B)) ->
  consequence Gamma (reflexive_box A) ->
  consequence Gamma (reflexive_box B).
Proof.
  intros Gamma A B HAB HA. unfold reflexive_box in *.
  apply c_and_intro.
  - eapply c_mp; [eapply c_and_left; exact HAB|eapply c_and_left; exact HA].
  - eapply c_mp; [|eapply c_and_right; exact HA].
    eapply c_mp; [apply c_theorem, h_axiom, ax_box_k|].
    eapply c_and_right; exact HAB.
Qed.

Theorem translated_box_k : forall A B,
  hilbert (reflexive_box (A → B) →
    reflexive_box A → reflexive_box B).
Proof.
  intros A B. apply consequence_empty, consequence_deduction,
    consequence_deduction.
  eapply c_reflexive_box_k; context_formula.
Qed.

Lemma c_reflexive_diamond_k : forall Gamma A B,
  consequence Gamma (reflexive_box (A → B)) ->
  consequence Gamma (reflexive_diamond A) ->
  consequence Gamma (reflexive_diamond B).
Proof.
  intros Gamma A B HAB HA. unfold reflexive_box, reflexive_diamond in *.
  eapply c_or_elim; [exact HA| |].
  - apply c_or_left. eapply c_mp.
    + eapply c_and_left. eapply consequence_monotone; [|exact HAB].
      intros X HX. now left.
    + context_formula.
  - apply c_or_right. eapply c_diamond_mp.
    + eapply c_and_right. eapply consequence_monotone; [|exact HAB].
      intros X HX. now left.
    + context_formula.
Qed.

Theorem translated_diamond_k : forall A B,
  hilbert (reflexive_box (A → B) →
    reflexive_diamond A → reflexive_diamond B).
Proof.
  intros A B. apply consequence_empty, consequence_deduction,
    consequence_deduction.
  eapply c_reflexive_diamond_k; context_formula.
Qed.

Theorem translated_diamond_or : forall A B,
  hilbert (reflexive_diamond (A ∨ B) →
    reflexive_diamond A ∨ reflexive_diamond B).
Proof.
  intros A B. unfold reflexive_diamond.
  apply consequence_empty, consequence_deduction.
  eapply c_or_elim with (A := A ∨ B) (B := ◊ (A ∨ B)).
  - context_formula.
  - eapply c_or_elim with (A := A) (B := B).
    + context_formula.
    + apply c_or_left, c_or_left. context_formula.
    + apply c_or_right, c_or_left. context_formula.
  - eapply c_or_elim with (A := ◊ A) (B := ◊ B).
    + eapply c_mp; [apply c_theorem, h_axiom, ax_diamond_or|].
      context_formula.
    + apply c_or_left, c_or_right. context_formula.
    + apply c_or_right, c_or_right. context_formula.
Qed.

Theorem translated_diamond_bot :
  hilbert (reflexive_diamond ⊥ → ⊥).
Proof.
  unfold reflexive_diamond. apply consequence_empty, consequence_deduction.
  eapply c_or_elim with (A := ⊥) (B := ◊ ⊥).
  - context_formula.
  - context_formula.
  - eapply c_mp; [apply c_theorem, h_axiom, ax_diamond_bot|].
    context_formula.
Qed.

Theorem translated_fischer_servi : forall A B,
  hilbert ((reflexive_diamond A → reflexive_box B) →
    reflexive_box (A → B)).
Proof.
  intros A B. unfold reflexive_diamond, reflexive_box.
  apply consequence_empty, consequence_deduction, c_and_intro.
  - apply consequence_deduction.
    eapply c_and_left with (B := □ B). eapply c_mp.
    + context_formula.
    + apply c_or_left. context_formula.
  - apply c_fischer_servi, consequence_deduction.
    eapply c_and_right with (A := B). eapply c_mp.
    + context_formula.
    + apply c_or_right. context_formula.
Qed.

Lemma c_box_and_intro : forall Gamma A B,
  consequence Gamma (□ A) -> consequence Gamma (□ B) ->
  consequence Gamma (□ (A ∧ B)).
Proof.
  intros Gamma A B HA HB. eapply c_mp; [|exact HB].
  eapply c_mp; [apply c_theorem, h_axiom, ax_box_k|].
  eapply c_box_monotone; [apply h_axiom, ax_and_intro|exact HA].
Qed.

Theorem translated_box_four : forall A,
  hilbert (reflexive_box A → reflexive_box (reflexive_box A)).
Proof.
  intro A. unfold reflexive_box.
  apply consequence_empty, consequence_deduction, c_and_intro.
  - context_formula.
  - apply c_box_and_intro.
    + eapply c_and_right with (A := A). context_formula.
    + eapply c_mp; [apply c_theorem, h_axiom, ax_box_four|].
      eapply c_and_right with (A := A). context_formula.
Qed.

Theorem translated_diamond_four : forall A,
  hilbert (reflexive_diamond (reflexive_diamond A) →
    reflexive_diamond A).
Proof.
  intro A. unfold reflexive_diamond.
  apply consequence_empty, consequence_deduction.
  eapply c_or_elim with (A := A ∨ ◊ A)
    (B := ◊ (A ∨ ◊ A)).
  - context_formula.
  - context_formula.
  - eapply c_or_elim with (A := ◊ A) (B := ◊ ◊ A).
    + eapply c_mp; [apply c_theorem, h_axiom, ax_diamond_or|].
      context_formula.
    + apply c_or_right. context_formula.
    + apply c_or_right. eapply c_mp;
        [apply c_theorem, h_axiom, ax_diamond_four|].
      context_formula.
Qed.

Print Assumptions translated_box_k.
Print Assumptions translated_diamond_k.
Print Assumptions translated_diamond_or.
Print Assumptions translated_diamond_bot.
Print Assumptions translated_fischer_servi.
Print Assumptions translated_box_four.
Print Assumptions translated_diamond_four.
