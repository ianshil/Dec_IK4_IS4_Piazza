From Stdlib Require Import Lists.List Sorting.Permutation.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus.
Import ListNotations.

(** The intermediate multiset presentation in Piazza's completeness proof.
    The logical templates are shared with [Calculus.raw_rule], but changes
    of input presentation here permit exchange ONLY, not contraction. *)
Inductive multiset_display : tree -> tree -> Prop :=
| md_refl : forall t, multiset_display t t
| md_sym : forall s t, multiset_display s t -> multiset_display t s
| md_trans : forall s t u,
    multiset_display s t -> multiset_display t u -> multiset_display s u
| md_inputs : forall Gamma Delta o ts,
    Permutation Gamma Delta ->
    multiset_display (Node Gamma o ts) (Node Delta o ts)
| md_children : forall Gamma o ts us,
    Permutation ts us ->
    multiset_display (Node Gamma o ts) (Node Gamma o us)
| md_inside : forall c s t,
    multiset_display s t -> multiset_display (fill c s) (fill c t).

Lemma multiset_display_to_set : forall s t, multiset_display s t -> display s t.
Proof.
  intros s t H. induction H; eauto using display_refl, display_sym,
    display_trans, display_children, display_inside.
  apply display_inputs. intro A. split; intro HA.
  - eapply Permutation_in; eauto.
  - eapply Permutation_in; [apply Permutation_sym; exact H | exact HA].
Qed.

Inductive multiset_rule : rule_name -> tree -> list tree -> Prop :=
| mr_display : forall r C Ps C0 Ps0,
    raw_rule r C0 Ps0 ->
    multiset_display C0 C -> Forall2 multiset_display Ps0 Ps ->
    full C -> Forall full Ps -> multiset_rule r C Ps.

Lemma multiset_rule_of_raw : forall r C Ps,
  raw_rule r C Ps -> full C -> multiset_rule r C Ps.
Proof.
  intros r C Ps H HC. eapply mr_display; eauto using md_refl, raw_rule_full.
  clear H HC r C. induction Ps; constructor; auto using md_refl.
Qed.

Lemma multiset_rule_to_set : forall r C Ps,
  multiset_rule r C Ps -> rule r C Ps.
Proof.
  intros r C Ps H. destruct H as [r C Ps C0 Ps0 Hr HC HP HF HFs].
  eapply rule_display; eauto using multiset_display_to_set.
  clear Hr HC HF HFs. induction HP; constructor; auto using multiset_display_to_set.
Qed.

Inductive multiset_derivation : tree -> nat -> Type :=
| md_initial : forall r C, multiset_rule r C [] -> multiset_derivation C 0
| md_unary : forall r C P h,
    multiset_rule r C [P] -> multiset_derivation P h ->
    multiset_derivation C (S h)
| md_binary : forall r C P Q h k,
    multiset_rule r C [P; Q] ->
    multiset_derivation P h -> multiset_derivation Q k ->
    multiset_derivation C (S (Nat.max h k)).

(** This is a proof-certificate transformation, not just a Prop-level
    implication. It introduces no cuts and preserves the exact height. *)
Theorem multiset_derivation_to_set : forall C h,
  multiset_derivation C h -> derivation C h.
Proof.
  intros C h d. induction d.
  - eapply d_initial; eauto using multiset_rule_to_set.
  - eapply d_unary; eauto using multiset_rule_to_set.
  - eapply d_binary; eauto using multiset_rule_to_set.
Defined.

(** [flatten_inputs] is S-flat in Piazza's repetitions lemma. In particular
    it maps the child list, and never applies [nodup] to that list. *)
Fixpoint flatten_inputs (t : tree) : tree :=
  match t with
  | Node Gamma o ts =>
      Node (nodup formula_eq_dec Gamma) o (map flatten_inputs ts)
  end.

Lemma display_childwise : forall ts us,
  Forall2 display ts us -> forall Gamma o before,
  display (Node Gamma o (before ++ ts)) (Node Gamma o (before ++ us)).
Proof.
  intros ts us H. induction H; intros Gamma o before.
  - apply display_refl.
  - eapply display_trans with (t := Node Gamma o (before ++ y :: l)).
    + change (display (fill (Under Gamma o before Hole l) x)
        (fill (Under Gamma o before Hole l) y)).
      now apply display_inside.
    + specialize (IHForall2 Gamma o (before ++ [y])).
      now rewrite <- !app_assoc in IHForall2.
Qed.

Theorem flatten_inputs_display : forall t, display t (flatten_inputs t).
Proof.
  fix IH 1. intros [Gamma o ts]. simpl.
  eapply display_trans with (t := Node (nodup formula_eq_dec Gamma) o ts).
  - apply display_inputs. intro A. symmetry. apply nodup_In.
  - change (display (Node (nodup formula_eq_dec Gamma) o ([] ++ ts))
      (Node (nodup formula_eq_dec Gamma) o ([] ++ map flatten_inputs ts))).
    apply display_childwise. induction ts; simpl; constructor; auto.
Qed.

Corollary flatten_inputs_outputs : forall t, outputs (flatten_inputs t) = outputs t.
Proof. intro t. symmetry. apply display_outputs, flatten_inputs_display. Qed.

Corollary flatten_inputs_nodes : forall t, nodes (flatten_inputs t) = nodes t.
Proof. intro t. symmetry. apply display_nodes, flatten_inputs_display. Qed.

Theorem flatten_multiset_rule : forall r C Ps,
  multiset_rule r C Ps -> rule r (flatten_inputs C) (map flatten_inputs Ps).
Proof.
  intros r C Ps H. apply multiset_rule_to_set in H.
  destruct H as [r C Ps C0 Ps0 Hr HC HP HF HFs].
  eapply rule_display with (C0 := C0) (Ps0 := Ps0); [exact Hr | | | |].
  - eapply display_trans; [exact HC |apply flatten_inputs_display].
  - clear Hr HC HF HFs. induction HP; simpl; constructor; auto.
    eapply display_trans; [exact H |apply flatten_inputs_display].
  - unfold full in *. now rewrite flatten_inputs_outputs.
  - clear Hr HC HP HF. induction HFs; simpl; constructor; auto.
    unfold full in *. now rewrite flatten_inputs_outputs.
Qed.

Theorem flatten_multiset_derivation : forall C h,
  multiset_derivation C h -> derivation (flatten_inputs C) h.
Proof.
  intros C h d. induction d.
  - eapply d_initial. exact (flatten_multiset_rule r C [] m).
  - eapply d_unary; [exact (flatten_multiset_rule r C [P] m) |exact IHd].
  - eapply d_binary; [exact (flatten_multiset_rule r C [P; Q] m) |exact IHd1 |exact IHd2].
Defined.

(** Local converse of Piazza's repetitions lemma. It is deliberately NOT
    a claim that arbitrary set proofs have height-preserving multiset lifts.
    Erasure recovers an inference modulo the set presentation equivalence. *)
Theorem set_rule_has_multiset_instance : forall r C Ps,
  rule r C Ps -> exists C0 Ps0,
    multiset_rule r C0 Ps0 /\
    display (flatten_inputs C0) C /\
    Forall2 display (map flatten_inputs Ps0) Ps.
Proof.
  intros r C Ps H. destruct H as [r C Ps C0 Ps0 Hr HC HP HF HFs].
  exists C0, Ps0. split.
  - apply multiset_rule_of_raw; [exact Hr |].
    apply (proj2 (display_full C0 C HC)). exact HF.
  - split.
    + eapply display_trans; [apply display_sym, flatten_inputs_display |exact HC].
    + clear Hr HC HF HFs. induction HP; simpl; constructor; auto.
      eapply display_trans; [apply display_sym, flatten_inputs_display |exact H].
Qed.

Definition multiset_provable (C : tree) : Prop :=
  exists h, inhabited (multiset_derivation C h).

Corollary multiset_formula_to_set : forall A,
  multiset_provable (formula_sequent A) -> theorem A.
Proof.
  intros A [h [d]]. exists h. constructor.
  exact (flatten_multiset_derivation (formula_sequent A) h d).
Qed.
