From Stdlib Require Import Lists.List.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Axiomatic.Consequence.
Import ListNotations.

(** Finite conjunctions used by the nested-sequent formula interpretation. *)
Fixpoint conj (xs : list formula) : formula :=
  match xs with [] => Top | A::ys => And A (conj ys) end.
Lemma c_top : forall Gamma, consequence Gamma Top.
Proof. intro Gamma. apply c_theorem, h_identity. Qed.

Lemma c_conj_intro : forall Gamma xs,
  Forall (consequence Gamma) xs -> consequence Gamma (conj xs).
Proof.
  intros Gamma xs H. induction H; simpl; [apply c_top|now apply c_and_intro].
Qed.

Lemma c_conj_member : forall Gamma xs A,
  In A xs -> consequence Gamma (conj xs) -> consequence Gamma A.
Proof.
  intros Gamma xs. induction xs as [|B xs IH]; intros A HA HC; [contradiction|].
  simpl in HC. destruct HA as [->|HA].
  - now apply c_and_left in HC.
  - apply IH; [exact HA|now apply c_and_right in HC].
Qed.

Lemma hilbert_conj_member : forall xs A,
  In A xs -> hilbert (Imp (conj xs) A).
Proof.
  intros xs A H. apply consequence_empty, consequence_deduction.
  eapply c_conj_member; [exact H|apply c_assume; now right].
Qed.
