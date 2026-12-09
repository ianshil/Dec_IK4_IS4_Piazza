From IK4V2 Require Import Foundations.Syntax.
From IK4V2 Require Export IK4.Axiomatic.Consequence.

(** IS4 is IK4 with the two reflexivity schemes.  The schemes below are
    constructors of the object logic, not additional assumptions of Rocq. *)
Inductive is4_axiom : formula -> Prop :=
| is4_ax_ik4 : forall A, ik4_axiom A -> is4_axiom A
| is4_ax_t_box : forall A, is4_axiom (□ A → A)
| is4_ax_t_diamond : forall A, is4_axiom (A → ◊ A).

Inductive is4_hilbert : formula -> Prop :=
| s4_axiom : forall A, is4_axiom A -> is4_hilbert A
| s4_mp : forall A B,
    is4_hilbert (A → B) -> is4_hilbert A -> is4_hilbert B
| s4_nec : forall A, is4_hilbert A -> is4_hilbert (□ A).

Theorem ik4_is4 : forall A, hilbert A -> is4_hilbert A.
Proof.
  intros A H. induction H;
    eauto using s4_axiom, is4_ax_ik4, s4_mp, s4_nec.
Qed.

(** Open assumptions support modus ponens, while necessitation is restricted
    to closed theorems.  This is the usual local deduction relation. *)
Inductive s4_consequence (Gamma : formula -> Prop) : formula -> Prop :=
| s4c_assume : forall A, Gamma A -> s4_consequence Gamma A
| s4c_theorem : forall A, is4_hilbert A -> s4_consequence Gamma A
| s4c_mp : forall A B,
    s4_consequence Gamma (A → B) -> s4_consequence Gamma A ->
    s4_consequence Gamma B.

Lemma s4_identity : forall A, is4_hilbert (A → A).
Proof. intros. apply ik4_is4, h_identity. Qed.

Lemma s4_consequence_monotone : forall Gamma Delta A,
  (forall B, Gamma B -> Delta B) ->
  s4_consequence Gamma A -> s4_consequence Delta A.
Proof.
  intros Gamma Delta A Hinc H. induction H;
    eauto using s4c_assume, s4c_theorem, s4c_mp.
Qed.

Theorem s4_consequence_deduction : forall Gamma A B,
  s4_consequence (add_assumption Gamma A) B ->
  s4_consequence Gamma (A → B).
Proof.
  intros Gamma A B H. induction H.
  - destruct H as [HB | ->].
    + eapply s4c_mp;
        [apply s4c_theorem, ik4_is4, h_axiom, ax_k |now apply s4c_assume].
    + apply s4c_theorem, s4_identity.
  - eapply s4c_mp;
      [apply s4c_theorem, ik4_is4, h_axiom, ax_k |now apply s4c_theorem].
  - eapply s4c_mp; [|exact IHs4_consequence2].
    eapply s4c_mp;
      [apply s4c_theorem, ik4_is4, h_axiom, ax_s |exact IHs4_consequence1].
Qed.

Lemma s4_consequence_empty : forall A,
  s4_consequence (fun _ => False) A <-> is4_hilbert A.
Proof.
  intro A. split.
  - intro H. induction H;
      [contradiction |assumption |eauto using s4_mp].
  - apply s4c_theorem.
Qed.

Lemma s4_deduction : forall A B,
  s4_consequence (fun X => X = A) B -> is4_hilbert (A → B).
Proof.
  intros A B H. apply s4_consequence_empty, s4_consequence_deduction.
  eapply s4_consequence_monotone; [|exact H]. intros X HX. now right.
Qed.

Lemma s4c_and_intro : forall Gamma A B,
  s4_consequence Gamma A -> s4_consequence Gamma B ->
  s4_consequence Gamma (A ∧ B).
Proof.
  intros Gamma A B HA HB. eapply s4c_mp; [|exact HB].
  eapply s4c_mp;
    [apply s4c_theorem, ik4_is4, h_axiom, ax_and_intro |exact HA].
Qed.

Lemma s4c_and_left : forall Gamma A B,
  s4_consequence Gamma (A ∧ B) -> s4_consequence Gamma A.
Proof.
  intros. eapply s4c_mp;
    [apply s4c_theorem, ik4_is4, h_axiom, ax_and_left |eassumption].
Qed.

Lemma s4c_and_right : forall Gamma A B,
  s4_consequence Gamma (A ∧ B) -> s4_consequence Gamma B.
Proof.
  intros. eapply s4c_mp;
    [apply s4c_theorem, ik4_is4, h_axiom, ax_and_right |eassumption].
Qed.

Lemma s4c_or_left : forall Gamma A B,
  s4_consequence Gamma A -> s4_consequence Gamma (A ∨ B).
Proof.
  intros. eapply s4c_mp;
    [apply s4c_theorem, ik4_is4, h_axiom, ax_or_left |eassumption].
Qed.

Lemma s4c_or_right : forall Gamma A B,
  s4_consequence Gamma B -> s4_consequence Gamma (A ∨ B).
Proof.
  intros. eapply s4c_mp;
    [apply s4c_theorem, ik4_is4, h_axiom, ax_or_right |eassumption].
Qed.

Lemma s4c_or_elim : forall Gamma A B C,
  s4_consequence Gamma (A ∨ B) ->
  s4_consequence (add_assumption Gamma A) C ->
  s4_consequence (add_assumption Gamma B) C -> s4_consequence Gamma C.
Proof.
  intros Gamma A B C HD HA HB. eapply s4c_mp; [|exact HD].
  eapply s4c_mp; [|exact (s4_consequence_deduction Gamma B C HB)].
  eapply s4c_mp;
    [apply s4c_theorem, ik4_is4, h_axiom, ax_or_elim
    |exact (s4_consequence_deduction Gamma A C HA)].
Qed.

Lemma s4_imp_trans : forall A B C,
  is4_hilbert (A → B) -> is4_hilbert (B → C) ->
  is4_hilbert (A → C).
Proof.
  intros A B C HAB HBC. apply s4_deduction.
  eapply s4c_mp; [apply s4c_theorem; exact HBC |].
  eapply s4c_mp; [apply s4c_theorem; exact HAB |].
  apply s4c_assume. reflexivity.
Qed.

Lemma s4_box_mono : forall A B,
  is4_hilbert (A → B) -> is4_hilbert (□ A → □ B).
Proof.
  intros A B H. eapply s4_mp;
    [apply ik4_is4, h_axiom, ax_box_k |now apply s4_nec].
Qed.

Lemma s4_diamond_mono : forall A B,
  is4_hilbert (A → B) -> is4_hilbert (◊ A → ◊ B).
Proof.
  intros A B H. eapply s4_mp;
    [apply ik4_is4, h_axiom, ax_diamond_k |now apply s4_nec].
Qed.
