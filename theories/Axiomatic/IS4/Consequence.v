From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Export IS4.Axiomatic.Axiomatic.

(** Auxiliary syntactic derivability from temporary assumptions.  Closed
    Hilbert theorems may be used under assumptions, but necessitation is
    never applied to an open derivation.  The deduction theorem and the
    empty-context equivalence turn these proofs back into Hilbert theorems. *)
Inductive consequence (Gamma : formula -> Prop) : formula -> Prop :=
| c_assume : forall A, Gamma A -> consequence Gamma A
| c_theorem : forall A, hilbert A -> consequence Gamma A
| c_mp : forall A B,
    consequence Gamma (Imp A B) -> consequence Gamma A -> consequence Gamma B.

Definition add_assumption (Gamma : formula -> Prop) (A : formula) : formula -> Prop :=
  fun X => Gamma X \/ X = A.

Lemma consequence_monotone : forall Gamma Delta A,
  (forall B, Gamma B -> Delta B) -> consequence Gamma A -> consequence Delta A.
Proof.
  intros Gamma Delta A Hinc H. induction H;
    eauto using c_assume, c_theorem, c_mp.
Qed.

Theorem consequence_deduction : forall Gamma A B,
  consequence (fun X => Gamma X \/ X = A) B -> consequence Gamma (Imp A B).
Proof.
  intros Gamma A B H. induction H.
  - destruct H as [HB | ->].
    + eapply c_mp; [apply c_theorem, h_axiom, ax_k |now apply c_assume].
    + apply c_theorem, h_identity.
  - eapply c_mp; [apply c_theorem, h_axiom, ax_k |now apply c_theorem].
  - eapply c_mp; [|exact IHconsequence2].
    eapply c_mp; [apply c_theorem, h_axiom, ax_s |exact IHconsequence1].
Qed.

Lemma consequence_empty : forall A,
  consequence (fun _ => False) A <-> hilbert A.
Proof.
  intro A. split; [intro H; induction H; [contradiction |assumption |eauto using h_mp]
    |apply c_theorem].
Qed.

Lemma c_and_intro : forall Gamma A B,
  consequence Gamma A -> consequence Gamma B -> consequence Gamma (And A B).
Proof.
  intros Gamma A B HA HB. eapply c_mp; [|exact HB].
  eapply c_mp; [apply c_theorem, h_axiom, ax_and_intro |exact HA].
Qed.

Lemma c_and_left : forall Gamma A B,
  consequence Gamma (And A B) -> consequence Gamma A.
Proof. intros. eapply c_mp; [apply c_theorem, h_axiom, ax_and_left |eassumption]. Qed.

Lemma c_and_right : forall Gamma A B,
  consequence Gamma (And A B) -> consequence Gamma B.
Proof. intros. eapply c_mp; [apply c_theorem, h_axiom, ax_and_right |eassumption]. Qed.

Lemma c_or_left : forall Gamma A B,
  consequence Gamma A -> consequence Gamma (Or A B).
Proof. intros. eapply c_mp; [apply c_theorem, h_axiom, ax_or_left |eassumption]. Qed.

Lemma c_or_right : forall Gamma A B,
  consequence Gamma B -> consequence Gamma (Or A B).
Proof. intros. eapply c_mp; [apply c_theorem, h_axiom, ax_or_right |eassumption]. Qed.

Lemma c_or_elim : forall Gamma A B C,
  consequence Gamma (Or A B) -> consequence (add_assumption Gamma A) C ->
  consequence (add_assumption Gamma B) C -> consequence Gamma C.
Proof.
  intros Gamma A B C HD HA HB. eapply c_mp; [|exact HD].
  eapply c_mp; [|exact (consequence_deduction Gamma B C HB)].
  eapply c_mp; [apply c_theorem, h_axiom, ax_or_elim
    |exact (consequence_deduction Gamma A C HA)].
Qed.

Lemma c_ex_falso : forall Gamma A,
  consequence Gamma Bot -> consequence Gamma A.
Proof. intros. eapply c_mp; [apply c_theorem, h_axiom, ax_bot |eassumption]. Qed.
