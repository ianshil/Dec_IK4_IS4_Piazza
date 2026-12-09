From PiazzaIS4 Require Import Foundations.Syntax.

(** The intuitionistic normal modal axiomatization of IS4.  Necessitation
    applies only to theorems, never to open assumptions. *)
Inductive is4_axiom : formula -> Prop :=
| ax_k : forall A B, is4_axiom (Imp A (Imp B A))
| ax_s : forall A B C,
    is4_axiom (Imp (Imp A (Imp B C)) (Imp (Imp A B) (Imp A C)))
| ax_and_intro : forall A B, is4_axiom (Imp A (Imp B (And A B)))
| ax_and_left : forall A B, is4_axiom (Imp (And A B) A)
| ax_and_right : forall A B, is4_axiom (Imp (And A B) B)
| ax_or_left : forall A B, is4_axiom (Imp A (Or A B))
| ax_or_right : forall A B, is4_axiom (Imp B (Or A B))
| ax_or_elim : forall A B C,
    is4_axiom (Imp (Imp A C) (Imp (Imp B C) (Imp (Or A B) C)))
| ax_bot : forall A, is4_axiom (Imp Bot A)
| ax_box_k : forall A B,
    is4_axiom (Imp (Box (Imp A B)) (Imp (Box A) (Box B)))
| ax_diamond_k : forall A B,
    is4_axiom (Imp (Box (Imp A B)) (Imp (Diamond A) (Diamond B)))
| ax_diamond_or : forall A B,
    is4_axiom (Imp (Diamond (Or A B)) (Or (Diamond A) (Diamond B)))
| ax_diamond_bot : is4_axiom (Imp (Diamond Bot) Bot)
| ax_fischer_servi : forall A B,
    is4_axiom (Imp (Imp (Diamond A) (Box B)) (Box (Imp A B)))
| ax_box_four : forall A, is4_axiom (Imp (Box A) (Box (Box A)))
| ax_diamond_four : forall A, is4_axiom (Imp (Diamond (Diamond A)) (Diamond A))
| ax_box_t : forall A, is4_axiom (Imp (Box A) A)
| ax_diamond_t : forall A, is4_axiom (Imp A (Diamond A)).

Inductive hilbert : formula -> Prop :=
| h_axiom : forall A, is4_axiom A -> hilbert A
| h_mp : forall A B, hilbert (Imp A B) -> hilbert A -> hilbert B
| h_nec : forall A, hilbert A -> hilbert (Box A).

Lemma h_identity : forall A, hilbert (Imp A A).
Proof.
  intro A. eapply h_mp.
  - eapply h_mp; [apply h_axiom, (ax_s A (Imp A A) A) |apply h_axiom, ax_k].
  - apply h_axiom, ax_k.
Qed.
