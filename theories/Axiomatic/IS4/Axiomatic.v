From IS4 Require Import Foundations.Syntax.
Export (notations) Syntax.

(** The intuitionistic normal modal axiomatization of IS4.  Necessitation
    applies only to theorems, never to open assumptions. *)
Inductive is4_axiom : formula -> Prop :=
| ax_k : forall A B, is4_axiom (A → B → A)
| ax_s : forall A B C,
    is4_axiom ((A → B → C) → (A → B) → A → C)
| ax_and_intro : forall A B, is4_axiom (A → B → A ∧ B)
| ax_and_left : forall A B, is4_axiom (A ∧ B → A)
| ax_and_right : forall A B, is4_axiom (A ∧ B → B)
| ax_or_left : forall A B, is4_axiom (A → A ∨ B)
| ax_or_right : forall A B, is4_axiom (B → A ∨ B)
| ax_or_elim : forall A B C,
    is4_axiom ((A → C) → (B → C) → A ∨ B → C)
| ax_bot : forall A, is4_axiom (⊥ → A)
| ax_box_k : forall A B,
    is4_axiom (□ (A → B) → □ A → □ B)
| ax_diamond_k : forall A B,
    is4_axiom (□ (A → B) → ◊ A → ◊ B)
| ax_diamond_or : forall A B,
    is4_axiom (◊ (A ∨ B) → ◊ A ∨ ◊ B)
| ax_diamond_bot : is4_axiom (◊ ⊥ → ⊥)
| ax_fischer_servi : forall A B,
    is4_axiom ((◊ A → □ B) → □ (A → B))
| ax_box_four : forall A, is4_axiom (□ A → □ □ A)
| ax_diamond_four : forall A, is4_axiom (◊ ◊ A → ◊ A)
| ax_box_t : forall A, is4_axiom (□ A → A)
| ax_diamond_t : forall A, is4_axiom (A → ◊ A).

Inductive hilbert : formula -> Prop :=
| h_axiom : forall A, is4_axiom A -> hilbert A
| h_mp : forall A B, hilbert (A → B) -> hilbert A -> hilbert B
| h_nec : forall A, hilbert A -> hilbert (□ A).

Lemma h_identity : forall A, hilbert (A → A).
Proof.
  intro A. eapply h_mp.
  - eapply h_mp; [apply h_axiom, (ax_s A (A → A) A) |apply h_axiom, ax_k].
  - apply h_axiom, ax_k.
Qed.
