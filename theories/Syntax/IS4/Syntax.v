From Stdlib Require Import Arith.PeanoNat Lists.List.
Import ListNotations.

(** Box and diamond are independent constructors. Atoms are natural numbers. *)
Inductive formula : Type :=
| Atom : nat -> formula
| Bot : formula
| And : formula -> formula -> formula
| Or : formula -> formula -> formula
| Imp : formula -> formula -> formula
| Box : formula -> formula
| Diamond : formula -> formula.

(** CK notation for formulas. With both logics imported, use [%formula]
    for IK4 and [%is4formula] for IS4. A formula-typed argument selects
    the scope bound to its type. *)
Declare Scope is4_formula_scope.
Delimit Scope is4_formula_scope with is4formula.
Bind Scope is4_formula_scope with formula.

Notation "# p" := (Atom p) (at level 1) : is4_formula_scope.
Notation "⊥" := Bot : is4_formula_scope.
Infix "∧" := And (at level 80, right associativity) : is4_formula_scope.
Infix "∨" := Or (at level 85, right associativity) : is4_formula_scope.
Notation "A → B" := (Imp A B)
  (at level 99, B at level 200, right associativity) : is4_formula_scope.
Notation "□ A" := (Box A) (at level 75, right associativity) : is4_formula_scope.
Notation "◊ A" := (Diamond A) (at level 42, right associativity) : is4_formula_scope.
Notation "◇ A" := (Diamond A) (at level 42, right associativity, only parsing) : is4_formula_scope.

Global Open Scope is4_formula_scope.

Definition Neg (A : formula) : formula := A → ⊥.
Definition Top : formula := ⊥ → ⊥.

Notation "⊤" := Top : is4_formula_scope.
(** Separate the parsing rule from both printing rules so importing this
    module again preserves all three interpretations. *)
Notation "¬ A" := (Imp A Bot)
  (at level 75, right associativity, only parsing) : is4_formula_scope.
Notation "¬ A" := (Imp A Bot)
  (at level 75, right associativity, only printing) : is4_formula_scope.
Notation "¬ A" := (Neg A)
  (at level 75, right associativity, only printing) : is4_formula_scope.

Definition formula_eq_dec (A B : formula) : {A = B} + {A <> B}.
Proof. decide equality; apply Nat.eq_dec. Defined.

(** This list retains subformula occurrences, including repetitions. *)
Fixpoint subformulas (A : formula) : list formula :=
  A :: match A with
       | # _ | ⊥ => []
       | B ∧ C | B ∨ C | B → C => subformulas B ++ subformulas C
       | □ B | ◊ B => subformulas B
       end.

Definition subformula (A B : formula) : Prop := In A (subformulas B).

Lemma subformula_refl : forall A, subformula A A.
Proof. destruct A; unfold subformula; simpl; auto. Qed.

Lemma subformula_trans : forall A B C,
  subformula A B -> subformula B C -> subformula A C.
Proof.
  unfold subformula.
  intros A B C. revert A B.
  induction C; intros A B HAB HBC; simpl in HBC |- *;
    destruct HBC as [HBC | HBC]; try (subst B; exact HAB).
  - contradiction.
  - contradiction.
  - apply in_app_iff in HBC. right. apply in_app_iff.
    destruct HBC; [left; eapply IHC1 | right; eapply IHC2]; eauto.
  - apply in_app_iff in HBC. right. apply in_app_iff.
    destruct HBC; [left; eapply IHC1 | right; eapply IHC2]; eauto.
  - apply in_app_iff in HBC. right. apply in_app_iff.
    destruct HBC; [left; eapply IHC1 | right; eapply IHC2]; eauto.
  - right. eapply IHC; eauto.
  - right. eapply IHC; eauto.
Qed.

Definition subformula_dec (A B : formula) :
  {subformula A B} + {~ subformula A B} :=
  in_dec formula_eq_dec A (subformulas B).

(** A duplicate-free, computable finite vocabulary for later proof search. *)
Definition vocabulary (A : formula) : list formula :=
  nodup formula_eq_dec (subformulas A).

Lemma vocabulary_spec : forall A B,
  In B (vocabulary A) <-> subformula B A.
Proof. intros A B. unfold vocabulary, subformula. apply nodup_In. Qed.

Lemma vocabulary_nodup : forall A, NoDup (vocabulary A).
Proof. intro A. apply NoDup_nodup. Qed.

Definition subformula_closed (Phi : list formula) : Prop :=
  forall A B, In A Phi -> subformula B A -> In B Phi.

Lemma vocabulary_closed : forall A, subformula_closed (vocabulary A).
Proof.
  intros A B C HB HC. apply vocabulary_spec in HB.
  apply vocabulary_spec. eapply subformula_trans; eauto.
Qed.

Lemma vocabulary_contains : forall A, In A (vocabulary A).
Proof. intro A. apply vocabulary_spec, subformula_refl. Qed.
