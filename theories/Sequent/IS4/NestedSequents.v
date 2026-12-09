From Stdlib Require Import Lists.List Sorting.Permutation Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
Import ListNotations.
Scheme All for list.

(** Finite concrete presentations. Lists of inputs denote sets; lists of
    children denote unordered families WITH multiplicity. [display] below
    identifies precisely the permitted changes of presentation.
    Only trees satisfying [full] can be conclusions of derivations. *)
Inductive tree : Type :=
| Node : list formula -> option formula -> list tree -> tree.

Definition output_weight (o : option formula) : nat :=
  match o with None => 0 | Some _ => 1 end.

Fixpoint outputs (t : tree) : nat :=
  match t with
  | Node _ o ts => output_weight o +
      fold_right (fun t n => outputs t + n) 0 ts
  end.

Definition output_free (t : tree) : Prop := outputs t = 0.
Definition full (t : tree) : Prop := outputs t = 1.

Definition input_leaf (Gamma : list formula) := Node Gamma None [].
Definition formula_sequent (A : formula) := Node [] (Some A) [].

(** A one-hole context is a zipper. Each [Under] crosses exactly one modal
    edge. Other siblings and formulas at all ancestors are retained. *)
Inductive context : Type :=
| Hole : context
| Under : list formula -> option formula -> list tree -> context ->
    list tree -> context.

Fixpoint fill (c : context) (t : tree) : tree :=
  match c with
  | Hole => t
  | Under Gamma o before inner after =>
      Node Gamma o (before ++ fill inner t :: after)
  end.

Definition strict_context (c : context) : Prop := c <> Hole.

(** IS4 propagation accepts the empty path as well as proper descent.
    The strict predicate above remains unchanged for geometric embeddings. *)
Definition reflexive_context (c : context) : Prop := c = Hole \/ strict_context c.
Lemma reflexive_context_all : forall c, reflexive_context c.
Proof. intros [|G o before c after]; [now left |right; discriminate]. Qed.


Fixpoint context_depth (c : context) : nat :=
  match c with Hole => 0 | Under _ _ _ inner _ => S (context_depth inner) end.

Lemma strict_context_depth : forall c,
  strict_context c <-> 0 < context_depth c.
Proof. destruct c; unfold strict_context; simpl; split; intros; congruence || lia. Qed.

Fixpoint compose (outer inner : context) : context :=
  match outer with
  | Hole => inner
  | Under Gamma o before c after =>
      Under Gamma o before (compose c inner) after
  end.

Lemma fill_compose : forall outer inner t,
  fill (compose outer inner) t = fill outer (fill inner t).
Proof. induction outer; intros; simpl; [reflexivity | now rewrite IHouter]. Qed.

Definition add_input (A : formula) (t : tree) : tree :=
  match t with Node Gamma o ts => Node (A :: Gamma) o ts end.

Definition root_has (A : formula) (t : tree) : Prop :=
  match t with Node Gamma _ _ => In A Gamma end.

Definition put_output (A : formula) (t : tree) : tree :=
  match t with Node Gamma _ ts => Node Gamma (Some A) ts end.

Fixpoint erase (t : tree) : tree :=
  match t with Node Gamma _ ts => Node Gamma None (map erase ts) end.

Fixpoint erase_context (c : context) : context :=
  match c with
  | Hole => Hole
  | Under Gamma _ before inner after =>
      Under Gamma None (map erase before) (erase_context inner) (map erase after)
  end.

Lemma erase_fill : forall c t,
  erase (fill c t) = fill (erase_context c) (erase t).
Proof.
  induction c; intros t; simpl; [reflexivity |].
  rewrite map_app. simpl. now rewrite IHc.
Qed.

Lemma erase_output_free : forall t, output_free (erase t).
Proof.
  unfold output_free. fix IH 1. intros [Gamma o ts]. simpl.
  induction ts as [|t ts IHts]; simpl; [reflexivity |].
  now rewrite IH, IHts.
Qed.

Lemma fold_plus : forall (f : tree -> nat) ts n,
  fold_right (fun t k => f t + k) n ts =
  fold_right (fun t k => f t + k) 0 ts + n.
Proof. intros f ts. induction ts; intros n; simpl; [lia | rewrite IHts; lia]. Qed.

Lemma outputs_fill : forall c t,
  outputs (fill c t) = outputs (fill c (input_leaf [])) + outputs t.
Proof.
  induction c as [|Gamma o before c IH after]; intros t; simpl; [lia |].
  rewrite !fold_right_app. simpl.
  rewrite (fold_plus outputs before (outputs (fill c t) + fold_right (fun t n => outputs t + n) 0 after)).
  rewrite (fold_plus outputs before (outputs (fill c (input_leaf [])) + fold_right (fun t n => outputs t + n) 0 after)).
  rewrite IH. lia.
Qed.

Lemma outputs_add_input : forall A t, outputs (add_input A t) = outputs t.
Proof. intros A [Gamma o ts]. reflexivity. Qed.

Lemma outputs_put_output : forall A t,
  output_free t -> outputs (put_output A t) = 1.
Proof.
  intros A [Gamma o ts] H. unfold output_free in H. simpl in *.
  destruct o; simpl in *; lia.
Qed.

(** Extensional finite-set equality, without functional extensionality or
    quotient axioms. Duplicating a sibling is deliberately not a display move. *)
Definition same_inputs (Gamma Delta : list formula) : Prop :=
  forall A, In A Gamma <-> In A Delta.

Inductive display : tree -> tree -> Prop :=
| display_refl : forall t, display t t
| display_sym : forall s t, display s t -> display t s
| display_trans : forall s t u, display s t -> display t u -> display s u
| display_inputs : forall Gamma Delta o ts,
    same_inputs Gamma Delta -> display (Node Gamma o ts) (Node Delta o ts)
| display_children : forall Gamma o ts us,
    Permutation ts us -> display (Node Gamma o ts) (Node Gamma o us)
| display_inside : forall c s t, display s t -> display (fill c s) (fill c t).

Lemma permutation_outputs : forall ts us,
  Permutation ts us ->
  fold_right (fun t n => outputs t + n) 0 ts =
  fold_right (fun t n => outputs t + n) 0 us.
Proof. intros ts us H. induction H; simpl; lia. Qed.

Theorem display_outputs : forall s t, display s t -> outputs s = outputs t.
Proof.
  intros s t H. induction H; try congruence.
  - reflexivity.
  - simpl. now rewrite (permutation_outputs _ _ H).
  - rewrite (outputs_fill c s), (outputs_fill c t). lia.
Qed.

Corollary display_full : forall s t, display s t -> (full s <-> full t).
Proof. intros s t H. unfold full. now rewrite (display_outputs _ _ H). Qed.

Corollary display_output_free : forall s t,
  display s t -> (output_free s <-> output_free t).
Proof. intros s t H. unfold output_free. now rewrite (display_outputs _ _ H). Qed.

(** Count nodes to check that display equivalence cannot contract siblings. *)
Fixpoint nodes (t : tree) : nat :=
  match t with Node _ _ ts => S (fold_right (fun t n => nodes t + n) 0 ts) end.

Lemma nodes_fill : forall c s t,
  nodes (fill c s) + nodes t = nodes (fill c t) + nodes s.
Proof.
  induction c as [|Gamma o before c IH after]; intros s t; simpl; [lia |].
  rewrite !fold_right_app. simpl.
  rewrite (fold_plus nodes before (nodes (fill c s) + fold_right (fun t n => nodes t + n) 0 after)).
  rewrite (fold_plus nodes before (nodes (fill c t) + fold_right (fun t n => nodes t + n) 0 after)).
  specialize (IH s t). lia.
Qed.

Lemma permutation_nodes : forall ts us,
  Permutation ts us ->
  fold_right (fun t n => nodes t + n) 0 ts =
  fold_right (fun t n => nodes t + n) 0 us.
Proof. intros ts us H. induction H; simpl; lia. Qed.

Theorem display_nodes : forall s t, display s t -> nodes s = nodes t.
Proof.
  intros s t H. induction H; try congruence.
  - reflexivity.
  - simpl. now rewrite (permutation_nodes _ _ H).
  - pose proof (nodes_fill c s t). lia.
Qed.

Lemma nodes_positive : forall t, 0 < nodes t.
Proof. intros [Gamma o ts]. simpl. lia. Qed.

Lemma context_depth_nodes : forall c t,
  context_depth c + nodes t <= nodes (fill c t).
Proof.
  induction c as [|Gamma o before c IH after]; intros t; simpl; [lia |].
  rewrite fold_right_app. simpl.
  rewrite (fold_plus nodes before (nodes (fill c t) +
    fold_right (fun t n => nodes t + n) 0 after)).
  specialize (IH t). lia.
Qed.

Lemma strict_context_nodes : forall c t,
  strict_context c -> 2 <= nodes (fill c t).
Proof.
  intros c t H. apply strict_context_depth in H.
  pose proof (context_depth_nodes c t). pose proof (nodes_positive t). lia.
Qed.

Lemma nodes_put_output : forall A t, nodes (put_output A t) = nodes t.
Proof. intros A [Gamma o ts]. reflexivity. Qed.
