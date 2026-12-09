From Stdlib Require Import Lists.List Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Subformula IS4.Kruskal.FiniteKruskalLabels IS4.Decidability.Enumeration.BoundedTrees
  IS4.Decidability.Enumeration.RuleNormalization IS4.Decidability.Enumeration.ContextEnumeration.
Import ListNotations.

Definition contexts_at_most (Phi : list formula) (n : nat) : list context :=
  flat_map tree_contexts (trees_at_most Phi n).

Lemma normalized_empty_leaf : forall Phi,
  normalized_tree Phi (input_leaf []) = input_leaf [].
Proof.
  intro Phi. cbn [normalized_tree input_leaf].
  unfold normalize_inputs. f_equal. induction Phi; simpl; auto.
Qed.

Lemma normalized_context_size : forall Phi c,
  context_size (normalized_context Phi c) = context_size c.
Proof.
  intros Phi c. unfold context_size.
  rewrite <- (normalized_empty_leaf Phi) at 1. rewrite <- normalized_context_fill.
  apply normalized_tree_nodes.
Qed.

Theorem contexts_at_most_complete : forall Phi n c,
  context_within Phi c -> context_size c <= n ->
  In (normalized_context Phi c) (contexts_at_most Phi n).
Proof.
  intros Phi n c HW HN. unfold contexts_at_most. apply in_flat_map.
  exists (normalized_tree Phi (fill c (input_leaf []))). split.
  - apply trees_at_most_complete; [|exact HN].
    apply tree_within_fill. split; [exact HW|].
    apply tree_within_node. repeat split; constructor.
  - rewrite normalized_context_fill. apply tree_contexts_complete.
Qed.

Theorem contexts_at_most_sound : forall Phi n c,
  In c (contexts_at_most Phi n) ->
  context_within Phi c /\ context_size c <= n.
Proof.
  intros Phi n c HC. apply in_flat_map in HC as [t [HT HC]].
  destruct (trees_at_most_sound Phi n t HT) as [HW HN].
  destruct (tree_contexts_bounded Phi t c HW HC). split; [assumption|lia].
Qed.

Print Assumptions contexts_at_most_complete.
