From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Embedding.TreeAddresses IS4.Decidability.Pruning.PruningContexts IS4.Decidability.Pruning.RulePruning IS4.Nested.Subformula.
Import ListNotations.

(** Executable zippers at every vertex, retaining sibling occurrences. *)
Fixpoint split_child (i : nat) (ts : list tree)
    : option (list tree * tree * list tree) :=
  match ts with
  | [] => None
  | t :: rest =>
    match i with
    | 0 => Some ([], t, rest)
    | S j => match split_child j rest with
      | None => None
      | Some (before, s, after) => Some (t :: before, s, after)
      end
    end
  end.

Lemma split_child_complete : forall before t after,
  split_child (length before) (before ++ t :: after) = Some (before,t,after).
Proof.
  induction before; intros; simpl; [reflexivity|]. now rewrite IHbefore.
Qed.

Lemma split_child_sound : forall i ts before t after,
  split_child i ts = Some (before,t,after) ->
  ts = before ++ t :: after /\ length before = i.
Proof.
  induction i; intros [|s ts] before t after H; simpl in H; try discriminate.
  - inversion H; subst. auto.
  - destruct (split_child i ts) as [[[bs u] us]|] eqn:E; try discriminate.
    inversion H; subst. destruct (IHi _ _ _ _ E). simpl. subst. auto.
Qed.

Fixpoint context_at (t : tree) (a : address) : option context :=
  match a with
  | [] => Some Hole
  | i :: p => match t with Node G o ts =>
    match split_child i ts with
    | None => None
    | Some (before,s,after) => match context_at s p with
      | None => None
      | Some c => Some (Under G o before c after)
      end
    end
    end
  end.

Lemma context_at_complete : forall c t,
  context_at (fill c t) (context_address c) = Some c.
Proof.
  induction c; intro t; simpl; [reflexivity|].
  rewrite split_child_complete, IHc. reflexivity.
Qed.

Lemma context_at_sound : forall a t c,
  context_at t a = Some c -> exists u, fill c u = t.
Proof.
  induction a as [|i p IH]; intros [G o ts] c H; simpl in H.
  - inversion H; subst. eexists. reflexivity.
  - destruct (split_child i ts) as [[[before s] after]|] eqn:E; try discriminate.
    destruct (context_at s p) as [d|] eqn:F; try discriminate.
    inversion H; subst. destruct (IH s d F) as [u Hu]. exists u.
    simpl. rewrite Hu. apply split_child_sound in E as [-> _]. reflexivity.
Qed.

Definition tree_contexts (t : tree) : list context :=
  flat_map (fun a => match context_at t a with
    | Some c => [c] | None => [] end) (tree_addresses t).

Theorem tree_contexts_complete : forall c t,
  In c (tree_contexts (fill c t)).
Proof.
  intros c t. unfold tree_contexts. apply in_flat_map.
  exists (context_address c). split.
  - apply tree_addresses_spec. exists t. apply subtree_at_hole.
  - rewrite context_at_complete. now left.
Qed.

Theorem tree_contexts_sound : forall t c,
  In c (tree_contexts t) -> exists u, fill c u = t.
Proof.
  intros t c H. apply in_flat_map in H as [a [_ H]].
  destruct (context_at t a) as [d|] eqn:E; simpl in H; [|contradiction].
  destruct H as [<-|[]]. eapply context_at_sound. exact E.
Qed.

Definition context_size c := nodes (fill c (input_leaf [])).

Lemma context_size_fill : forall c t,
  context_size c <= nodes (fill c t).
Proof.
  intros c t. unfold context_size.
  pose proof (nodes_fill c (input_leaf []) t) as H.
  pose proof (nodes_positive t) as HT.
  change (nodes (fill c (input_leaf [])) + nodes t = nodes (fill c t) + 1) in H.
  lia.
Qed.

Theorem tree_contexts_bounded : forall Phi t c,
  tree_within Phi t -> In c (tree_contexts t) ->
  context_within Phi c /\ context_size c <= nodes t.
Proof.
  intros Phi t c HW HC. destruct (tree_contexts_sound t c HC) as [u <-].
  split; [now apply tree_within_fill in HW as [HW _]|apply context_size_fill].
Qed.
