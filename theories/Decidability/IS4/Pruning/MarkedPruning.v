From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Embedding.TreeAddresses.
Import ListNotations.

Definition shift_mark (mark : address -> bool) (i : nat) : address -> bool :=
  fun a => mark (i :: a).

Definition shift_select
    (select : address -> list formula -> list formula) (i : nat)
    : address -> list formula -> list formula :=
  fun a Gamma => select (i :: a) Gamma.

(** Child indices always refer to the original tree, including children
    that disappear. Surviving children retain their relative order. *)
Fixpoint prune_children (f : nat -> tree -> option tree)
    (n : nat) (ts : list tree) : list tree :=
  match ts with
  | [] => []
  | t :: rest =>
      match f n t with
      | None => prune_children f (S n) rest
      | Some u => u :: prune_children f (S n) rest
      end
  end.

Definition prune_node (marked : bool) (Gamma : list formula)
    (o : option formula) (children : list tree) : option tree :=
  if marked then Some (Node Gamma o children)
  else match children with
       | [] => None
       | [t] => Some t
       | _ => Some (Node [] None children)
       end.

Fixpoint prune_marked (mark : address -> bool)
    (select : address -> list formula -> list formula) (t : tree)
    {struct t} : option tree :=
  match t with
  | Node Gamma o ts =>
      prune_node (mark []) (select [] Gamma) o
        (prune_children
          (fun i s => prune_marked (shift_mark mark i)
                        (shift_select select i) s) 0 ts)
  end.

Lemma prune_marked_node : forall mark select Gamma o ts,
  prune_marked mark select (Node Gamma o ts) =
  prune_node (mark []) (select [] Gamma) o
    (prune_children
      (fun i s => prune_marked (shift_mark mark i)
                    (shift_select select i) s) 0 ts).
Proof. reflexivity. Qed.

Theorem prune_marked_root : forall mark select Gamma o ts,
  mark [] = true ->
  prune_marked mark select (Node Gamma o ts) =
  Some (Node (select [] Gamma) o
    (prune_children
      (fun i s => prune_marked (shift_mark mark i)
                    (shift_select select i) s) 0 ts)).
Proof. intros. rewrite prune_marked_node. unfold prune_node. now rewrite H. Qed.

Corollary prune_marked_root_exists : forall mark select t,
  mark [] = true -> exists u, prune_marked mark select t = Some u.
Proof. intros mark select [Gamma o ts] H. rewrite prune_marked_root by exact H. eauto. Qed.

Fixpoint marked_children (f : nat -> tree -> nat)
    (n : nat) (ts : list tree) : nat :=
  match ts with
  | [] => 0
  | t :: rest => f n t + marked_children f (S n) rest
  end.

(** Count marked occurrences in the source tree, not potential addresses
    outside it. A Boolean marking counts each occurrence at most once. *)
Fixpoint marked_count (mark : address -> bool) (t : tree) {struct t} : nat :=
  match t with
  | Node _ _ ts =>
      (if mark [] then 1 else 0) +
      marked_children (fun i s => marked_count (shift_mark mark i) s) 0 ts
  end.

Definition pruning_potential (result : option tree) : nat :=
  match result with None => 0 | Some t => nodes t + 1 end.

Definition forest_nodes (ts : list tree) : nat :=
  fold_right (fun t n => nodes t + n) 0 ts.

Lemma prune_children_potential : forall f g ts n,
  (forall i t, In t ts -> pruning_potential (f i t) <= 2 * g i t) ->
  forest_nodes (prune_children f n ts) + length (prune_children f n ts)
    <= 2 * marked_children g n ts.
Proof.
  intros f g ts. induction ts as [|t ts IH]; intros n H; [simpl; lia|].
  specialize (IH (S n) (fun i s Hs => H i s (or_intror Hs))).
  specialize (H n t (or_introl eq_refl)).
  cbn [prune_children marked_children].
  destruct (f n t) as [u|] eqn:E; cbn [pruning_potential] in H;
    unfold forest_nodes in *; simpl in *; lia.
Qed.

Lemma prune_node_potential : forall marked Gamma o children,
  pruning_potential (prune_node marked Gamma o children) <=
    2 * (if marked then 1 else 0) +
      forest_nodes children + length children.
Proof.
  intros [] Gamma o children; [unfold prune_node, pruning_potential, forest_nodes; simpl; lia|].
  destruct children as [|s [|t rest]];
    unfold prune_node, pruning_potential, forest_nodes; simpl; lia.
Qed.

Theorem prune_marked_potential : forall t mark select,
  pruning_potential (prune_marked mark select t) <=
    2 * marked_count mark t.
Proof.
  fix IH 1. intros [Gamma o ts] mark select.
  rewrite prune_marked_node.
  eapply Nat.le_trans; [apply prune_node_potential|].
  assert (HF :
    forest_nodes (prune_children
      (fun i s => prune_marked (shift_mark mark i) (shift_select select i) s) 0 ts)
    + length (prune_children
      (fun i s => prune_marked (shift_mark mark i) (shift_select select i) s) 0 ts)
    <= 2 * marked_children (fun i s => marked_count (shift_mark mark i) s) 0 ts).
  { apply prune_children_potential. intros i s Hs.
    assert (Hall : Forall (fun s => forall mark select,
      pruning_potential (prune_marked mark select s) <= 2 * marked_count mark s) ts).
    { clear s Hs. induction ts as [|s ts IHts]; constructor; auto. }
    now apply (proj1 (Forall_forall _ _) Hall s Hs). }
  cbn [marked_count]. lia.
Qed.

Corollary prune_marked_size : forall mark select t u,
  prune_marked mark select t = Some u ->
  nodes u + 1 <= 2 * marked_count mark t.
Proof.
  intros mark select t u H. pose proof (prune_marked_potential t mark select) as HB.
  rewrite H in HB. exact HB.
Qed.

Corollary prune_marked_size_bound : forall mark select t u,
  prune_marked mark select t = Some u ->
  nodes u <= 2 * marked_count mark t - 1.
Proof. intros. pose proof (prune_marked_size _ _ _ _ H). lia. Qed.

Corollary prune_marked_some_has_mark : forall mark select t u,
  prune_marked mark select t = Some u -> 0 < marked_count mark t.
Proof. intros. pose proof (prune_marked_size _ _ _ _ H). lia. Qed.

Corollary prune_marked_no_marks : forall mark select t,
  marked_count mark t = 0 -> prune_marked mark select t = None.
Proof.
  intros mark select t H. destruct (prune_marked mark select t) as [u|] eqn:E; auto.
  pose proof (prune_marked_some_has_mark _ _ _ _ E). lia.
Qed.

(** Every original output occurrence must be protected from deletion. *)
Definition mark_outputs (mark : address -> bool) (t : tree) : Prop :=
  forall a A, node_output t a = Some A -> mark a = true.

Lemma mark_outputs_child : forall mark Gamma o ts i t,
  mark_outputs mark (Node Gamma o ts) -> nth_error ts i = Some t ->
  mark_outputs (shift_mark mark i) t.
Proof.
  intros mark Gamma o ts i t HM Ht a A HA.
  apply (HM (i :: a) A).
  unfold node_output. cbn [subtree_at]. now rewrite Ht.
Qed.

Definition pruning_outputs (result : option tree) : nat :=
  match result with None => 0 | Some t => outputs t end.

Definition forest_outputs (ts : list tree) : nat :=
  fold_right (fun t n => outputs t + n) 0 ts.

Lemma prune_children_outputs : forall f ts n,
  (forall i t, nth_error ts i = Some t ->
    pruning_outputs (f (n + i) t) = outputs t) ->
  forest_outputs (prune_children f n ts) = forest_outputs ts.
Proof.
  intros f ts. induction ts as [|t ts IH]; intros n H; [reflexivity|].
  assert (Hhead : pruning_outputs (f n t) = outputs t).
  { replace n with (n + 0) at 1 by lia. apply H. reflexivity. }
  assert (Htail : forest_outputs (prune_children f (S n) ts) = forest_outputs ts).
  { apply IH. intros i s Hs. replace (S n + i) with (n + S i) by lia.
    apply H. exact Hs. }
  cbn [prune_children]. destruct (f n t) as [u|] eqn:E;
    cbn [pruning_outputs] in Hhead; unfold forest_outputs in *; simpl; lia.
Qed.

Lemma prune_node_outputs : forall marked Gamma o children,
  (forall A, o = Some A -> marked = true) ->
  pruning_outputs (prune_node marked Gamma o children) =
    output_weight o + forest_outputs children.
Proof.
  intros [] Gamma o children H; [reflexivity|].
  destruct o as [A|]; [specialize (H A eq_refl); discriminate|].
  destruct children as [|s [|t rest]];
    unfold pruning_outputs, prune_node, forest_outputs; simpl; lia.
Qed.

Theorem prune_marked_output_count : forall t mark select,
  mark_outputs mark t ->
  pruning_outputs (prune_marked mark select t) = outputs t.
Proof.
  fix IH 1. intros [Gamma o ts] mark select HM.
  rewrite prune_marked_node, prune_node_outputs.
  - rewrite prune_children_outputs; [reflexivity|].
    intros i s Hs. simpl Nat.add in *.
    assert (Hall : Forall (fun s => forall mark select,
      mark_outputs mark s ->
      pruning_outputs (prune_marked mark select s) = outputs s) ts).
    { clear s Hs HM. induction ts as [|s ts IHts]; constructor; auto. }
    apply (proj1 (Forall_forall _ _) Hall s (nth_error_In _ _ Hs)).
    eapply mark_outputs_child; eauto.
  - intros A HA. apply (HM [] A). exact HA.
Qed.

Corollary prune_marked_outputs : forall mark select t u,
  mark_outputs mark t -> prune_marked mark select t = Some u ->
  outputs u = outputs t.
Proof.
  intros mark select t u HM H.
  pose proof (prune_marked_output_count t mark select HM) as HE.
  rewrite H in HE. exact HE.
Qed.

Corollary prune_marked_full : forall mark select t u,
  mark_outputs mark t -> full t ->
  prune_marked mark select t = Some u -> full u.
Proof.
  intros mark select t u HM HF H. unfold full in *.
  now rewrite (prune_marked_outputs _ _ _ _ HM H).
Qed.
