From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Embedding.TreeAddresses IS4.Decidability.Pruning.MarkedPruning.
Import ListNotations.

(** A finite list describes a set of protected occurrences. Repeated
    addresses and addresses outside the source tree cause no difficulty. *)
Definition mark_addresses (marked : list address) (a : address) : bool :=
  if in_dec address_eq_dec a marked then true else false.

Lemma mark_addresses_spec : forall marked a,
  mark_addresses marked a = true <-> In a marked.
Proof.
  intros marked a. unfold mark_addresses.
  destruct (in_dec address_eq_dec a marked); intuition discriminate.
Qed.

Lemma nodup_cons_addresses : forall (n : nat) (addresses : list address),
  NoDup addresses -> NoDup (map (cons n) addresses).
Proof.
  intros n addresses H. induction H; cbn; constructor; auto.
  intros Hin. apply in_map_iff in Hin. destruct Hin as [b [E Hb]].
  inversion E; subst. contradiction.
Qed.

Lemma child_addresses_nodup : forall f ts n,
  Forall (fun t => NoDup (f t)) ts ->
  NoDup (child_addresses f n ts).
Proof.
  intros f ts. induction ts as [|t ts IH]; intros n H; cbn; [constructor|].
  inversion H as [|t' ts' Ht Hts]; subst. apply NoDup_app.
  - now apply nodup_cons_addresses.
  - now apply IH.
  - intros a Ha Hb. apply in_map_iff in Ha. destruct Ha as [p [<- Hp]].
    apply child_addresses_spec in Hb.
    destruct Hb as [i [s [q [_ [_ E]]]]]. inversion E. lia.
Qed.

Theorem tree_addresses_nodup : forall t, NoDup (tree_addresses t).
Proof.
  fix IH 1. intros [Gamma o ts]. cbn [tree_addresses]. constructor.
  - intros Hin. apply child_addresses_spec in Hin.
    destruct Hin as [i [s [p [_ [_ E]]]]]. discriminate.
  - apply child_addresses_nodup.
    induction ts as [|t ts IHts]; constructor; auto.
Qed.

Theorem tree_addresses_length : forall t, length (tree_addresses t) = nodes t.
Proof.
  fix IH 1. intros [Gamma o ts]. cbn [tree_addresses nodes length]. f_equal.
  assert (Hchildren : forall n,
    length (child_addresses tree_addresses n ts) =
    fold_right (fun t total => nodes t + total) 0 ts).
  { induction ts as [|t ts IHts]; intro n; cbn; [reflexivity|].
    now rewrite length_app, length_map, IH, IHts. }
  apply Hchildren.
Qed.

Theorem marked_count_filter : forall t mark,
  marked_count mark t = length (filter mark (tree_addresses t)).
Proof.
  fix IH 1. intros [Gamma o ts] mark.
  assert (Hchildren : forall n,
    marked_children (fun i s => marked_count (shift_mark mark i) s) n ts =
    length (filter mark (child_addresses tree_addresses n ts))).
  { induction ts as [|t ts IHts]; intro n; cbn; [reflexivity|].
    rewrite filter_app, length_app, filter_map_swap, length_map.
    rewrite IH, IHts. reflexivity. }
  cbn [marked_count tree_addresses filter]. rewrite Hchildren.
  destruct (mark []); reflexivity.
Qed.

Theorem marked_count_addresses_le : forall marked t,
  marked_count (mark_addresses marked) t <= length marked.
Proof.
  intros marked t. rewrite marked_count_filter.
  apply NoDup_incl_length.
  - apply NoDup_filter, tree_addresses_nodup.
  - intros a H. apply filter_In in H as [_ H]. now apply mark_addresses_spec in H.
Qed.

Corollary prune_marked_addresses_size : forall marked select t u,
  prune_marked (mark_addresses marked) select t = Some u ->
  nodes u + 1 <= 2 * length marked.
Proof.
  intros marked select t u H.
  pose proof (prune_marked_size _ _ _ _ H).
  pose proof (marked_count_addresses_le marked t). lia.
Qed.

Corollary prune_marked_addresses_bound : forall marked select t u,
  prune_marked (mark_addresses marked) select t = Some u ->
  nodes u <= 2 * length marked - 1.
Proof.
  intros marked select t u H.
  pose proof (prune_marked_addresses_size _ _ _ _ H). lia.
Qed.

Theorem prune_marked_addresses_root : forall marked select t,
  In [] marked ->
  exists u, prune_marked (mark_addresses marked) select t = Some u /\
    nodes u <= 2 * length marked - 1.
Proof.
  intros marked select t H.
  apply mark_addresses_spec in H.
  destruct (prune_marked_root_exists _ select t H) as [u Hu].
  exists u. split; [exact Hu|]. now apply prune_marked_addresses_bound in Hu.
Qed.
