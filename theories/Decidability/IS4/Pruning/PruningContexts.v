From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Embedding.TreeAddresses IS4.Decidability.Pruning.MarkedPruning.
Import ListNotations.

Fixpoint context_address (c : context) : address :=
  match c with
  | Hole => []
  | Under _ _ before inner _ => length before :: context_address inner
  end.

Fixpoint context_mark (c : context) (mark : address -> bool) : address -> bool :=
  match c with
  | Hole => mark
  | Under _ _ before inner _ =>
      context_mark inner (shift_mark mark (length before))
  end.

Fixpoint context_select (c : context)
    (select : address -> list formula -> list formula) :
    address -> list formula -> list formula :=
  match c with
  | Hole => select
  | Under _ _ before inner _ =>
      context_select inner (shift_select select (length before))
  end.

Lemma context_mark_at : forall c mark a,
  context_mark c mark a = mark (context_address c ++ a).
Proof.
  induction c; intros; cbn; [reflexivity|].
  rewrite IHc. reflexivity.
Qed.

Lemma context_select_at : forall c select a Gamma,
  context_select c select a Gamma = select (context_address c ++ a) Gamma.
Proof.
  induction c; intros; cbn; [reflexivity|].
  rewrite IHc. reflexivity.
Qed.

Lemma context_address_erase : forall c,
  context_address (erase_context c) = context_address c.
Proof. induction c; cbn; [reflexivity|]. now rewrite length_map, IHc. Qed.

Lemma context_mark_erase : forall c mark,
  context_mark (erase_context c) mark = context_mark c mark.
Proof. induction c; intro mark; cbn; [reflexivity|]. now rewrite length_map, IHc. Qed.

Lemma context_select_erase : forall c select,
  context_select (erase_context c) select = context_select c select.
Proof. induction c; intro select; cbn; [reflexivity|]. now rewrite length_map, IHc. Qed.

Lemma prune_children_app : forall f n before after,
  prune_children f n (before ++ after) =
  prune_children f n before ++ prune_children f (n + length before) after.
Proof.
  intros f n before. revert n. induction before as [|t before IH]; intros n after;
    cbn; [now rewrite Nat.add_0_r|].
  rewrite IH. replace (n + S (length before)) with (S n + length before) by lia.
  destruct (f n t); reflexivity.
Qed.

(** A surviving hole guarantees one surviving child. An unmarked ancestor
    is suppressed exactly when all its other children disappear. *)
Definition pruning_ancestor (marked : bool) Gamma o before inner after : context :=
  if marked then Under Gamma o before inner after
  else match before, after with
       | [], [] => inner
       | _, _ => Under [] None before inner after
       end.

Lemma prune_node_hole : forall marked Gamma o before inner after t,
  prune_node marked Gamma o (before ++ fill inner t :: after) =
  Some (fill (pruning_ancestor marked Gamma o before inner after) t).
Proof.
  intros [|] Gamma o before inner after t; [reflexivity|].
  destruct before as [|s [|u before]], after as [|v after]; reflexivity.
Qed.

Fixpoint prune_context (mark : address -> bool)
    (select : address -> list formula -> list formula) (c : context) : context :=
  match c with
  | Hole => Hole
  | Under Gamma o before inner after =>
      pruning_ancestor (mark []) (select [] Gamma) o
        (prune_children
          (fun i t => prune_marked (shift_mark mark i) (shift_select select i) t)
          0 before)
        (prune_context (shift_mark mark (length before))
          (shift_select select (length before)) inner)
        (prune_children
          (fun i t => prune_marked (shift_mark mark i) (shift_select select i) t)
          (S (length before)) after)
  end.

Theorem prune_marked_fill : forall c mark select t u,
  prune_marked (context_mark c mark) (context_select c select) t = Some u ->
  prune_marked mark select (fill c t) =
    Some (fill (prune_context mark select c) u).
Proof.
  induction c as [|Gamma o before inner IH after]; intros mark select t u H;
    [exact H|].
  cbn [context_mark context_select] in H.
  cbn [fill]. rewrite prune_marked_node, prune_children_app.
  cbn [prune_children Nat.add]. rewrite (IH _ _ _ _ H).
  apply prune_node_hole.
Qed.

Theorem prune_context_strict : forall c mark select,
  strict_context c -> mark [] = true ->
  strict_context (prune_context mark select c).
Proof.
  intros [|Gamma o before inner after] mark select HC HM;
    [contradiction|].
  unfold strict_context. cbn [prune_context pruning_ancestor].
  rewrite HM. discriminate.
Qed.

Lemma prune_node_erase : forall marked Gamma o ts,
  prune_node marked Gamma None (map erase ts) =
  option_map erase (prune_node marked Gamma o ts).
Proof.
  intros [|] Gamma o [|s [|t ts]]; reflexivity.
Qed.

Theorem prune_marked_erase : forall mark select t,
  prune_marked mark select (erase t) =
  option_map erase (prune_marked mark select t).
Proof.
  fix IH 3. intros mark select [Gamma o ts].
  cbn [erase]. rewrite !prune_marked_node.
  assert (Hchildren : forall n,
    prune_children
      (fun i t => prune_marked (shift_mark mark i) (shift_select select i) t)
      n (map erase ts) =
    map erase (prune_children
      (fun i t => prune_marked (shift_mark mark i) (shift_select select i) t)
      n ts)).
  { induction ts as [|t ts IHts]; intro n; cbn; [reflexivity|].
    rewrite IH, IHts.
    destruct (prune_marked (shift_mark mark n) (shift_select select n) t);
      reflexivity. }
  rewrite Hchildren. apply prune_node_erase.
Qed.

Lemma prune_children_erase : forall mark select n ts,
  prune_children
    (fun i t => prune_marked (shift_mark mark i) (shift_select select i) t)
    n (map erase ts) =
  map erase (prune_children
    (fun i t => prune_marked (shift_mark mark i) (shift_select select i) t)
    n ts).
Proof.
  intros mark select n ts. revert n. induction ts as [|t ts IH]; intro n;
    cbn; [reflexivity|].
  rewrite prune_marked_erase, IH.
  destruct (prune_marked (shift_mark mark n) (shift_select select n) t);
    reflexivity.
Qed.

Lemma pruning_ancestor_erase : forall marked Gamma o before inner after,
  pruning_ancestor marked Gamma None (map erase before)
    (erase_context inner) (map erase after) =
  erase_context (pruning_ancestor marked Gamma o before inner after).
Proof.
  intros [|] Gamma o [|s before] inner [|t after]; reflexivity.
Qed.

Theorem prune_context_erase : forall c mark select,
  prune_context mark select (erase_context c) =
  erase_context (prune_context mark select c).
Proof.
  induction c as [|Gamma o before inner IH after]; intros mark select;
    cbn [erase_context prune_context]; [reflexivity|].
  rewrite length_map, !prune_children_erase, IH.
  apply pruning_ancestor_erase.
Qed.
