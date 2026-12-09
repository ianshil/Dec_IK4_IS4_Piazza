From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Embedding.TreeAddresses IS4.Decidability.Pruning.MarkedPruning IS4.Decidability.Pruning.PruningContexts IS4.Decidability.Pruning.RulePruning
  IS4.Decidability.Pruning.PremiseOrigins.
Import ListNotations.

(** Remove the new first child at the distinguished rule node. Addresses
    outside that child are translated back to their conclusion addresses. *)
Fixpoint fresh_origin (c : context) (a : address) : option address :=
  match c with
  | Hole =>
      match a with
      | [] => Some []
      | 0 :: _ => None
      | S i :: p => Some (i :: p)
      end
  | Under _ _ before inner _ =>
      match a with
      | [] => Some []
      | i :: p =>
          if Nat.eq_dec i (length before)
          then option_map (cons i) (fresh_origin inner p)
          else Some (i :: p)
      end
  end.

Lemma fresh_origin_root : forall c, fresh_origin c [] = Some [].
Proof. destruct c; reflexivity. Qed.

Lemma fresh_origin_at_hole : forall c a,
  fresh_origin c (context_address c ++ a) =
  option_map (fun b => context_address c ++ b) (fresh_origin Hole a).
Proof.
  induction c as [|Gamma o before c IH after]; intro a;
    cbn [context_address fresh_origin app]; [now destruct a as [|[|i] a]|].
  destruct (Nat.eq_dec (length before) (length before)); [|congruence].
  rewrite IH. destruct a as [|[|i] a]; reflexivity.
Qed.

Lemma fresh_origin_mark_root : forall c mark,
  origin_mark (fresh_origin c) mark [] = mark [].
Proof. intros. unfold origin_mark. now rewrite fresh_origin_root. Qed.

Lemma fresh_origin_shift_other : forall Gamma o before c after mark i a,
  i <> length before ->
  shift_mark (origin_mark (fresh_origin (Under Gamma o before c after)) mark) i a =
  shift_mark mark i a.
Proof.
  intros Gamma o before c after mark i a H.
  unfold shift_mark, origin_mark. cbn [fresh_origin].
  destruct (Nat.eq_dec i (length before)); congruence.
Qed.

Lemma fresh_origin_shift_hole : forall Gamma o before c after mark a,
  shift_mark (origin_mark (fresh_origin (Under Gamma o before c after)) mark)
    (length before) a =
  origin_mark (fresh_origin c) (shift_mark mark (length before)) a.
Proof.
  intros. unfold shift_mark, origin_mark. cbn [fresh_origin].
  destruct (Nat.eq_dec (length before) (length before)); [|congruence].
  destruct (fresh_origin c a); reflexivity.
Qed.

Lemma prune_children_range_extensional : forall f g ts n,
  (forall i t, n <= i < n + length ts -> f i t = g i t) ->
  prune_children f n ts = prune_children g n ts.
Proof.
  intros f g ts. induction ts as [|t ts IH]; intros n H; cbn; [reflexivity|].
  rewrite (H n t) by (cbn; lia).
  assert (E : prune_children f (S n) ts = prune_children g (S n) ts).
  { apply IH. intros i s Hi. apply H. cbn. lia. }
  rewrite E. reflexivity.
Qed.

Lemma prune_children_reindex : forall f g ts n m,
  (forall i t, f (n+i) t = g (m+i) t) ->
  prune_children f n ts = prune_children g m ts.
Proof.
  intros f g ts. induction ts as [|t ts IH]; intros n m H; cbn; [reflexivity|].
  assert (Ehead : f n t = g m t).
  { specialize (H 0 t). now rewrite !Nat.add_0_r in H. }
  rewrite Ehead.
  assert (Etail : prune_children f (S n) ts = prune_children g (S m) ts).
  { apply IH. intros i s. replace (S n + i) with (n + S i) by lia.
    replace (S m + i) with (m + S i) by lia. apply H. }
  now rewrite Etail.
Qed.

Lemma prune_marked_extensional : forall t mark mark' select select',
  (forall a, mark a = mark' a) ->
  (forall a Gamma, select a Gamma = select' a Gamma) ->
  prune_marked mark select t = prune_marked mark' select' t.
Proof.
  fix IH 1. intros [Gamma o ts] mark mark' select select' HM HS.
  rewrite !prune_marked_node, HM, HS.
  f_equal.
  assert (E : forall n,
    prune_children (fun i t => prune_marked (shift_mark mark i)
      (shift_select select i) t) n ts =
    prune_children (fun i t => prune_marked (shift_mark mark' i)
      (shift_select select' i) t) n ts).
  { induction ts as [|t ts IHts]; intro n; cbn; [reflexivity|].
    rewrite (IH t (shift_mark mark n) (shift_mark mark' n)
      (shift_select select n) (shift_select select' n))
      by (intros; apply HM || apply HS).
    now rewrite IHts. }
  apply E.
Qed.

Definition pruned_children_all (mark : address -> bool) (ts : list tree) :=
  prune_children
    (fun i t => prune_marked (shift_mark mark i) keep_all_inputs t) 0 ts.

Lemma pruned_children_all_restricted : forall c mark ts,
  pruned_children_all (context_mark c mark) ts =
  restricted_children c mark keep_all_formulas ts.
Proof.
  intros. unfold pruned_children_all, restricted_children.
  change (prune_children
    (fun i t => prune_marked (shift_mark (context_mark c mark) i)
      keep_all_inputs t) 0 ts =
    prune_children
    (fun i t => prune_marked (shift_mark (context_mark c mark) i)
      (shift_select (context_select c keep_all_inputs) i) t) 0 ts).
  rewrite context_select_all. reflexivity.
Qed.

Lemma fresh_origin_old_children : forall mark ts,
  prune_children
    (fun i t => prune_marked (shift_mark (origin_mark (fresh_origin Hole) mark) i)
      keep_all_inputs t) 1 ts = pruned_children_all mark ts.
Proof.
  intros. unfold pruned_children_all. apply prune_children_reindex.
  intros i t. apply prune_marked_extensional; intros; reflexivity.
Qed.

Lemma fresh_origin_sibling_children : forall Gamma o before c after mark ts n,
  (n + length ts <= length before \/ length before < n) ->
  prune_children
    (fun i t => prune_marked
      (shift_mark (origin_mark (fresh_origin (Under Gamma o before c after)) mark) i)
      keep_all_inputs t) n ts =
  prune_children
    (fun i t => prune_marked (shift_mark mark i) keep_all_inputs t) n ts.
Proof.
  intros Gamma o before c after mark ts n H.
  apply prune_children_range_extensional. intros i t Hi.
  apply prune_marked_extensional; [|reflexivity].
  intro a. apply fresh_origin_shift_other. lia.
Qed.

Theorem prune_fresh_child : forall c mark Gamma o ts Gleaf oleaf,
  mark (context_address c) = true ->
  prune_marked (origin_mark (fresh_origin c) mark) keep_all_inputs
    (fill c (Node Gamma o (Node Gleaf oleaf [] :: ts))) =
  Some (fill (prune_context mark keep_all_inputs c)
    (Node Gamma o (Node Gleaf oleaf [] ::
      pruned_children_all (context_mark c mark) ts))).
Proof.
  induction c as [|Delta p before c IH after];
    intros mark Gamma o ts Gleaf oleaf HM.
  - cbn [context_address] in HM.
    cbn [fill context_mark prune_context].
    rewrite prune_marked_root by exact HM.
    rewrite keep_all_inputs_eq. cbn [prune_children].
    rewrite shift_select_all.
    rewrite prune_marked_root by reflexivity.
    rewrite keep_all_inputs_eq.
    change (Some (Node Gamma o
      (Node Gleaf oleaf [] ::
        prune_children
          (fun i t => prune_marked
            (shift_mark (origin_mark (fresh_origin Hole) mark) i)
            keep_all_inputs t) 1 ts)) =
      Some (Node Gamma o
        (Node Gleaf oleaf [] :: pruned_children_all mark ts))).
    now rewrite fresh_origin_old_children.
  - cbn [context_address] in HM.
    cbn [fill]. rewrite prune_marked_node, fresh_origin_mark_root,
      keep_all_inputs_eq, prune_children_app.
    cbn [prune_children Nat.add].
    assert (Ehole :
      prune_marked
        (shift_mark (origin_mark
          (fresh_origin (Under Delta p before c after)) mark) (length before))
        keep_all_inputs (fill c (Node Gamma o (Node Gleaf oleaf [] :: ts))) =
      Some (fill (prune_context (shift_mark mark (length before)) keep_all_inputs c)
        (Node Gamma o (Node Gleaf oleaf [] ::
          pruned_children_all (context_mark c (shift_mark mark (length before))) ts)))).
    { rewrite (prune_marked_extensional _ _
        (origin_mark (fresh_origin c) (shift_mark mark (length before)))
        _ keep_all_inputs) by (intros; apply fresh_origin_shift_hole || reflexivity).
      apply IH. exact HM. }
    cbn [shift_select].
    change (prune_node (mark []) Delta p
      (prune_children
        (fun i t => prune_marked
          (shift_mark (origin_mark
            (fresh_origin (Under Delta p before c after)) mark) i)
          keep_all_inputs t) 0 before ++
       match prune_marked
        (shift_mark (origin_mark
          (fresh_origin (Under Delta p before c after)) mark) (length before))
        keep_all_inputs (fill c (Node Gamma o (Node Gleaf oleaf [] :: ts))) with
       | Some u => u :: prune_children
          (fun i t => prune_marked
            (shift_mark (origin_mark
              (fresh_origin (Under Delta p before c after)) mark) i)
            keep_all_inputs t) (S (length before)) after
       | None => prune_children
          (fun i t => prune_marked
            (shift_mark (origin_mark
              (fresh_origin (Under Delta p before c after)) mark) i)
            keep_all_inputs t) (S (length before)) after
       end) =
      Some (fill (prune_context mark keep_all_inputs (Under Delta p before c after))
        (Node Gamma o (Node Gleaf oleaf [] ::
          pruned_children_all (context_mark (Under Delta p before c after) mark) ts)))).
    rewrite Ehole.
    rewrite !fresh_origin_sibling_children by lia.
    cbn [context_mark prune_context]. rewrite shift_select_all.
    rewrite keep_all_inputs_eq.
    apply prune_node_hole.
Qed.

Corollary prune_fresh_child_restricted : forall c mark Gamma o ts Gleaf oleaf,
  mark (context_address c) = true ->
  prune_marked (origin_mark (fresh_origin c) mark) keep_all_inputs
    (fill c (Node Gamma o (Node Gleaf oleaf [] :: ts))) =
  Some (fill (prune_context mark keep_all_inputs c)
    (Node Gamma o (Node Gleaf oleaf [] ::
      restricted_children c mark keep_all_formulas ts))).
Proof.
  intros. rewrite prune_fresh_child by exact H.
  now rewrite pruned_children_all_restricted.
Qed.
