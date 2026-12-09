From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus.
Import ListNotations.

(** Only fresh-child modal rules increase the number of nodes. *)
Definition rule_node_increment (r : rule_name) : nat :=
  match r with DiamondInput | BoxOutput => 1 | _ => 0 end.

Lemma nodes_erase : forall t, nodes (erase t) = nodes t.
Proof.
  fix IH 1. intros [G o ts]. simpl.
  f_equal. induction ts; simpl; [reflexivity|]. now rewrite IH, IHts.
Qed.

Lemma erased_forest_nodes : forall ts,
  fold_right (fun t n => nodes t + n) 0 (map erase ts) =
  fold_right (fun t n => nodes t + n) 0 ts.
Proof.
  induction ts; simpl; [reflexivity|]. now rewrite nodes_erase, IHts.
Qed.

Lemma nodes_erase_context_fill : forall c t,
  nodes (fill (erase_context c) t) = nodes (fill c t).
Proof.
  intros c t. pose proof (nodes_fill (erase_context c) (erase t) t) as H.
  rewrite <- erase_fill, !nodes_erase in H. lia.
Qed.

Lemma nodes_fill_increment : forall c s t k,
  nodes s = nodes t + k -> nodes (fill c s) = nodes (fill c t) + k.
Proof. intros c s t k H. pose proof (nodes_fill c s t). lia. Qed.

Lemma nodes_fill_equal : forall c s t,
  nodes s = nodes t -> nodes (fill c s) = nodes (fill c t).
Proof. intros c s t H. pose proof (nodes_fill c s t). lia. Qed.

Theorem raw_rule_nodes : forall r C Ps,
  raw_rule r C Ps ->
  Forall (fun P => nodes P = nodes C + rule_node_increment r) Ps.
Proof.
  intros r C Ps HR. destruct HR; cbn [rule_node_increment];
    repeat constructor; rewrite ?Nat.add_0_r.
  all: try (apply nodes_fill_equal; reflexivity).
  - rewrite nodes_erase_context_fill. apply nodes_fill_equal.
    simpl. now rewrite erased_forest_nodes.
  - apply nodes_fill_increment. simpl. lia.
  - apply nodes_fill_increment. simpl. lia.
  - apply nodes_fill_equal. rewrite nodes_put_output.
    apply nodes_fill_equal, nodes_put_output.
  - apply nodes_fill_equal, nodes_fill_equal. destruct t. reflexivity.
Qed.

Theorem rule_nodes : forall r C Ps,
  rule r C Ps ->
  Forall (fun P => nodes P = nodes C + rule_node_increment r) Ps.
Proof.
  intros r C Ps HR. destruct HR as [r C Ps C0 Ps0 Hraw HC HP HF HFP].
  pose proof (raw_rule_nodes _ _ _ Hraw) as HN.
  rewrite <- (display_nodes _ _ HC).
  clear Hraw HC HF HFP. revert HN.
  induction HP; intro HN; inversion HN; subst; constructor; auto.
  rewrite <- (display_nodes _ _ H). assumption.
Qed.

Corollary rule_premise_node_bound : forall r C Ps n,
  rule r C Ps -> nodes C <= n -> Forall (fun P => nodes P <= S n) Ps.
Proof.
  intros r C Ps n HR HC. pose proof (rule_nodes _ _ _ HR) as HN.
  eapply Forall_impl; [|exact HN]. intros P HP.
  destruct r; cbn [rule_node_increment] in HP; lia.
Qed.

Print Assumptions rule_nodes.
