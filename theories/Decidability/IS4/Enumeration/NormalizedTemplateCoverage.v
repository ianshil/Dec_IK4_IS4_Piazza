From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus IS4.Nested.Subformula
  IS4.Decidability.Pruning.MarkedPruning IS4.Kruskal.FiniteKruskalLabels IS4.Decidability.Enumeration.BoundedTrees IS4.Decidability.Enumeration.ContextEnumeration
  IS4.Decidability.Enumeration.RuleNormalization IS4.Decidability.Enumeration.BoundedContexts IS4.Decidability.Enumeration.RuleTemplateEnumeration.
Import ListNotations.

Definition bounded_template_pool (Phi : list formula) (n : nat) : list raw_instance :=
  raw_rule_templates (contexts_at_most Phi n) (input_sublists Phi)
    (None :: map (@Some formula) Phi) (forests_at_most Phi n)
    (trees_at_most Phi n) Phi.

Lemma template_output_pool : forall Phi o,
  (match o with None=>True | Some A=>In A Phi end) ->
  In o (None :: map (@Some formula) Phi).
Proof. intros Phi [A|] H; [right; now apply in_map|now left]. Qed.

Lemma local_template_pools : forall Phi n c Gamma o ts,
  tree_within Phi (fill c (Node Gamma o ts)) ->
  nodes (fill c (Node Gamma o ts)) <= n ->
  In (normalized_context Phi c) (contexts_at_most Phi n) /\
  In o (None :: map (@Some formula) Phi) /\
  In (map (normalized_tree Phi) ts) (forests_at_most Phi n).
Proof.
  intros Phi n c Gamma o ts HW HN.
  apply tree_within_fill in HW as [HC HW].
  apply tree_within_node in HW as [HG [HO HT]]. split.
  - apply contexts_at_most_complete; [exact HC|].
    eapply Nat.le_trans; [apply context_size_fill|exact HN].
  - split; [now apply template_output_pool|].
    apply forests_at_most_complete; [exact HT|].
    pose proof (context_depth_nodes c (Node Gamma o ts)) as HB.
    unfold forest_nodes. cbn [nodes] in HB. lia.
Qed.

Ltac local_template_data :=
  match goal with
  | HW : tree_within ?Phi (fill ?c (Node ?Gamma ?o ?ts)),
    HN : nodes (fill ?c (Node ?Gamma ?o ?ts)) <= ?n |- _ =>
    destruct (local_template_pools Phi n c Gamma o ts HW HN) as [Hcs [Hos Htss]];
    apply tree_within_fill in HW as [HWc HW];
    apply tree_within_node in HW as [HG [Ho HT]]
  end.

(** Every parameter needed by a normalized inference occurs in a pool
    bounded by its original conclusion. Principal occurrences stay outside
    the canonical side-input pool, preserving retaining instances. *)
Theorem normalized_template_coverage : forall Phi n r C Ps D Qs,
  normalized_raw_rule Phi r C Ps D Qs ->
  subformula_closed Phi -> tree_within Phi C -> nodes C<=n ->
  In (RawInstance r D Qs) (bounded_template_pool Phi n).
Proof.
  intros Phi n r C Ps D Qs Hnorm HC HW HN. unfold bounded_template_pool.
  destruct Hnorm.
  - local_template_data. apply Forall_cons_iff in HG as [Hp HG].
    eapply template_id_in; eauto using filter_in_input_sublists.
  - local_template_data.
    eapply template_bot_in; eauto using filter_in_input_sublists.
  - local_template_data. apply Forall_cons_iff in HG as [Hp HG].
    destruct (closed_and Phi A B HC Hp) as [HA HB].
    eapply template_and_input_in; eauto using filter_in_input_sublists.
  - local_template_data. destruct (closed_and Phi A B HC Ho) as [HA HB].
    eapply template_and_output_in; eauto using filter_in_input_sublists.
  - local_template_data. apply Forall_cons_iff in HG as [Hp HG].
    destruct (closed_or Phi A B HC Hp) as [HA HB].
    eapply template_or_input_in; eauto using filter_in_input_sublists.
  - local_template_data. destruct (closed_or Phi A B HC Ho) as [HA HB].
    eapply template_or_output_left_in; eauto using filter_in_input_sublists.
  - local_template_data. destruct (closed_or Phi A B HC Ho) as [HA HB].
    eapply template_or_output_right_in; eauto using filter_in_input_sublists.
  - local_template_data. destruct (closed_imp Phi A B HC Ho) as [HA HB].
    eapply template_imp_output_in; eauto using filter_in_input_sublists.
  - local_template_data. apply Forall_cons_iff in HG as [Hp HG].
    destruct (closed_imp Phi A B HC Hp) as [HA HB].
    eapply template_imp_input_in; eauto using filter_in_input_sublists.
  - local_template_data. apply Forall_cons_iff in HG as [Hp HG].
    pose proof (closed_diamond Phi A HC Hp) as HA.
    eapply template_diamond_input_in; eauto using filter_in_input_sublists.
  - local_template_data. pose proof (closed_box Phi A HC Ho) as HA.
    eapply template_box_output_in; eauto using filter_in_input_sublists.
  - apply tree_within_fill in HW as [HWouter HWput].
    assert (HFinner : output_free (fill path t)).
    { unfold output_free in *. rewrite outputs_fill in H0. lia. }
    pose proof (tree_within_output_free Phi (fill path t) (Diamond A) HFinner HWput) as HWinner.
    pose proof (tree_within_output_member Phi (fill path t) (Diamond A) HWput) as Hdiamond.
    apply tree_within_fill in HWinner as [HWpath HWt].
    assert (Hinner : nodes (fill path t)<=n).
    { pose proof (context_depth_nodes outer (put_output (Diamond A) (fill path t))) as HP.
      rewrite nodes_put_output in HP. lia. }
    eapply template_prop_diamond_in.
    + apply contexts_at_most_complete; [exact HWouter|].
      eapply Nat.le_trans; [apply context_size_fill|exact HN].
    + apply contexts_at_most_complete; [exact HWpath|].
      eapply Nat.le_trans; [apply context_size_fill|exact Hinner].
    + apply trees_at_most_complete; [exact HWt|].
      pose proof (context_depth_nodes path t). lia.
    + now apply closed_diamond with (Phi:=Phi).
    + apply reflexive_context_all.
    + rewrite <- !normalized_context_fill. unfold output_free.
      now rewrite normalized_tree_outputs.
  - apply tree_within_fill in HW as [HWouter HWinner].
    pose proof (tree_within_root_has Phi (fill path t) (Box A) HWinner H0) as Hbox.
    pose proof HWinner as HWinner'. apply tree_within_fill in HWinner' as [HWpath HWt].
    assert (Hinner : nodes (fill path t)<=n).
    { pose proof (context_depth_nodes outer (fill path t)). lia. }
    eapply template_prop_box_in.
    + apply contexts_at_most_complete; [exact HWouter|].
      eapply Nat.le_trans; [apply context_size_fill|exact HN].
    + apply contexts_at_most_complete; [exact HWpath|].
      eapply Nat.le_trans; [apply context_size_fill|exact Hinner].
    + apply trees_at_most_complete; [exact HWt|].
      pose proof (context_depth_nodes path t). lia.
    + now apply closed_box with (Phi:=Phi).
    + apply reflexive_context_all.
    + rewrite <- normalized_context_fill. now apply normalized_tree_root_has.
Qed.

Print Assumptions normalized_template_coverage.
