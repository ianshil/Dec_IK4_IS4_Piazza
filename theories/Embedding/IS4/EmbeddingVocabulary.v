From Stdlib Require Import Lists.List.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Subformula IS4.Embedding.TreeAddresses IS4.Embedding.Embedding.
Import ListNotations.

Lemma tree_within_subtree : forall Phi a C D,
  subtree_at C a = Some D -> tree_within Phi C -> tree_within Phi D.
Proof.
  intros Phi a. induction a as [|i a IH]; intros [Gamma o ts] D HD HW.
  - inversion HD; subst. exact HW.
  - cbn [subtree_at] in HD.
    destruct (nth_error ts i) as [t|] eqn:Ht; [|discriminate].
    eapply IH; [exact HD|].
    apply tree_within_node in HW. destruct HW as [_ [_ HT]].
    exact (proj1 (Forall_forall _ _) HT t (nth_error_In _ _ Ht)).
Qed.

Lemma tree_within_node_labels : forall Phi C,
  tree_within Phi C -> forall a, In a (tree_addresses C) ->
  Forall (fun A => In A Phi) (node_inputs C a) /\
  (match node_output C a with None => True | Some A => In A Phi end).
Proof.
  intros Phi C HW a Ha. apply tree_addresses_spec in Ha.
  destruct Ha as [[Gamma o ts] HT].
  pose proof (tree_within_subtree Phi a C _ HT HW) as HV.
  apply tree_within_node in HV. unfold node_inputs, node_output.
  rewrite HT. tauto.
Qed.

Lemma tree_within_from_addresses : forall Phi C,
  (forall a, In a (tree_addresses C) ->
    Forall (fun A => In A Phi) (node_inputs C a) /\
    (match node_output C a with None => True | Some A => In A Phi end)) ->
  tree_within Phi C.
Proof.
  intro Phi. fix IH 1. intros [Gamma o ts] H.
  pose proof (H [] (tree_addresses_root _)) as Hroot.
  change (Forall (fun A => In A Phi) Gamma /\
    (match o with None => True | Some A => In A Phi end)) in Hroot.
  apply tree_within_node. split; [exact (proj1 Hroot)|].
  split; [exact (proj2 Hroot)|].
  assert (Hall : Forall (fun C =>
    (forall a, In a (tree_addresses C) ->
      Forall (fun A => In A Phi) (node_inputs C a) /\
      (match node_output C a with None => True | Some A => In A Phi end)) ->
    tree_within Phi C) ts).
  { clear H. induction ts as [|t ts IHts]; constructor; auto. }
  apply Forall_forall. intros t Ht.
  apply (proj1 (Forall_forall _ _) Hall t Ht).
  intros a Ha. apply In_nth_error in Ht. destruct Ht as [i Hi].
  assert (Hia : In (i :: a) (tree_addresses (Node Gamma o ts))).
  { apply tree_addresses_spec. apply tree_addresses_spec in Ha.
    destruct Ha as [u Hu]. exists u. cbn [subtree_at]. now rewrite Hi. }
  specialize (H (i :: a) Hia).
  unfold node_inputs, node_output in H. cbn [subtree_at] in H.
  rewrite Hi in H. exact H.
Qed.

Theorem tree_within_addresses : forall Phi C,
  tree_within Phi C <->
  (forall a, In a (tree_addresses C) ->
    Forall (fun A => In A Phi) (node_inputs C a) /\
    (match node_output C a with None => True | Some A => In A Phi end)).
Proof.
  intros Phi C. split; auto using tree_within_node_labels, tree_within_from_addresses.
Qed.

(** Embedding may add formulas in the target, so a vocabulary bound on
    that target also bounds every formula in the source. *)
Theorem homeomorphic_embedding_within : forall Phi B C,
  homeomorphic_embedding B C -> tree_within Phi C -> tree_within Phi B.
Proof.
  intros Phi B C [e HE] HC. apply tree_within_from_addresses.
  intros a Ha. destruct (embedding_vertices B C e HE a Ha) as [He [HG HO]].
  destruct (tree_within_node_labels Phi C HC (e a) He) as [HI Hout].
  split.
  - apply Forall_forall. intros A HA.
    apply (proj1 (Forall_forall _ _) HI). now apply HG.
  - unfold output_preserved in HO.
    destruct (node_output B a) as [A|]; [now rewrite HO in Hout|exact I].
Qed.

Print Assumptions homeomorphic_embedding_within.
