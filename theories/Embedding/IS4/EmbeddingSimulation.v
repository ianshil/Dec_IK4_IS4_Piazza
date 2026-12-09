From Stdlib Require Import Lists.List.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus IS4.Embedding.TreeAddresses
  IS4.Embedding.Embedding IS4.Nested.NestedSimulation IS4.Nested.NestedSimulationProof.
Import ListNotations.

(** Convert concrete address lookup into the context presentation used by
    the calculus. A non-root lookup always gives a strict context. *)
Lemma subtree_at_context : forall p T U,
  subtree_at T p = Some U ->
  exists c, T = fill c U /\ (p<>[] -> strict_context c).
Proof.
  induction p as [|i p IH]; intros [G o ts] U H.
  - simpl in H. inversion H; subst. exists Hole. split; [reflexivity|tauto].
  - simpl in H. destruct (nth_error ts i) as [s|] eqn:Hs; [|discriminate].
    destruct (IH s U H) as [c [Hc _]].
    destruct (nth_error_split _ _ Hs) as [before [after [Hts _]]].
    exists (Under G o before c after). split.
    + simpl. now rewrite Hts, Hc.
    + intros _. discriminate.
Qed.

Lemma strict_descendant_context : forall T a b U V,
  strict_prefix a b -> subtree_at T a = Some U -> subtree_at T b = Some V ->
  exists c, strict_context c /\ U = fill c V.
Proof.
  intros T a b U V [[p Hb] Hneq] HU HV.
  assert (Hp : p<>[]).
  { intro H. subst p. rewrite app_nil_r in Hb. congruence. }
  rewrite Hb, subtree_at_append, HU in HV.
  destruct (subtree_at_context p U V HV) as [c [Hc Hstrict]].
  exists c. split; auto.
Qed.

Lemma embedding_child_induction : forall (P : tree -> Prop) ts,
  list_all@{Prop; _ _} tree P ts -> forall s, In s ts -> P s.
Proof.
  intros P ts H. induction H; intros s Hs; simpl in Hs; [contradiction|].
  destruct Hs; subst; auto.
Qed.

(** Keep the original global map while descending through the source tree.
    A source child maps somewhere strictly below the current target image,
    so address lookup supplies exactly the context required by simulation. *)
Lemma embedding_map_subtree_simulation : forall s S T f a t,
  embedding_map S T f -> subtree_at S a = Some s -> subtree_at T (f a) = Some t ->
  tree_simulation s t.
Proof.
  induction s as [G o ts IH]. intros S T f a [D p us] HE HS HT.
  assert (Ha : In a (tree_addresses S)) by (apply tree_addresses_spec; exists (Node G o ts); exact HS).
  destruct (embedding_vertices _ _ _ HE a Ha) as [Hfa [HG HO]].
  unfold node_inputs in HG. rewrite HS, HT in HG.
  unfold output_preserved, node_output in HO. rewrite HS, HT in HO.
  apply simulation_node; [exact HG| |].
  - intros A HA. subst o. exact HO.
  - apply Forall_forall. intros u Hu.
    pose proof (embedding_child_induction _ _ IH u Hu) as IHu.
    destruct (In_nth_error ts u Hu) as [i Hi].
    assert (Hchild : subtree_at S (a++[i]) = Some u).
    { rewrite subtree_at_append, HS. simpl. now rewrite Hi. }
    assert (Hac : In (a++[i]) (tree_addresses S)).
    { apply tree_addresses_spec. now exists u. }
    assert (Hedge : In (a,a++[i]) (tree_edges S)).
    { apply tree_edges_spec. repeat split; auto.
      - now exists [i].
      - rewrite length_app. simpl. apply PeanoNat.Nat.add_1_r. }
    pose proof (embedding_edges _ _ _ HE _ Hedge) as Hpath.
    destruct (embedding_vertices _ _ _ HE _ Hac) as [Hfu _].
    apply tree_addresses_spec in Hfu. destruct Hfu as [v Hv].
    destruct (strict_descendant_context T (f a) (f (a++[i]))
      (Node D p us) v Hpath HT Hv) as [c [Hstrict Hc]].
    exists c, v. repeat split; auto using reflexive_context_all.
    exact (IHu S T f (a++[i]) v HE Hchild Hv).
Qed.

Theorem embedding_map_simulation : forall S T f,
  embedding_map S T f -> tree_simulation S T.
Proof.
  intros S T f H. eapply embedding_map_subtree_simulation with (a:=[]); [exact H|reflexivity|].
  rewrite (embedding_root _ _ _ H). reflexivity.
Qed.

Theorem homeomorphic_embedding_simulation : forall S T,
  homeomorphic_embedding S T -> tree_simulation S T.
Proof. intros S T [f H]. now apply (embedding_map_simulation S T f). Qed.

(** Exact proof height is preserved. Fullness of the target is essential:
    the embedding relation also admits fragments, whereas derivations in
    the original calculus always have exactly one output. *)
Theorem derivation_embedding : forall S h,
  derivation S h -> forall T, homeomorphic_embedding S T -> full T ->
  inhabited (derivation T h).
Proof.
  intros S h d T HE HT. apply (derivation_simulation S h d T); [|exact HT].
  now apply homeomorphic_embedding_simulation.
Qed.

Corollary derivation_sequent_embedding : forall S T h,
  sequent_embedding S T -> derivation S h -> inhabited (derivation T h).
Proof.
  intros S T h [_ [HT HE]] d. exact (derivation_embedding S h d T HE HT).
Qed.

Theorem provable_embedding : forall S T,
  homeomorphic_embedding S T -> full T -> provable S -> provable T.
Proof.
  intros S T HE HT [h [d]]. exists h. exact (derivation_embedding S h d T HE HT).
Qed.

Corollary provable_sequent_embedding : forall S T,
  sequent_embedding S T -> provable S -> provable T.
Proof. intros S T [_ [HT HE]]. now apply provable_embedding. Qed.

Print Assumptions homeomorphic_embedding_simulation.
Print Assumptions derivation_embedding.
Print Assumptions provable_sequent_embedding.

(** Reflexivity changes propagation and the auxiliary proof simulation;
    the Kruskal embedding still never identifies the ends of an edge. *)
Example homeomorphic_embedding_rejects_edge_collapse :
  ~ homeomorphic_embedding (Node [] None [input_leaf []]) (input_leaf []).
Proof.
  intros [f HE].
  assert (Hchild : In [0] (tree_addresses (Node [] None [input_leaf []])))
    by (simpl; auto).
  destruct (embedding_vertices _ _ _ HE [0] Hchild) as [Hv _].
  assert (Hf : f [0] = []) by (simpl in Hv; intuition congruence).
  assert (Hroot : In [] (tree_addresses (Node [] None [input_leaf []])))
    by (simpl; auto).
  assert (E : [] = [0]).
  { eapply embedding_injective; [exact HE |exact Hroot |exact Hchild |].
    rewrite (embedding_root _ _ _ HE), Hf. reflexivity. }
  discriminate E.
Qed.

Print Assumptions homeomorphic_embedding_rejects_edge_collapse.
