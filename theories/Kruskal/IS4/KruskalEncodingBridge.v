From Stdlib Require Import Lists.List Bool.Bool.
From KruskalTrees Require Import ltree.
From KruskalHigmanProp Require Import list_embed.
From KruskalThmProp Require Import ltree_embed.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Subformula IS4.Embedding.Embedding IS4.Embedding.OrderedEmbedding IS4.Kruskal.KruskalEncoding.
Import ListNotations.

Section EncodingBridge.
  Variable Phi : list formula.
  Variable normalize : list formula -> list formula.

  (** This is the only property of finite-set normalization used by the
      geometric bridge. In particular, the library's equality of labels
      implies the input inclusion required by Piazza's embedding. *)
  Hypothesis normalize_sound : forall Gamma Delta,
    Forall (fun A => In A Phi) Gamma ->
    normalize Gamma = normalize Delta -> incl Gamma Delta.

  Definition encoding_lift (s t : ltree kruskal_label) : Prop :=
    forall b c S T,
      s = kruskal_encode normalize b S ->
      t = kruskal_encode normalize c T ->
      tree_within Phi S -> tree_within Phi T ->
      descendant_embedding S T /\
      (b = true -> c = true /\ homeomorphic_embedding S T).

  Lemma encoding_forest : forall l m,
    list_embed encoding_lift l m ->
    forall ts us,
      l = map (kruskal_encode normalize false) ts ->
      m = map (kruskal_encode normalize false) us ->
      Forall (tree_within Phi) ts -> Forall (tree_within Phi) us ->
      ordered_forest_embedding ts us.
  Proof.
    intros l m H. induction H as
      [|s l t m Hst Hlm IH|l t m Hlm IH].
    - intros [|S ts] [|T us] E F HS HT; cbn in E, F;
        try discriminate; constructor.
    - intros [|S ts] [|T us] E F HS HT; cbn in E, F;
        try discriminate.
      inversion E; inversion F; subst.
      inversion HS as [|S' ts' HSW Hts]; subst.
      inversion HT as [|T' us' HTW Hus]; subst.
      apply ofe_match.
      + exact (proj1 (Hst false false S T eq_refl eq_refl HSW HTW)).
      + eapply IH; eauto.
    - intros ts [|T us] E F HS HT; cbn in F; try discriminate.
      inversion F; subst. inversion HT; subst.
      apply ofe_skip. eapply IH; eauto.
  Qed.

  Lemma kruskal_encoding_lift : forall s t,
    ltree_homeo_embed eq s t -> encoding_lift s t.
  Proof.
    intros s t H. induction H using ltree_homeo_embed_ind.
    - intros b c S [Gamma o ts] ES ET HS HT.
      cbn in ET. inversion ET; subst.
      apply in_map_iff in H. destruct H as [T [ETchild HTin]].
      apply tree_within_node in HT. destruct HT as [_ [_ HT]].
      apply Forall_forall with (x := T) in HT; [|exact HTin].
      destruct (IHltree_homeo_embed b false S T eq_refl (eq_sym ETchild) HS HT)
        as [HD HM].
      split.
      + eapply descendant_embedding_child; eauto.
      + intros Hb. destruct (HM Hb) as [HC _]. discriminate.
    - intros b c [Gamma o ts] [Delta p us] ES ET HS HT.
      cbn in ES, ET. inversion ES; inversion ET; subst.
      assert (Hmark : b = c) by congruence.
      assert (Hinputs : normalize Gamma = normalize Delta) by congruence.
      assert (Houtput : o = p) by congruence. subst c p.
      apply tree_within_node in HS, HT.
      destruct HS as [HS [_ Hts]]. destruct HT as [_ [_ Hus]].
      assert (HE : homeomorphic_embedding
          (Node Gamma o ts) (Node Delta o us)).
      { apply ordered_embedding_node.
        - eapply normalize_sound; eauto.
        - auto.
        - eapply encoding_forest; eauto. }
      split.
      + exists Hole, (Node Delta o us). auto.
      + auto.
  Qed.

  Theorem kruskal_encoding_bridge : forall S T,
    tree_within Phi S -> tree_within Phi T ->
    ltree_homeo_embed eq
      (kruskal_encode normalize true S) (kruskal_encode normalize true T) ->
    homeomorphic_embedding S T.
  Proof.
    intros S T HS HT H.
    pose proof (kruskal_encoding_lift _ _ H true true S T
      eq_refl eq_refl HS HT) as [_ HM].
    exact (proj2 (HM eq_refl)).
  Qed.
End EncodingBridge.
