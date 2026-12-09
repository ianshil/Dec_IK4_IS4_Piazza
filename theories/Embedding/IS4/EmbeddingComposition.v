From Stdlib Require Import Lists.List Arith.PeanoNat Lia Classes.RelationClasses.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Embedding.TreeAddresses IS4.Embedding.Embedding IS4.Embedding.EmbeddingDecision.
Import ListNotations.

Lemma prefix_nil : forall a, address_prefix [] a.
Proof. intro a. now exists a. Qed.
Lemma prefix_cons_iff : forall i j a b,
  address_prefix (i::a) (j::b) <-> i=j /\ address_prefix a b.
Proof.
  intros i j a b. split.
  - intros [p H]. inversion H; subst. split; auto. now exists p.
  - intros [-> [p ->]]. now exists p.
Qed.
Lemma prefix_comparable : forall c a b,
  address_prefix a c -> address_prefix b c ->
  address_prefix a b \/ address_prefix b a.
Proof.
  induction c as [|i c IH]; intros a b HA HB; destruct a as [|j a], b as [|k b];
    try (left; apply prefix_nil); try (right; apply prefix_nil).
  - destruct HA as [p H]. discriminate.
  - apply prefix_cons_iff in HA, HB. destruct HA as [-> HA], HB as [-> HB].
    destruct (IH a b HA HB); [left|right]; apply prefix_cons_iff; auto.
Qed.

Lemma reaches_target_valid : forall S a b,
  address_reaches S a b -> In b (tree_addresses S).
Proof. intros S a b H. induction H; assumption. Qed.

Lemma embedding_prefix : forall S T f a b,
  embedding_map S T f -> In b (tree_addresses S) -> address_prefix a b ->
  address_prefix (f a) (f b).
Proof.
  intros S T f a b HE HB HP. apply prefix_address_reaches with (t:=S) in HP; auto.
  clear HB. induction HP; [apply prefix_refl|].
  pose proof (embedding_edges _ _ _ HE _ H) as [Hpre _].
  eapply prefix_trans; eassumption.
Qed.
Lemma embedding_strict_prefix : forall S T f a b,
  embedding_map S T f -> In b (tree_addresses S) -> strict_prefix a b ->
  strict_prefix (f a) (f b).
Proof.
  intros S T f a b HE HB [HP HN]. split.
  - eapply embedding_prefix; eassumption.
  - intro H. apply HN. eapply embedding_injective; eauto.
    eapply tree_addresses_prefix_closed; eassumption.
Qed.

(** Every vertex on an expanded path lies on the image of one original
    edge, except for the degenerate path consisting of a single vertex. *)
Lemma embedding_path_cover : forall S T f a b,
  embedding_map S T f -> address_reaches S a b -> forall v,
  path_vertex (f a) (f b) v ->
  (a=b /\ v=f a) \/ exists e, In e (tree_edges S) /\
    path_vertex a b (fst e) /\ path_vertex a b (snd e) /\
    path_vertex (f (fst e)) (f (snd e)) v.
Proof.
  intros S T f a b HE HR. induction HR as [a Ha|a b c Hedge Hbc IH]; intros v HV.
  - left. split; [reflexivity|]. destruct HV. now apply prefix_antisym.
  - pose proof (tree_edges_spec S a b) as Hspec.
    apply Hspec in Hedge. destruct Hedge as [Ha [Hb [Hab Hlen]]].
    pose proof (address_reaches_prefix _ _ _ Hbc) as Hbcpre.
    assert (Hgc : address_prefix (f b) (f c)).
    { eapply embedding_prefix; [exact HE| |exact Hbcpre].
      eapply reaches_target_valid; exact Hbc. }
    destruct (prefix_dec v (f b)) as [Hvb|Hvb].
    + right. exists (a,b). simpl. repeat split.
      * apply tree_edges_spec. exact (conj Ha (conj Hb (conj Hab Hlen))).
      * apply prefix_refl.
      * eapply prefix_trans; eassumption.
      * exact Hab.
      * exact Hbcpre.
      * exact (proj1 HV).
      * exact Hvb.
    + assert (Hbv : address_prefix (f b) v).
      { destruct (prefix_comparable (f c) v (f b) (proj2 HV) Hgc); tauto. }
      destruct (IH v (conj Hbv (proj2 HV))) as [[E EV]|[e [He [H1 [H2 H3]]]]].
      * subst v. exfalso. apply Hvb, prefix_refl.
      * right. exists e. split; [exact He|]. split.
        -- split; [eapply prefix_trans; [exact Hab|exact (proj1 H1)]|exact (proj2 H1)].
        -- split; [|exact H3]. split; [eapply prefix_trans; [exact Hab|exact (proj1 H2)]|exact (proj2 H2)].
Qed.

Lemma embedding_image_on_path : forall S T f a b u,
  embedding_map S T f -> In b (tree_addresses S) -> In u (tree_addresses S) ->
  address_prefix a b -> path_vertex (f a) (f b) (f u) -> path_vertex a b u.
Proof.
  intros S T f a b u HE HB HU HP HV.
  pose proof (tree_addresses_prefix_closed _ _ _ HP HB) as HA.
  destruct (embedding_path_cover S T f a b HE (prefix_address_reaches _ _ _ HB HP)
    (f u) HV) as [[E HEq]|[[c d] [Hedge [Hc [Hd Hv]]]]].
  - assert (u=a) by (eapply embedding_injective; eauto). subst. split; apply prefix_refl.
  - pose proof (proj1 (tree_edges_spec S c d) Hedge) as [HC [HD _]]. simpl in *.
    destruct (address_eq_dec u c) as [->|Huc]; [exact Hc|].
    destruct (address_eq_dec u d) as [->|Hud]; [exact Hd|].
    exfalso. apply (embedding_internal _ _ _ HE (c,d) Hedge u HU).
    simpl. split; split.
    + exact (proj1 Hv).
    + intro E. apply Huc. eapply embedding_injective; eauto using eq_sym.
    + exact (proj2 Hv).
    + intro E. apply Hud. eapply embedding_injective; eauto.
Qed.

Lemma common_endpoints_unique : forall e d x y,
  address_edge (fst e) (snd e) -> address_edge (fst d) (snd d) -> e<>d ->
  shared_endpoint_image (fun a => a) e d x ->
  shared_endpoint_image (fun a => a) e d y -> x=y.
Proof.
  intros [a b] [c d] x y [_ H1] [_ H2] Hneq HX HY.
  unfold shared_endpoint_image in *. simpl in *.
  destruct HX as [[[H|H] ->]|[[H|H] ->]],
    HY as [[[K|K] ->]|[[K|K] ->]]; subst; try reflexivity;
    try (exfalso; apply Hneq; reflexivity); exfalso; lia.
Qed.

Lemma shared_endpoint_preimage : forall f e d v,
  shared_endpoint_image f e d v ->
  exists u, shared_endpoint_image (fun a => a) e d u /\ v=f u.
Proof.
  intros f [a b] [c d] v H. unfold shared_endpoint_image in *. simpl in *.
  destruct H as [H|H]; [exists a|exists b]; intuition.
Qed.

Theorem embedding_map_compose : forall S T U f g,
  embedding_map S T f -> embedding_map T U g ->
  embedding_map S U (fun a => g (f a)).
Proof.
  intros S T U f g HF HG.
  assert (VF : forall a, In a (tree_addresses S) -> In (f a) (tree_addresses T))
    by (intros a Ha; exact (proj1 (embedding_vertices _ _ _ HF a Ha))).
  constructor.
  - intros a Ha. destruct (embedding_vertices _ _ _ HF a Ha) as [Hfa [HI HO]].
    destruct (embedding_vertices _ _ _ HG (f a) Hfa) as [Hga [HJ HP]].
    split; [exact Hga|]. split; [eapply incl_tran; eassumption|].
    unfold output_preserved in *. destruct (node_output S a); auto. now rewrite HO in HP.
  - intros a b Ha Hb H. eapply embedding_injective; [exact HF|exact Ha|exact Hb|].
    eapply embedding_injective; eauto.
  - rewrite (embedding_root _ _ _ HF), (embedding_root _ _ _ HG). reflexivity.
  - intros [a b] He. pose proof (proj1 (tree_edges_spec S a b) He) as [Ha [Hb _]].
    eapply embedding_strict_prefix; [exact HG|now apply VF|]. exact (embedding_edges _ _ _ HF _ He).
  - intros [a b] [c d] He Hd Hneq v Hv. simpl.
    pose proof (proj1 (tree_edges_spec S a b) He) as [Ha [Hb Hegeom]].
    pose proof (proj1 (tree_edges_spec S c d) Hd) as [Hc [Hd' Hdgeom]].
    pose proof (embedding_edges _ _ _ HF _ He) as [Hab Hnab].
    pose proof (embedding_edges _ _ _ HF _ Hd) as [Hcd Hncd]. simpl in *.
    pose proof (embedding_prefix T U g (f a) (f b) HG (VF b Hb) Hab) as Gab.
    pose proof (embedding_prefix T U g (f c) (f d) HG (VF d Hd') Hcd) as Gcd.
    split.
    + intros [Hpv Hqv].
      destruct (embedding_path_cover T U g (f a) (f b) HG
        (prefix_address_reaches _ _ _ (VF b Hb) Hab) v Hpv)
        as [[E _]|[e [Hedge [He1 [He2 Hve]]]]]; [contradiction|].
      destruct (embedding_path_cover T U g (f c) (f d) HG
        (prefix_address_reaches _ _ _ (VF d Hd') Hcd) v Hqv)
        as [[E _]|[q [Hqedge [Hq1 [Hq2 Hvq]]]]]; [contradiction|].
      assert (common : forall w, In w (tree_addresses T) ->
        path_vertex (f a) (f b) w -> path_vertex (f c) (f d) w ->
        shared_endpoint_image f (a,b) (c,d) w).
      { intros w Hw H1 H2. apply (proj1 (embedding_intersections _ _ _ HF _ _ He Hd Hneq w Hw)). auto. }
      destruct (edge_eq_dec e q) as [E|E].
      * subst q. destruct e as [x y].
        pose proof (proj1 (tree_edges_spec T x y) Hedge) as [Hx [Hy Hxy]].
        destruct (shared_endpoint_preimage _ _ _ _ (common x Hx He1 Hq1)) as [i [Hi Hxi]].
        destruct (shared_endpoint_preimage _ _ _ _ (common y Hy He2 Hq2)) as [j [Hj Hyj]].
        assert (i=j) by (exact (common_endpoints_unique (a,b) (c,d) i j Hegeom Hdgeom Hneq Hi Hj)).
        assert (Hsame : x=y) by congruence. exfalso. exact (proj2 (edge_strict _ _ Hxy) Hsame).
      * pose proof (proj1 (embedding_intersections _ _ _ HG _ _ Hedge Hqedge E v Hv)
          (conj Hve Hvq)) as Hshared.
        destruct (shared_endpoint_preimage _ _ _ _ Hshared) as [w [Hw ->]].
        assert (HW : In w (tree_addresses T) /\
          path_vertex (f a) (f b) w /\ path_vertex (f c) (f d) w).
        { destruct e as [x y], q as [z r].
          apply tree_edges_spec in Hedge, Hqedge.
          unfold shared_endpoint_image in Hw. simpl in *.
          destruct Hw as [[[H|H] ->]|[[H|H] ->]]; subst; tauto. }
        destruct HW as [Hvalid [H1 H2]]. specialize (common w Hvalid H1 H2).
        unfold shared_endpoint_image in *. simpl in *. destruct common as [H|H];
          [left|right]; destruct H as [H ->]; auto.
    + unfold shared_endpoint_image. simpl. intros [[[E|E] ->]|[[E|E] ->]]; subst;
        unfold path_vertex; repeat split; auto using prefix_refl.
  - intros [a b] He u Hu Hbad. simpl in Hbad.
    pose proof (proj1 (tree_edges_spec S a b) He) as [Ha [Hb _]].
    pose proof (embedding_edges _ _ _ HF _ He) as [Hab _].
    pose proof (embedding_image_on_path T U g (f a) (f b) (f u) HG
      (VF b Hb) (VF u Hu) Hab (conj (proj1 (proj1 Hbad)) (proj1 (proj2 Hbad)))) as HP.
    apply (embedding_internal _ _ _ HF (a,b) He u Hu). simpl.
    destruct Hbad as [[_ H1] [_ H2]]. split; split.
    + exact (proj1 HP).
    + congruence.
    + exact (proj2 HP).
    + congruence.
Qed.

Theorem homeomorphic_embedding_trans : forall S T U,
  homeomorphic_embedding S T -> homeomorphic_embedding T U -> homeomorphic_embedding S U.
Proof.
  intros S T U [f HF] [g HG]. exists (fun a => g (f a)).
  now apply embedding_map_compose with (T:=T).
Qed.
Corollary sequent_embedding_trans : forall S T U,
  sequent_embedding S T -> sequent_embedding T U -> sequent_embedding S U.
Proof.
  intros S T U [HS [_ HF]] [_ [HU HG]]. repeat split; auto.
  eapply homeomorphic_embedding_trans; eassumption.
Qed.

Global Instance homeomorphic_embedding_preorder : PreOrder homeomorphic_embedding.
Proof.
  constructor.
  - exact homeomorphic_embedding_refl.
  - exact homeomorphic_embedding_trans.
Qed.

Print Assumptions embedding_map_compose.
Print Assumptions homeomorphic_embedding_preorder.
