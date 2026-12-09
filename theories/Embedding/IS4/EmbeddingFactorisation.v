From Stdlib Require Import Lists.List.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Embedding.TreeAddresses
  IS4.Embedding.Embedding IS4.Embedding.EmbeddingComposition IS4.Embedding.OrderedEmbedding.
Import ListNotations.

(** If an embedding's vertices survive in an embedded restriction, its
    geometric conditions can be recovered in that restriction. Label
    preservation is stated separately: pruning must retain the formulas
    needed by the embedded basis element. *)
Theorem embedding_map_factorisation : forall B P Q e g h,
  embedding_map B P e -> embedding_map Q P g ->
  (forall a, In a (tree_addresses B) ->
    In (h a) (tree_addresses Q) /\
    incl (node_inputs B a) (node_inputs Q (h a)) /\ output_preserved B Q h a) ->
  (forall a, In a (tree_addresses B) -> g (h a)=e a) ->
  embedding_map B Q h.
Proof.
  intros B P Q e g h He Hg HV HC.
  pose proof (embedding_branching _ _ _ He) as Be.
  pose proof (embedding_branching _ _ _ Hg) as Bg.
  assert (Hvalid : forall a, In a (tree_addresses B) -> In (h a) (tree_addresses Q))
    by (intros a Ha; exact (proj1 (HV a Ha))).
  apply branching_embedding.
  - constructor.
    + exact HV.
    + intros a b Ha Hb Eq. eapply embedding_injective; [exact He|exact Ha|exact Hb|].
      rewrite <- (HC a Ha), <- (HC b Hb). now rewrite Eq.
    + intros a b Ha Hb.
      rewrite <- (branching_prefix _ _ _ Bg (h a) (h b) (Hvalid a Ha) (Hvalid b Hb)).
      rewrite (HC a Ha), (HC b Hb). exact (branching_prefix _ _ _ Be a b Ha Hb).
    + intros a b c Heb Hec Hneq v Hv Hw.
      pose proof (proj1 (tree_edges_spec B a b) Heb) as [Ha [Hb _]].
      pose proof (proj1 (tree_edges_spec B a c) Hec) as [_ [Hc _]].
      assert (Hvvalid : In v (tree_addresses Q)).
      { eapply tree_addresses_prefix_closed; [exact (proj2 Hv)|now apply Hvalid]. }
      assert (Hlift : forall x y, In x (tree_addresses B) -> In y (tree_addresses B) ->
        path_vertex (h x) (h y) v -> path_vertex (e x) (e y) (g v)).
      { intros x y Hx Hy [H1 H2].
        rewrite <- (HC x Hx), <- (HC y Hy). split.
        - eapply embedding_prefix; [exact Hg|exact Hvvalid|exact H1].
        - eapply embedding_prefix; [exact Hg|now apply Hvalid|exact H2]. }
      pose proof (branching_separate _ _ _ Be a b c Heb Hec Hneq (g v)
        (Hlift a b Ha Hb Hv) (Hlift a c Ha Hc Hw)) as Eq.
      eapply embedding_injective; [exact Hg|exact Hvvalid|now apply Hvalid|].
      now rewrite HC.
  - eapply embedding_injective; [exact Hg|apply Hvalid, tree_addresses_root|apply tree_addresses_root|].
    rewrite (HC [] (tree_addresses_root B)), (embedding_root _ _ _ He),
      (embedding_root _ _ _ Hg). reflexivity.
Qed.

Lemma finite_address_choice : forall (xs : list address) (R : address -> address -> Prop),
  (forall a, In a xs -> exists b, R a b) ->
  exists f, forall a, In a xs -> R a (f a).
Proof.
  intros xs. induction xs as [|x xs IH]; intros R HR.
  - exists (fun _=>[]). intros a Ha. contradiction.
  - destruct (HR x (or_introl eq_refl)) as [y Hy].
    destruct (IH R (fun a Ha=>HR a (or_intror Ha))) as [f Hf].
    exists (fun a=>if address_eq_dec a x then y else f a).
    intros a Ha. destruct (address_eq_dec a x) as [->|Hneq]; [exact Hy|].
    apply Hf. destruct Ha; [congruence|assumption].
Qed.

Corollary homeomorphic_embedding_factorisation : forall B P Q e g,
  embedding_map B P e -> embedding_map Q P g ->
  (forall a, In a (tree_addresses B) -> exists b,
    In b (tree_addresses Q) /\ g b=e a /\
    incl (node_inputs B a) (node_inputs Q b) /\
    (forall A, node_output B a=Some A -> node_output Q b=Some A)) ->
  homeomorphic_embedding B Q.
Proof.
  intros B P Q e g He Hg Hcover.
  destruct (finite_address_choice (tree_addresses B)
    (fun a b=>In b (tree_addresses Q) /\ g b=e a /\
      incl (node_inputs B a) (node_inputs Q b) /\
      (forall A, node_output B a=Some A -> node_output Q b=Some A)) Hcover)
    as [h Hh]. exists h. eapply embedding_map_factorisation; [exact He|exact Hg| |].
  - intros a Ha. destruct (Hh a Ha) as [Hb [Eq [Hi Ho]]].
    split; [exact Hb|]. split; [exact Hi|]. unfold output_preserved.
    destruct (node_output B a) eqn:HA; [now apply Ho|exact I].
  - intros a Ha. exact (proj1 (proj2 (Hh a Ha))).
Qed.

Print Assumptions embedding_map_factorisation.
Print Assumptions homeomorphic_embedding_factorisation.
