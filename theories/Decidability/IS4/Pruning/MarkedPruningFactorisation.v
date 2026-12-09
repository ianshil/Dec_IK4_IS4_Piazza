From Stdlib Require Import Lists.List.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Embedding.TreeAddresses IS4.Embedding.Embedding IS4.Decidability.Pruning.MarkedPruning IS4.Decidability.Pruning.MarkedPruningEmbedding
  IS4.Embedding.EmbeddingFactorisation.
Import ListNotations.

(** Protecting an embedding's image and the inputs it needs lets it factor
    through the reduced hull. Branching points retained by the pruning
    algorithm preserve the full path-disjointness requirements. *)
Theorem prune_marked_preserves_embedding : forall B C D e mark select,
  embedding_map B C e ->
  (forall a Gamma, incl (select a Gamma) Gamma) ->
  (forall a, In a (tree_addresses B) -> mark (e a) = true) ->
  (forall a, In a (tree_addresses B) ->
    incl (node_inputs B a) (select (e a) (node_inputs C (e a)))) ->
  prune_marked mark select C = Some D -> homeomorphic_embedding B D.
Proof.
  intros B C D e mark select HE HS HM HI HP.
  assert (Hroot : mark [] = true).
  { rewrite <- (embedding_root _ _ _ HE). apply HM, tree_addresses_root. }
  destruct (prune_marked_embedding_map mark select C D HS Hroot HP)
    as [g [HG HC]].
  eapply homeomorphic_embedding_factorisation; [exact HE|exact HG|].
  intros a Ha.
  pose proof (embedding_vertices _ _ _ HE a Ha) as [HV [_ HO]].
  destruct (HC (e a) HV (HM a Ha)) as [b [Hb [Hgb [Hinputs Houtput]]]].
  exists b. split; [exact Hb|]. split; [exact Hgb|]. split.
  - rewrite Hinputs. now apply HI.
  - intros A HA. rewrite Houtput. unfold output_preserved in HO.
    now rewrite HA in HO.
Qed.

Print Assumptions prune_marked_preserves_embedding.
