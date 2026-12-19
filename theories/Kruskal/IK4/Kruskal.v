From Stdlib Require Import Lists.List Lia.
From KruskalTrees Require Import ltree.
From KruskalAfProp Require Export almost_full.
From KruskalThmProp Require Import ltree_embed kruskal_theorems.
From IK4 Require Import Foundations.Syntax.
From IK4 Require Import Nested.NestedSequents Nested.Subformula Embedding.Embedding Kruskal.KruskalEncoding Kruskal.FiniteKruskalLabels
  Kruskal.KruskalEncodingBridge.
Import ListNotations.

(** Restricted almost-fullness is an inductive, constructive strengthening
    of the infinite-sequence formulation. Keep it as the primary interface
    so that subsequent termination proofs can use its induction principle. 

    DLW: this is where homeomorphic_embedding_almost_full is applied via
         a (relational) morphism, kruskal_encode
    *)
Theorem homeomorphic_embedding_almost_full : forall Phi,
  afs (tree_within Phi) homeomorphic_embedding.
Proof.
  intro Phi.
  eapply afs_rel_morph with
    (P := ltree_fall (fun label _ => In label (kruskal_alphabet Phi)))
    (R := ltree_homeo_embed eq)
    (f := fun encoded t =>
      encoded = kruskal_encode (normalize_inputs Phi) true t).
  - intros t Ht. exists (kruskal_encode (normalize_inputs Phi) true t).
    split; [now apply kruskal_encode_within|reflexivity].
  - intros a b s t Ha Hb Hs Ht -> -> HE.
    eapply kruskal_encoding_bridge; eauto using normalize_inputs_sound.
  - apply afs_ltree_homeo_embed, kruskal_alphabet_almost_full.
Qed.

Definition finite_sequent (Phi : list formula) (t : tree) : Prop :=
  tree_within Phi t /\ full t.

Theorem sequent_embedding_almost_full : forall Phi,
  afs (finite_sequent Phi) sequent_embedding.
Proof.
  intro Phi. eapply afs_mono with
    (P := tree_within Phi) (R := homeomorphic_embedding).
  - intros t [Ht _]. exact Ht.
  - intros s t [_ Hs] [_ Ht] HE. split; [exact Hs|].
    split; assumption.
  - apply homeomorphic_embedding_almost_full.
Qed.

(** No choice principle is needed to obtain an increasing pair of indices.
    At a lift step, apply the induction hypothesis to the tail sequence. 
    
    DLW: this is a direct consequence of af_recursion in KruskalAfProp.almost_full 
         and called the sequential characterization in the paper 
          "Constructive Substitutes for König's lemma" DLW 2024 *)
Lemma almost_full_good_pair : forall (X : Type) (P : X -> Prop) R,
  afs P R -> forall s : nat -> X,
  (forall n, P (s n)) -> exists i j, i < j /\ R (s i) (s j).
Proof.
  intros X P R HR%afs_af_sub_rel s Hs.
  destruct af_recursion
    with (1 := HR) (f := fun n => exist _ (s n) (Hs n))
    as (? & ? & ? & [] & H); simpl in H; eauto.
Qed.

#[local] Hint Resolve homeomorphic_embedding_almost_full : core.

(** Piazza's finite-vocabulary version of Kruskal, for the exact geometric
    relation (including its root, injectivity and disjointness requirements). *)
Theorem finite_vocabulary_kruskal : forall Phi (s : nat -> tree),
  (forall n, tree_within Phi (s n)) ->
  exists i j, i < j /\ homeomorphic_embedding (s i) (s j).
Proof. intros; eauto using almost_full_good_pair. Qed.

#[local] Hint Resolve sequent_embedding_almost_full : core.

Theorem finite_sequent_kruskal : forall Phi (s : nat -> tree),
  (forall n, tree_within Phi (s n)) -> (forall n, full (s n)) ->
  exists i j, i < j /\ sequent_embedding (s i) (s j).
Proof.
  intros.
  eapply almost_full_good_pair; eauto.
  now split.
Qed.

Corollary subformula_sequent_kruskal : forall A (s : nat -> tree),
  (forall n, tree_within (vocabulary A) (s n)) ->
  (forall n, full (s n)) ->
  exists i j, i < j /\ sequent_embedding (s i) (s j).
Proof. intro; apply finite_sequent_kruskal. Qed.
