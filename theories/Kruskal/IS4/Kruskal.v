From Stdlib Require Import Lists.List Lia.
From KruskalTrees Require Import ltree.
From KruskalAfProp Require Export almost_full.
From KruskalThmProp Require Import ltree_embed kruskal_theorems.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Subformula IS4.Embedding.Embedding IS4.Kruskal.KruskalEncoding IS4.Kruskal.FiniteKruskalLabels
  IS4.Kruskal.KruskalEncodingBridge.
Import ListNotations.

(** Restricted almost-fullness is an inductive, constructive strengthening
    of the infinite-sequence formulation. Keep it as the primary interface
    so that subsequent termination proofs can use its induction principle. *)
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
    At a lift step, apply the induction hypothesis to the tail sequence. *)
Lemma almost_full_good_pair : forall (X : Type) (P : X -> Prop) R,
  afs P R -> forall s : nat -> X,
  (forall n, P (s n)) -> exists i j, i < j /\ R (s i) (s j).
Proof.
  intros X P R H. induction H as [R HR|R HR IH]; intros s Hs.
  - exists 0, 1. split; [lia|auto].
  - destruct (IH (s 0) (Hs 0) (fun n => s (S n)) (fun n => Hs (S n)))
      as [i [j [Hij [HijR|H0i]]]].
    + exists (S i), (S j). split; [lia|exact HijR].
    + exists 0, (S i). split; [lia|exact H0i].
Qed.

(** Piazza's finite-vocabulary version of Kruskal, for the exact geometric
    relation (including its root, injectivity and disjointness requirements). *)
Theorem finite_vocabulary_kruskal : forall Phi (s : nat -> tree),
  (forall n, tree_within Phi (s n)) ->
  exists i j, i < j /\ homeomorphic_embedding (s i) (s j).
Proof.
  intros Phi s Hs. eapply almost_full_good_pair;
    [apply homeomorphic_embedding_almost_full|exact Hs].
Qed.

Theorem finite_sequent_kruskal : forall Phi (s : nat -> tree),
  (forall n, tree_within Phi (s n)) -> (forall n, full (s n)) ->
  exists i j, i < j /\ sequent_embedding (s i) (s j).
Proof.
  intros Phi s Hs HF. eapply almost_full_good_pair;
    [apply sequent_embedding_almost_full|intro n; split; auto].
Qed.

Corollary subformula_sequent_kruskal : forall A (s : nat -> tree),
  (forall n, tree_within (vocabulary A) (s n)) ->
  (forall n, full (s n)) ->
  exists i j, i < j /\ sequent_embedding (s i) (s j).
Proof. intros A. apply finite_sequent_kruskal. Qed.
