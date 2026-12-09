From Stdlib Require Import Lists.List.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Embedding.TreeAddresses IS4.Embedding.Embedding IS4.Decidability.Pruning.MarkedPruning IS4.Decidability.Pruning.MarkedPruningSets
  IS4.Decidability.Pruning.MarkedPruningFactorisation IS4.Decidability.Pruning.PremiseOrigins IS4.Decidability.Pruning.FiniteSupportMarks.
Import ListNotations.

(** Each premise has its own origin map and its own chosen embedding.
    The common conclusion marking only has to cover their inherited image
    vertices. Fresh modal vertices are automatically protected. *)
Theorem covered_premises_pruning : forall origins images Bs Ps,
  covered_premises origins images Bs Ps ->
  forall marked Qs,
    incl images marked ->
    premises_pruned origins (mark_addresses marked) Ps Qs ->
    Forall2 homeomorphic_embedding Bs Qs.
Proof.
  intros origins images Bs Ps HC.
  induction HC as [images|origin origins images B Bs P Ps e HE HI HT IH];
    intros marked Qs Hin HP; inversion HP; subst.
  - constructor.
  - constructor.
    + eapply prune_marked_preserves_embedding with
        (e := e) (mark := origin_mark origin (mark_addresses marked))
        (select := keep_all_inputs).
      * exact HE.
      * apply keep_all_inputs_incl.
      * intros a Ha. unfold origin_mark.
        destruct (origin (e a)) as [b|] eqn:E; [|reflexivity].
        apply mark_addresses_spec, Hin. eapply HI; eassumption.
      * intros a Ha. rewrite keep_all_inputs_eq.
        exact (proj1 (proj2 (embedding_vertices _ _ _ HE a Ha))).
      * eassumption.
    + eapply IH; eassumption.
Qed.

Lemma sequent_embeddings_underlying : forall Bs Ps,
  Forall2 sequent_embedding Bs Ps -> Forall2 homeomorphic_embedding Bs Ps.
Proof. intros Bs Ps H. induction H; constructor; auto. exact (proj2 (proj2 H)). Qed.

Lemma sequent_embeddings_full_sources : forall Bs Ps,
  Forall2 sequent_embedding Bs Ps -> Forall full Bs.
Proof. intros Bs Ps H. induction H; constructor; auto. exact (proj1 H). Qed.

Lemma full_homeomorphic_premises : forall Bs Qs,
  Forall full Bs -> Forall full Qs -> Forall2 homeomorphic_embedding Bs Qs ->
  Forall2 sequent_embedding Bs Qs.
Proof.
  intros Bs Qs HB HQ HE. induction HE; inversion HB; inversion HQ; subst;
    constructor; auto. split; [assumption|]. split; assumption.
Qed.

Print Assumptions covered_premises_pruning.
