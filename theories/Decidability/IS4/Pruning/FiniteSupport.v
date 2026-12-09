From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus IS4.Nested.Subformula IS4.Embedding.TreeAddresses IS4.Embedding.Embedding
  IS4.Embedding.EmbeddingComposition IS4.Embedding.EmbeddingDisplay IS4.Embedding.EmbeddingVocabulary
  IS4.Decidability.Pruning.MarkedPruning IS4.Decidability.Pruning.MarkedPruningSets IS4.Decidability.Pruning.MarkedPruningEmbedding IS4.Decidability.Pruning.RulePruning
  IS4.Decidability.Pruning.RuleRestrictionTrace IS4.Decidability.Pruning.PremiseOrigins IS4.Decidability.Pruning.FiniteSupportMarks
  IS4.Decidability.Pruning.PremisePruningTrace IS4.Decidability.Pruning.PremiseEmbeddingTransport.
Import ListNotations.

Definition basis_nodes (Bs : list tree) : nat :=
  fold_right (fun B n => nodes B + n) 0 Bs.

Definition finite_support_bound (r : rule_name) (Bs : list tree) : nat :=
  2 * (rule_active_bound r + 2 + basis_nodes Bs) - 1.

(** Protect the root and output independently of the active sites and
    inherited basis images. Repetitions only make the upper bound looser. *)
Definition support_marks (out : address) (sites : list rule_site)
    (images : list address) : list address :=
  [] :: out :: (map fst sites ++ images).

Lemma support_marks_images : forall out sites images,
  incl images (support_marks out sites images).
Proof.
  intros out sites images a Ha. right. right. apply in_or_app. now right.
Qed.

Lemma support_marks_sites : forall out sites images,
  Forall (keeps_rule_site (mark_addresses (support_marks out sites images))
    keep_all_formulas) sites.
Proof.
  intros out sites images. apply Forall_forall. intros [a o] Ha.
  split; cbn.
  - apply mark_addresses_spec. right. right. apply in_or_app. left.
    apply in_map_iff. exists (a,o). auto.
  - destruct o; reflexivity || exact I.
Qed.

(** Piazza's finite-support construction, for a fixed displayed inference.
    Each premise has its own basis element; no common choice is assumed. *)
Theorem raw_rule_finite_support : forall r C Ps Bs,
  raw_rule r C Ps -> full C -> Forall2 homeomorphic_embedding Bs Ps ->
  exists D Qs,
    rule r D Qs /\ sequent_embedding D C /\
    Forall2 homeomorphic_embedding Bs Qs /\
    nodes D <= finite_support_bound r Bs.
Proof.
  intros r C Ps Bs HR HF HB.
  destruct (raw_rule_premise_pruning r C Ps HR)
    as [sites [origins [Hsites [Hvalid [Hlength Hrestrict]]]]].
  destruct (collect_premise_marks Bs Ps HB origins Hlength)
    as [images [Himages Hcovered]].
  destruct (full_output_address C HF) as [out [_ Hout]].
  set (marked := support_marks out sites images).
  assert (Hroot : mark_addresses marked [] = true).
  { apply mark_addresses_spec. now left. }
  assert (Houtput : mark_outputs (mark_addresses marked) C).
  { intros a A HA. apply mark_addresses_spec. rewrite (Hout a A HA).
    right. now left. }
  destruct (Hrestrict (mark_addresses marked) (support_marks_sites out sites images))
    as [D [Qs [Htrace Hpremises]]].
  pose proof (restriction_trace_prunes _ _ _ _ _ _ _ Htrace) as Hprune.
  assert (Hfull : full D) by (eapply prune_marked_full; eauto).
  exists D, Qs. split.
  - apply rule_of_raw; [eapply restriction_trace_reconstructed; exact Htrace|exact Hfull].
  - split.
    + split; [exact Hfull|]. split; [exact HF|].
      eapply prune_marked_embedding; [apply keep_all_inputs_incl|exact Hroot|exact Hprune].
    + split.
      * eapply covered_premises_pruning; [exact Hcovered| |exact Hpremises].
        apply support_marks_images.
      * pose proof (prune_marked_addresses_size _ _ _ _ Hprune) as Hsize.
        assert (Hmarks : length marked <= rule_active_bound r + 2 + basis_nodes Bs).
        { unfold marked, support_marks. cbn [length]. rewrite length_app, length_map.
          unfold basis_nodes.
          rewrite <- Nat.add_assoc. cbn [Nat.add]. rewrite !Nat.add_succ_r.
          apply le_n_S, le_n_S, Nat.add_le_mono; assumption. }
        unfold finite_support_bound. clear -Hsize Hmarks. lia.
Qed.

Lemma premise_embeddings_change_display : forall Bs Ps,
  Forall2 homeomorphic_embedding Bs Ps -> forall Ps0,
  Forall2 display Ps0 Ps -> Forall2 homeomorphic_embedding Bs Ps0.
Proof.
  intros Bs Ps HE. induction HE; intros Ps0 HD; inversion HD; subst; constructor.
  - eapply homeomorphic_embedding_trans; [exact H|].
    apply display_embedding, display_sym. eassumption.
  - apply IHHE. assumption.
Qed.

(** The theorem applies to the original calculus with arbitrary displays,
    not only to canonical or specially ordered presentations. *)
Theorem rule_finite_support : forall r C Ps Bs,
  rule r C Ps -> Forall2 sequent_embedding Bs Ps ->
  exists D Qs,
    rule r D Qs /\ sequent_embedding D C /\
    Forall2 sequent_embedding Bs Qs /\
    nodes D <= finite_support_bound r Bs.
Proof.
  intros r C Ps Bs Hrule HB.
  inversion Hrule as [r' C' Ps' C0 Ps0 HR HC HP HF HFP]; subst.
  assert (HF0 : full C0) by (now apply (proj2 (display_full _ _ HC))).
  assert (HE0 : Forall2 homeomorphic_embedding Bs Ps0).
  { eapply premise_embeddings_change_display; [|exact HP].
    now apply sequent_embeddings_underlying. }
  destruct (raw_rule_finite_support r C0 Ps0 Bs HR HF0 HE0)
    as [D [Qs [HQ [HD [HE HN]]]]].
  exists D, Qs. split; [exact HQ|]. split.
  - destruct HD as [HDF [_ HDC]]. split; [exact HDF|]. split; [exact HF|].
    eapply homeomorphic_embedding_trans; [exact HDC|]. now apply display_embedding.
  - split; [|exact HN].
    eapply full_homeomorphic_premises; [eapply sequent_embeddings_full_sources; exact HB| |exact HE].
    inversion HQ. assumption.
Qed.

(** The smaller inference stays in the same closed finite vocabulary. This
    is the interface needed by the subsequent bounded enumeration. *)
Theorem rule_finite_support_within : forall Phi r C Ps Bs,
  subformula_closed Phi -> tree_within Phi C ->
  rule r C Ps -> Forall2 sequent_embedding Bs Ps ->
  exists D Qs,
    rule r D Qs /\ sequent_embedding D C /\
    Forall2 sequent_embedding Bs Qs /\
    nodes D <= finite_support_bound r Bs /\
    tree_within Phi D /\ Forall (tree_within Phi) Qs.
Proof.
  intros Phi r C Ps Bs Hclosed HC HR HB.
  destruct (rule_finite_support r C Ps Bs HR HB)
    as [D [Qs [HQ [HD [HE HN]]]]].
  assert (Hwithin : tree_within Phi D).
  { eapply homeomorphic_embedding_within; [exact (proj2 (proj2 HD))|exact HC]. }
  exists D, Qs. split; [exact HQ|]. split; [exact HD|]. split; [exact HE|].
  split; [exact HN|]. split; [exact Hwithin|].
  eapply rule_subformula; eassumption.
Qed.

Print Assumptions raw_rule_finite_support.
Print Assumptions rule_finite_support.
Print Assumptions rule_finite_support_within.
