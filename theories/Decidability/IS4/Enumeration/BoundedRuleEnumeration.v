From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus IS4.Nested.Subformula IS4.Decidability.Enumeration.RuleSize
  IS4.Decidability.Enumeration.RuleNormalization IS4.Decidability.Enumeration.RuleTemplateEnumeration IS4.Decidability.Enumeration.NormalizedTemplateCoverage
  IS4.Embedding.Embedding IS4.Embedding.EmbeddingDisplay IS4.Decidability.Pruning.FiniteSupport.
Import ListNotations.

(** A finite list of actual inferences. The conclusion bound is checked
    after instantiating the finite pools; modal premises may have one more
    node. Raw templates retain their explicit principal occurrences. *)
Definition bounded_instanceb (Phi : list formula) (n : nat) (I : raw_instance) : bool :=
  Nat.eqb (outputs (ri_conclusion I)) 1 &&
  Nat.leb (nodes (ri_conclusion I)) n &&
  (if tree_within_dec Phi (ri_conclusion I) then true else false).

Definition bounded_rule_instances (Phi : list formula) (n : nat) : list raw_instance :=
  filter (bounded_instanceb Phi n) (bounded_template_pool Phi n).

Lemma bounded_instanceb_spec : forall Phi n I,
  bounded_instanceb Phi n I = true <->
  full (ri_conclusion I) /\ nodes (ri_conclusion I) <= n /\
  tree_within Phi (ri_conclusion I).
Proof.
  intros Phi n I. unfold bounded_instanceb, full.
  rewrite !andb_true_iff, Nat.eqb_eq, Nat.leb_le.
  destruct (tree_within_dec Phi (ri_conclusion I)); intuition discriminate.
Qed.

Theorem bounded_rule_instances_sound : forall Phi n I,
  In I (bounded_rule_instances Phi n) ->
  rule (ri_name I) (ri_conclusion I) (ri_premises I) /\
  nodes (ri_conclusion I) <= n /\ tree_within Phi (ri_conclusion I).
Proof.
  intros Phi n I HI. apply filter_In in HI as [HI HB].
  apply bounded_instanceb_spec in HB as [HF [HN HW]].
  split; [|auto]. apply rule_of_raw; [|exact HF].
  now apply raw_rule_templates_sound in HI.
Qed.

Corollary bounded_rule_instances_premises : forall Phi n I,
  subformula_closed Phi -> In I (bounded_rule_instances Phi n) ->
  Forall (fun P => full P /\ tree_within Phi P /\ nodes P <= S n)
    (ri_premises I).
Proof.
  intros Phi n I HC HI.
  destruct (bounded_rule_instances_sound Phi n I HI) as [HR [HN HW]].
  pose proof (rule_premises_full _ _ _ HR) as HF.
  pose proof (rule_subformula _ _ _ HR Phi HC HW) as HV.
  pose proof (rule_premise_node_bound _ _ _ n HR HN) as HS.
  rewrite Forall_forall in HF, HV, HS |- *. intros P HP. auto.
Qed.

Theorem raw_bounded_rule_instances_complete : forall Phi n r C Ps,
  subformula_closed Phi -> tree_within Phi C -> full C -> nodes C <= n ->
  raw_rule r C Ps ->
  exists I, In I (bounded_rule_instances Phi n) /\ ri_name I = r /\
    display C (ri_conclusion I) /\ Forall2 display Ps (ri_premises I).
Proof.
  intros Phi n r C Ps HC HW HF HN HR.
  destruct (normalized_raw_rule_exists Phi r C Ps HR) as [D [Qs Hnorm]].
  destruct (normalized_raw_rule_display Phi r C Ps D Qs Hnorm HW) as [HD HP].
  exists (RawInstance r D Qs). cbn. split; [|auto].
  apply filter_In. split.
  - eapply normalized_template_coverage; eassumption.
  - apply bounded_instanceb_spec. cbn. split.
    + now apply (proj1 (display_full _ _ HD)).
    + split.
      * now rewrite <- (display_nodes _ _ HD).
      * now apply (proj1 (tree_within_display _ _ HD Phi)).
Qed.

Lemma enumeration_displays_sym : forall Ps Qs,
  Forall2 display Ps Qs -> Forall2 display Qs Ps.
Proof. intros Ps Qs H. induction H; constructor; auto using display_sym. Qed.

Lemma enumeration_displays_trans : forall Ps Qs,
  Forall2 display Ps Qs -> forall Rs,
  Forall2 display Qs Rs -> Forall2 display Ps Rs.
Proof.
  intros Ps Qs H. induction H; intros Rs HR; inversion HR; subst;
    constructor; eauto using display_trans.
Qed.

(** Completeness quantifies over arbitrary original displays, including
    unbounded input-list repetitions and all sibling permutations. *)
Theorem bounded_rule_instances_complete : forall Phi n r C Ps,
  subformula_closed Phi -> tree_within Phi C -> nodes C <= n ->
  rule r C Ps ->
  exists I, In I (bounded_rule_instances Phi n) /\ ri_name I = r /\
    display C (ri_conclusion I) /\ Forall2 display Ps (ri_premises I).
Proof.
  intros Phi n r C Ps HC HW HN HR.
  destruct HR as [r C Ps C0 Ps0 Hraw HD HP HF HFP].
  assert (HW0 : tree_within Phi C0).
  { now apply (proj2 (tree_within_display _ _ HD Phi)). }
  assert (HF0 : full C0) by (now apply (proj2 (display_full _ _ HD))).
  assert (HN0 : nodes C0 <= n) by (now rewrite (display_nodes _ _ HD)).
  destruct (raw_bounded_rule_instances_complete Phi n r C0 Ps0 HC HW0 HF0 HN0 Hraw)
    as [I [HI [Hname [Hcon Hpre]]]].
  exists I. split; [exact HI|]. split; [exact Hname|]. split.
  - eapply display_trans; [apply display_sym; exact HD|exact Hcon].
  - eapply enumeration_displays_trans; [apply enumeration_displays_sym; exact HP|exact Hpre].
Qed.

Lemma enumeration_premise_embeddings : forall Bs Ps,
  Forall2 sequent_embedding Bs Ps -> forall Qs,
  Forall2 display Ps Qs -> Forall2 sequent_embedding Bs Qs.
Proof.
  intros Bs Ps HB. induction HB as [|B P Bs Ps HE HEs IH]; intros Qs HD.
  - inversion HD; constructor.
  - inversion HD as [|P' Q Ps' Qs' HH HT]; subst. constructor.
    + exact (proj1 (sequent_embedding_display B B P Q (display_refl B) HH) HE).
    + now apply IH.
Qed.

(** The finite-support witness can be found in this executable finite
    list. This is the interface for the subsequent predecessor search. *)
Theorem finite_support_enumerated : forall Phi r C Ps Bs,
  subformula_closed Phi -> tree_within Phi C ->
  rule r C Ps -> Forall2 sequent_embedding Bs Ps ->
  exists I,
    In I (bounded_rule_instances Phi (finite_support_bound r Bs)) /\
    ri_name I = r /\ sequent_embedding (ri_conclusion I) C /\
    Forall2 sequent_embedding Bs (ri_premises I).
Proof.
  intros Phi r C Ps Bs HC HW HR HB.
  destruct (rule_finite_support_within Phi r C Ps Bs HC HW HR HB)
    as [D [Qs [HD [HE [HQ [HN [HV _]]]]]]].
  destruct (bounded_rule_instances_complete Phi (finite_support_bound r Bs)
    r D Qs HC HV HN HD) as [I [HI [Hname [Hdisplay Hpremises]]]].
  exists I. split; [exact HI|]. split; [exact Hname|]. split.
  - exact (proj1 (sequent_embedding_display _ _ _ _ Hdisplay (display_refl C)) HE).
  - eapply enumeration_premise_embeddings; eassumption.
Qed.

Print Assumptions bounded_rule_instances_sound.
Print Assumptions bounded_rule_instances_complete.
Print Assumptions finite_support_enumerated.
