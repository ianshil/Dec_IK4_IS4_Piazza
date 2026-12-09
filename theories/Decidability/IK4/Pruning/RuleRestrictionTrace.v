From Stdlib Require Import Lists.List Bool.Bool Lia.
From IK4V2 Require Import Foundations.Syntax.
From IK4V2 Require Import IK4.Nested.NestedSequents IK4.Nested.Calculus IK4.Embedding.TreeAddresses
  IK4.Embedding.Embedding IK4.Decidability.Pruning.MarkedPruning IK4.Decidability.Pruning.MarkedPruningSets IK4.Decidability.Pruning.MarkedPruningEmbedding
  IK4.Decidability.Pruning.PruningContexts IK4.Decidability.Pruning.RulePruning.
Import ListNotations.

Definition trace_context c mark keep := prune_context mark (select_inputs keep) c.
Definition trace_inputs c (keep : address -> formula -> bool) Gamma :=
  filter (keep (context_address c)) Gamma.

(** A trace fixes both original and reconstructed premises. Side inputs
    are filtered, while rule-supplied formulas are inserted by the same
    constructor. In particular modal children are regenerated, rather than
    inherited from a pruning of the old premise. *)
Inductive rule_restriction_trace (mark : address -> bool)
    (keep : address -> formula -> bool) :
    rule_name -> tree -> list tree -> tree -> list tree -> Prop :=
| trace_id : forall c Gamma ts p,
    mark (context_address c)=true ->
    keep (context_address c) (# p)=true ->
    rule_restriction_trace mark keep Id
      (fill c (Node (# p :: Gamma) (Some (# p)) ts))
      []
      (fill (trace_context c mark keep) (Node (# p :: (trace_inputs c keep Gamma)) (Some (# p)) (restricted_children c mark keep ts)))
      []
| trace_bot : forall c Gamma o ts,
    mark (context_address c)=true ->
    keep (context_address c) (⊥)=true ->
    rule_restriction_trace mark keep BotInput
      (fill c (Node (⊥ :: Gamma) (o) ts))
      []
      (fill (trace_context c mark keep) (Node (⊥ :: (trace_inputs c keep Gamma)) (o) (restricted_children c mark keep ts)))
      []
| trace_and_input : forall c Gamma o ts A B,
    mark (context_address c)=true ->
    keep (context_address c) (A ∧ B)=true ->
    rule_restriction_trace mark keep AndInput
      (fill c (Node ((A ∧ B) :: Gamma) (o) ts))
      [fill c (Node (A :: B :: Gamma) o ts)]
      (fill (trace_context c mark keep) (Node ((A ∧ B) :: (trace_inputs c keep Gamma)) (o) (restricted_children c mark keep ts)))
      [fill (trace_context c mark keep) (Node (A :: B :: (trace_inputs c keep Gamma)) o (restricted_children c mark keep ts))]
| trace_and_output : forall c Gamma ts A B,
    mark (context_address c)=true ->
    rule_restriction_trace mark keep AndOutput
      (fill c (Node (Gamma) (Some (A ∧ B)) ts))
      [fill c (Node Gamma (Some A) ts); fill c (Node Gamma (Some B) ts)]
      (fill (trace_context c mark keep) (Node ((trace_inputs c keep Gamma)) (Some (A ∧ B)) (restricted_children c mark keep ts)))
      [fill (trace_context c mark keep) (Node (trace_inputs c keep Gamma) (Some A) (restricted_children c mark keep ts)); fill (trace_context c mark keep) (Node (trace_inputs c keep Gamma) (Some B) (restricted_children c mark keep ts))]
| trace_or_input : forall c Gamma o ts A B,
    mark (context_address c)=true ->
    keep (context_address c) (A ∨ B)=true ->
    rule_restriction_trace mark keep OrInput
      (fill c (Node ((A ∨ B) :: Gamma) (o) ts))
      [fill c (Node (A :: Gamma) o ts); fill c (Node (B :: Gamma) o ts)]
      (fill (trace_context c mark keep) (Node ((A ∨ B) :: (trace_inputs c keep Gamma)) (o) (restricted_children c mark keep ts)))
      [fill (trace_context c mark keep) (Node (A :: (trace_inputs c keep Gamma)) o (restricted_children c mark keep ts)); fill (trace_context c mark keep) (Node (B :: (trace_inputs c keep Gamma)) o (restricted_children c mark keep ts))]
| trace_or_output_left : forall c Gamma ts A B,
    mark (context_address c)=true ->
    rule_restriction_trace mark keep OrOutputLeft
      (fill c (Node (Gamma) (Some (A ∨ B)) ts))
      [fill c (Node Gamma (Some A) ts)]
      (fill (trace_context c mark keep) (Node ((trace_inputs c keep Gamma)) (Some (A ∨ B)) (restricted_children c mark keep ts)))
      [fill (trace_context c mark keep) (Node (trace_inputs c keep Gamma) (Some A) (restricted_children c mark keep ts))]
| trace_or_output_right : forall c Gamma ts A B,
    mark (context_address c)=true ->
    rule_restriction_trace mark keep OrOutputRight
      (fill c (Node (Gamma) (Some (A ∨ B)) ts))
      [fill c (Node Gamma (Some B) ts)]
      (fill (trace_context c mark keep) (Node ((trace_inputs c keep Gamma)) (Some (A ∨ B)) (restricted_children c mark keep ts)))
      [fill (trace_context c mark keep) (Node (trace_inputs c keep Gamma) (Some B) (restricted_children c mark keep ts))]
| trace_imp_output : forall c Gamma ts A B,
    mark (context_address c)=true ->
    rule_restriction_trace mark keep ImpOutput
      (fill c (Node (Gamma) (Some (A → B)) ts))
      [fill c (Node (A :: Gamma) (Some B) ts)]
      (fill (trace_context c mark keep) (Node ((trace_inputs c keep Gamma)) (Some (A → B)) (restricted_children c mark keep ts)))
      [fill (trace_context c mark keep) (Node (A :: (trace_inputs c keep Gamma)) (Some B) (restricted_children c mark keep ts))]
| trace_imp_input : forall c Gamma o ts A B,
    mark (context_address c)=true ->
    keep (context_address c) (A → B)=true ->
    rule_restriction_trace mark keep ImpInput
      (fill c (Node ((A → B) :: Gamma) (o) ts))
      [fill (erase_context c) (Node ((A → B) :: Gamma) (Some A) (map erase ts)); fill c (Node (B :: Gamma) o ts)]
      (fill (trace_context c mark keep) (Node ((A → B) :: (trace_inputs c keep Gamma)) (o) (restricted_children c mark keep ts)))
      [fill (erase_context (trace_context c mark keep)) (Node ((A → B) :: (trace_inputs c keep Gamma)) (Some A) (map erase (restricted_children c mark keep ts))); fill (trace_context c mark keep) (Node (B :: (trace_inputs c keep Gamma)) o (restricted_children c mark keep ts))]
| trace_diamond_input : forall c Gamma o ts A,
    mark (context_address c)=true ->
    keep (context_address c) (◊ A)=true ->
    rule_restriction_trace mark keep DiamondInput
      (fill c (Node ((◊ A) :: Gamma) (o) ts))
      [fill c (Node Gamma o (input_leaf [A] :: ts))]
      (fill (trace_context c mark keep) (Node ((◊ A) :: (trace_inputs c keep Gamma)) (o) (restricted_children c mark keep ts)))
      [fill (trace_context c mark keep) (Node (trace_inputs c keep Gamma) o (input_leaf [A] :: (restricted_children c mark keep ts)))]
| trace_box_output : forall c Gamma ts A,
    mark (context_address c)=true ->
    rule_restriction_trace mark keep BoxOutput
      (fill c (Node (Gamma) (Some (□ A)) ts))
      [fill c (Node Gamma None (formula_sequent A :: ts))]
      (fill (trace_context c mark keep) (Node ((trace_inputs c keep Gamma)) (Some (□ A)) (restricted_children c mark keep ts)))
      [fill (trace_context c mark keep) (Node (trace_inputs c keep Gamma) None (formula_sequent A :: (restricted_children c mark keep ts)))]
| trace_prop_diamond : forall outer path t u A,
    strict_context path -> output_free (fill outer (fill path t)) ->
    mark (context_address outer)=true ->
    mark (context_address outer ++ context_address path)=true ->
    prune_marked (context_mark path (context_mark outer mark))
      (context_select path (context_select outer (select_inputs keep))) t=Some u ->
    rule_restriction_trace mark keep PropDiamond
      (fill outer (put_output (◊ A) (fill path t)))
      [fill outer (fill path (put_output A t))]
      (fill (trace_context outer mark keep)
        (put_output (◊ A)
          (fill (prune_context (context_mark outer mark)
            (context_select outer (select_inputs keep)) path) u)))
      [fill (trace_context outer mark keep)
        (fill (prune_context (context_mark outer mark)
          (context_select outer (select_inputs keep)) path) (put_output A u))]
| trace_prop_box : forall outer path t u A,
    strict_context path -> root_has (□ A) (fill path t) ->
    mark (context_address outer)=true ->
    keep (context_address outer) (□ A)=true ->
    mark (context_address outer ++ context_address path)=true ->
    prune_marked (context_mark path (context_mark outer mark))
      (context_select path (context_select outer (select_inputs keep))) t=Some u ->
    rule_restriction_trace mark keep PropBox
      (fill outer (fill path t))
      [fill outer (fill path (add_input A t))]
      (fill (trace_context outer mark keep)
        (fill (prune_context (context_mark outer mark)
          (context_select outer (select_inputs keep)) path) u))
      [fill (trace_context outer mark keep)
        (fill (prune_context (context_mark outer mark)
          (context_select outer (select_inputs keep)) path) (add_input A u))].

Lemma restriction_trace_original : forall mark keep r C Ps D Qs,
  rule_restriction_trace mark keep r C Ps D Qs -> raw_rule r C Ps.
Proof.
  intros mark keep r C Ps D Qs H. destruct H;
    eauto using r_id, r_bot, r_and_input, r_and_output, r_or_input,
      r_or_output_left, r_or_output_right, r_imp_output, r_imp_input,
      r_diamond_input, r_box_output, r_prop_diamond, r_prop_box.
Qed.

Lemma restriction_trace_prunes : forall mark keep r C Ps D Qs,
  rule_restriction_trace mark keep r C Ps D Qs ->
  prune_marked mark (select_inputs keep) C=Some D.
Proof.
  intros mark keep r C Ps D Qs H. destruct H;
    unfold trace_context, trace_inputs.
  all: try (rewrite prune_at_rule_site by assumption; cbn [filter];
    repeat match goal with H : ?x=true |- context[?x] => rewrite H end; reflexivity).
  - apply prune_marked_fill. rewrite prune_marked_put_output.
    + rewrite (prune_marked_fill path _ _ t u H3). reflexivity.
    + rewrite context_mark_at, app_nil_r. exact H1.
  - apply prune_marked_fill. now apply prune_marked_fill.
Qed.

Lemma restriction_trace_reconstructed : forall mark keep r C Ps D Qs,
  rule_restriction_trace mark keep r C Ps D Qs -> raw_rule r D Qs.
Proof.
  intros mark keep r C Ps D Qs H. destruct H.
  all: try solve [eauto using r_id, r_bot, r_and_input, r_and_output, r_or_input,
      r_or_output_left, r_or_output_right, r_imp_output, r_imp_input,
      r_diamond_input, r_box_output].
  - apply r_prop_diamond.
    + apply prune_context_strict; [exact H|]. rewrite context_mark_at, app_nil_r. exact H1.
    + eapply prune_marked_free; [exact H0|].
      unfold trace_context. apply prune_marked_fill. now apply prune_marked_fill.
  - apply r_prop_box.
    + apply prune_context_strict; [exact H|]. rewrite context_mark_at, app_nil_r. exact H1.
    + pose proof (prune_marked_fill path (context_mark outer mark)
        (context_select outer (select_inputs keep)) t u H4) as HE.
      destruct (fill path t) as [Gamma o ts] eqn:ET.
      rewrite prune_marked_root in HE.
      * injection HE as EE. rewrite <- EE. unfold root_has.
        rewrite context_select_at, app_nil_r. unfold select_inputs. apply filter_In. auto.
      * rewrite context_mark_at, app_nil_r. exact H1.
Qed.

Theorem restriction_trace_sound : forall mark keep r C Ps D Qs,
  rule_restriction_trace mark keep r C Ps D Qs ->
  raw_rule r C Ps /\ raw_rule r D Qs /\
  prune_marked mark (select_inputs keep) C=Some D.
Proof.
  intros. split; [eapply restriction_trace_original; eassumption|].
  split; [eapply restriction_trace_reconstructed|eapply restriction_trace_prunes]; eassumption.
Qed.

Definition rule_trace_support r C Ps sites : Prop :=
  length sites <= rule_active_bound r /\
  Forall (valid_rule_site C) sites /\
  forall mark keep, Forall (keeps_rule_site mark keep) sites ->
    exists D Qs, rule_restriction_trace mark keep r C Ps D Qs.

Theorem raw_rule_restriction_trace_sites : forall r C Ps,
  raw_rule r C Ps -> exists sites, rule_trace_support r C Ps sites.
Proof.
  intros r C Ps HR. destruct HR.
  - exists [(context_address c, Some (# p))]. split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; simpl; auto|constructor].
    + intros mark keep HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM HK] _]. cbn in HM, HK.
      eexists; eexists. apply trace_id; assumption.
  - exists [(context_address c, Some (⊥))]. split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; simpl; auto|constructor].
    + intros mark keep HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM HK] _]. cbn in HM, HK.
      eexists; eexists. apply trace_bot; assumption.
  - exists [(context_address c, Some (A ∧ B))]. split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; simpl; auto|constructor].
    + intros mark keep HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM HK] _]. cbn in HM, HK.
      eexists; eexists. apply trace_and_input; assumption.
  - exists [(context_address c, None)]. split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; simpl; auto|constructor].
    + intros mark keep HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM HK] _]. cbn in HM, HK.
      eexists; eexists. apply trace_and_output; assumption.
  - exists [(context_address c, Some (A ∨ B))]. split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; simpl; auto|constructor].
    + intros mark keep HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM HK] _]. cbn in HM, HK.
      eexists; eexists. apply trace_or_input; assumption.
  - exists [(context_address c, None)]. split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; simpl; auto|constructor].
    + intros mark keep HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM HK] _]. cbn in HM, HK.
      eexists; eexists. apply trace_or_output_left; assumption.
  - exists [(context_address c, None)]. split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; simpl; auto|constructor].
    + intros mark keep HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM HK] _]. cbn in HM, HK.
      eexists; eexists. apply trace_or_output_right; assumption.
  - exists [(context_address c, None)]. split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; simpl; auto|constructor].
    + intros mark keep HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM HK] _]. cbn in HM, HK.
      eexists; eexists. apply trace_imp_output; assumption.
  - exists [(context_address c, Some (A → B))]. split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; simpl; auto|constructor].
    + intros mark keep HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM HK] _]. cbn in HM, HK.
      eexists; eexists. apply trace_imp_input; assumption.
  - exists [(context_address c, Some (◊ A))]. split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; simpl; auto|constructor].
    + intros mark keep HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM HK] _]. cbn in HM, HK.
      eexists; eexists. apply trace_diamond_input; assumption.
  - exists [(context_address c, None)]. split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; simpl; auto|constructor].
    + intros mark keep HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM HK] _]. cbn in HM, HK.
      eexists; eexists. apply trace_box_output; assumption.
  - exists [(context_address outer,None);
      (context_address outer ++ context_address path,None)].
    split; [simpl; lia|]. split.
    + constructor; [apply hole_rule_site|].
      constructor; [now apply deep_output_hole_rule_site|constructor].
    + intros mark keep HS. rewrite !Forall_cons_iff in HS.
      destruct HS as [[HM _] [[HP _] _]]. cbn in HM,HP.
      assert (Hp : context_mark path (context_mark outer mark) []=true).
      { rewrite !context_mark_at, app_nil_r. exact HP. }
      destruct (prune_marked_root_exists _
        (context_select path (context_select outer (select_inputs keep))) t Hp) as [u Hu].
      eexists; eexists. eapply trace_prop_diamond with (u:=u); eassumption.
  - exists [(context_address outer,Some (□ A));
      (context_address outer ++ context_address path,None)].
    split; [simpl; lia|]. split.
    + constructor; [now apply input_hole_rule_site|].
      constructor; [apply deep_hole_rule_site|constructor].
    + intros mark keep HS. rewrite !Forall_cons_iff in HS.
      destruct HS as [[HM HK] [[HP _] _]]. cbn in HM,HK,HP.
      assert (Hp : context_mark path (context_mark outer mark) []=true).
      { rewrite !context_mark_at, app_nil_r. exact HP. }
      destruct (prune_marked_root_exists _
        (context_select path (context_select outer (select_inputs keep))) t Hp) as [u Hu].
      eexists; eexists. eapply trace_prop_box with (u:=u); eassumption.
Qed.

Print Assumptions restriction_trace_sound.
Print Assumptions raw_rule_restriction_trace_sites.

(** Full-sequent restriction with both old and new premises recorded in
    the certificate. The finite-support proof can inspect this trace to
    distinguish inherited formulas and vertices from newly supplied ones. *)
Theorem raw_rule_marked_restriction_trace : forall r C Ps,
  raw_rule r C Ps -> full C ->
  exists sites,
    length sites <= rule_active_bound r /\
    Forall (valid_rule_site C) sites /\
    forall marked keep,
      In [] marked -> mark_outputs (mark_addresses marked) C ->
      Forall (keeps_rule_site (mark_addresses marked) keep) sites ->
      exists D Qs,
        rule_restriction_trace (mark_addresses marked) keep r C Ps D Qs /\
        rule r D Qs /\ sequent_embedding D C /\
        nodes D <= 2 * length marked - 1.
Proof.
  intros r C Ps HR HF.
  destruct (raw_rule_restriction_trace_sites r C Ps HR)
    as [sites [HL [HV HS]]]. exists sites. split; [exact HL|]. split; [exact HV|].
  intros marked keep Hroot Houtput Hsites.
  destruct (HS (mark_addresses marked) keep Hsites) as [D [Qs HT]].
  pose proof (restriction_trace_prunes _ _ _ _ _ _ _ HT) as HP.
  pose proof (restriction_trace_reconstructed _ _ _ _ _ _ _ HT) as HQ.
  assert (HD : full D) by (eapply prune_marked_full; eauto).
  exists D, Qs. split; [exact HT|]. split.
  - now apply rule_of_raw.
  - split.
    + split; [exact HD|]. split; [exact HF|].
      eapply prune_marked_embedding; [apply select_inputs_incl| |exact HP].
      now apply mark_addresses_spec.
    + now apply prune_marked_addresses_bound in HP.
Qed.

Print Assumptions raw_rule_marked_restriction_trace.
