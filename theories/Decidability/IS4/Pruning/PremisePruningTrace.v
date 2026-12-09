From Stdlib Require Import Lists.List Bool.Bool Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus IS4.Embedding.TreeAddresses
  IS4.Decidability.Pruning.MarkedPruning IS4.Decidability.Pruning.PruningContexts IS4.Decidability.Pruning.RulePruning IS4.Decidability.Pruning.RuleRestrictionTrace IS4.Decidability.Pruning.PremiseOrigins
  IS4.Decidability.Pruning.ModalPruningOrigins.
Import ListNotations.

Lemma trace_inputs_all : forall c Gamma,
  trace_inputs c keep_all_formulas Gamma=Gamma.
Proof.
  intros c Gamma. change (keep_all_inputs (context_address c) Gamma=Gamma).
  apply keep_all_inputs_eq.
Qed.

Lemma prune_local_all : forall c Gamma o ts mark,
  mark (context_address c)=true ->
  prune_marked mark keep_all_inputs (fill c (Node Gamma o ts))=
  Some (fill (trace_context c mark keep_all_formulas)
    (Node Gamma o (restricted_children c mark keep_all_formulas ts))).
Proof.
  intros c Gamma o ts mark HM. unfold keep_all_inputs at 1.
  rewrite prune_at_rule_site by exact HM. unfold trace_context.
  replace (filter (keep_all_formulas (context_address c)) Gamma) with Gamma.
  - reflexivity.
  - symmetry. apply trace_inputs_all.
Qed.

Lemma restricted_children_erase_all : forall c mark ts,
  restricted_children (erase_context c) mark keep_all_formulas (map erase ts)=
  map erase (restricted_children c mark keep_all_formulas ts).
Proof.
  intros c mark ts. unfold restricted_children.
  rewrite context_mark_erase, context_select_erase. apply prune_children_erase.
Qed.

Lemma prune_local_erased_all : forall c Gamma o ts mark,
  mark (context_address c)=true ->
  prune_marked mark keep_all_inputs
    (fill (erase_context c) (Node Gamma o (map erase ts)))=
  Some (fill (erase_context (trace_context c mark keep_all_formulas))
    (Node Gamma o (map erase (restricted_children c mark keep_all_formulas ts)))).
Proof.
  intros c Gamma o ts mark HM. rewrite prune_local_all.
  - unfold trace_context. rewrite prune_context_erase, restricted_children_erase_all.
    reflexivity.
  - now rewrite context_address_erase.
Qed.

Lemma prune_marked_add_input_all : forall mark t A,
  mark []=true ->
  prune_marked mark keep_all_inputs (add_input A t)=
  option_map (add_input A) (prune_marked mark keep_all_inputs t).
Proof.
  intros mark [Gamma o ts] A HM. cbn [add_input].
  rewrite !prune_marked_root by exact HM. rewrite !keep_all_inputs_eq. reflexivity.
Qed.

Lemma prune_propagation_output_all : forall outer path t u A mark,
  mark (context_address outer ++ context_address path)=true ->
  prune_marked (context_mark path (context_mark outer mark)) keep_all_inputs t=Some u ->
  prune_marked mark keep_all_inputs (fill outer (fill path (put_output A t)))=
  Some (fill (trace_context outer mark keep_all_formulas)
    (fill (prune_context (context_mark outer mark) keep_all_inputs path) (put_output A u))).
Proof.
  intros outer path t u A mark HM Hu. unfold trace_context. fold keep_all_inputs.
  apply prune_marked_fill. rewrite context_select_all.
  apply prune_marked_fill. rewrite context_select_all, prune_marked_put_output.
  - now rewrite Hu.
  - rewrite !context_mark_at, app_nil_r. exact HM.
Qed.

Lemma prune_propagation_input_all : forall outer path t u A mark,
  mark (context_address outer ++ context_address path)=true ->
  prune_marked (context_mark path (context_mark outer mark)) keep_all_inputs t=Some u ->
  prune_marked mark keep_all_inputs (fill outer (fill path (add_input A t)))=
  Some (fill (trace_context outer mark keep_all_formulas)
    (fill (prune_context (context_mark outer mark) keep_all_inputs path) (add_input A u))).
Proof.
  intros outer path t u A mark HM Hu. unfold trace_context. fold keep_all_inputs.
  apply prune_marked_fill. rewrite context_select_all.
  apply prune_marked_fill. rewrite context_select_all, prune_marked_add_input_all.
  - now rewrite Hu.
  - rewrite !context_mark_at, app_nil_r. exact HM.
Qed.

(** Fixed origins are chosen from the original inference, before the
    marking. Consequently these certificates can be used to mark the
    origins of arbitrary basis embeddings in its premises. *)
Definition premise_trace_support r C Ps sites origins : Prop :=
  length sites <= rule_active_bound r /\
  Forall (valid_rule_site C) sites /\ length origins=length Ps /\
  forall mark, Forall (keeps_rule_site mark keep_all_formulas) sites ->
    exists D Qs, rule_restriction_trace mark keep_all_formulas r C Ps D Qs /\
      premises_pruned origins mark Ps Qs.

Lemma raw_inherited_premise_pruning : forall r C Ps,
  raw_rule r C Ps -> r<>DiamondInput -> r<>BoxOutput ->
  exists sites, premise_trace_support r C Ps sites (repeat inherited_origin (length Ps)).
Proof.
  intros r C Ps HR Hdiamond Hbox. destruct HR.
  - exists [(context_address c,Some (Atom p))]. split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; simpl; auto|constructor].
    + split; [reflexivity|]. intros mark HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM HK] _]. cbn in HM,HK.
      eexists; eexists. split; [apply trace_id; assumption|].
      apply pp_nil.
  - exists [(context_address c,Some (Bot))]. split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; simpl; auto|constructor].
    + split; [reflexivity|]. intros mark HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM HK] _]. cbn in HM,HK.
      eexists; eexists. split; [apply trace_bot; assumption|].
      apply pp_nil.
  - exists [(context_address c,Some (And A B))]. split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; simpl; auto|constructor].
    + split; [reflexivity|]. intros mark HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM HK] _]. cbn in HM,HK.
      eexists; eexists. split; [apply trace_and_input; assumption|].
      apply pp_cons; [|apply pp_nil].
      rewrite origin_mark_inherited, trace_inputs_all. now apply prune_local_all.
  - exists [(context_address c,None)]. split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; simpl; auto|constructor].
    + split; [reflexivity|]. intros mark HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM HK] _]. cbn in HM,HK.
      eexists; eexists. split; [apply trace_and_output; assumption|].
      apply pp_cons; [|apply pp_cons; [|apply pp_nil]];
        rewrite origin_mark_inherited, trace_inputs_all; now apply prune_local_all.
  - exists [(context_address c,Some (Or A B))]. split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; simpl; auto|constructor].
    + split; [reflexivity|]. intros mark HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM HK] _]. cbn in HM,HK.
      eexists; eexists. split; [apply trace_or_input; assumption|].
      apply pp_cons; [|apply pp_cons; [|apply pp_nil]];
        rewrite origin_mark_inherited, trace_inputs_all; now apply prune_local_all.
  - exists [(context_address c,None)]. split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; simpl; auto|constructor].
    + split; [reflexivity|]. intros mark HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM HK] _]. cbn in HM,HK.
      eexists; eexists. split; [apply trace_or_output_left; assumption|].
      apply pp_cons; [|apply pp_nil].
      rewrite origin_mark_inherited, trace_inputs_all. now apply prune_local_all.
  - exists [(context_address c,None)]. split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; simpl; auto|constructor].
    + split; [reflexivity|]. intros mark HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM HK] _]. cbn in HM,HK.
      eexists; eexists. split; [apply trace_or_output_right; assumption|].
      apply pp_cons; [|apply pp_nil].
      rewrite origin_mark_inherited, trace_inputs_all. now apply prune_local_all.
  - exists [(context_address c,None)]. split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; simpl; auto|constructor].
    + split; [reflexivity|]. intros mark HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM HK] _]. cbn in HM,HK.
      eexists; eexists. split; [apply trace_imp_output; assumption|].
      apply pp_cons; [|apply pp_nil].
      rewrite origin_mark_inherited, trace_inputs_all. now apply prune_local_all.
  - exists [(context_address c,Some (Imp A B))]. split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; simpl; auto|constructor].
    + split; [reflexivity|]. intros mark HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM HK] _]. cbn in HM,HK.
      eexists; eexists. split; [apply trace_imp_input; assumption|].
      apply pp_cons; [|apply pp_cons; [|apply pp_nil]].
      * rewrite origin_mark_inherited, trace_inputs_all. now apply prune_local_erased_all.
      * rewrite origin_mark_inherited, trace_inputs_all. now apply prune_local_all.
  - contradiction.
  - contradiction.
  - exists [(context_address outer,None);
      (context_address outer ++ context_address path,None)].
    split; [simpl; lia|]. split.
    + constructor; [apply hole_rule_site|].
      constructor; [now apply deep_output_hole_rule_site|constructor].
    + split; [reflexivity|]. intros mark HS. rewrite !Forall_cons_iff in HS.
      destruct HS as [[HM _] [[HP _] _]]. cbn in HM,HP.
      assert (Hp : context_mark path (context_mark outer mark) []=true).
      { rewrite !context_mark_at, app_nil_r. exact HP. }
      destruct (prune_marked_root_exists _
        (context_select path (context_select outer keep_all_inputs)) t Hp) as [u Hu].
      eexists; eexists. split.
      * eapply trace_prop_diamond with (u:=u); eassumption.
      * apply pp_cons; [|apply pp_nil].
        rewrite origin_mark_inherited. fold keep_all_inputs.
        rewrite context_select_all.
        apply prune_propagation_output_all; [exact HP|].
        rewrite !context_select_all in Hu. exact Hu.
  - exists [(context_address outer,Some (Box A));
      (context_address outer ++ context_address path,None)].
    split; [simpl; lia|]. split.
    + constructor; [now apply input_hole_rule_site|].
      constructor; [apply deep_hole_rule_site|constructor].
    + split; [reflexivity|]. intros mark HS. rewrite !Forall_cons_iff in HS.
      destruct HS as [[HM HK] [[HP _] _]]. cbn in HM,HK,HP.
      assert (Hp : context_mark path (context_mark outer mark) []=true).
      { rewrite !context_mark_at, app_nil_r. exact HP. }
      destruct (prune_marked_root_exists _
        (context_select path (context_select outer keep_all_inputs)) t Hp) as [u Hu].
      eexists; eexists. split.
      * eapply trace_prop_box with (u:=u); eassumption.
      * apply pp_cons; [|apply pp_nil].
        rewrite origin_mark_inherited. fold keep_all_inputs.
        rewrite context_select_all.
        apply prune_propagation_input_all; [exact HP|].
        rewrite !context_select_all in Hu. exact Hu.
Qed.

Print Assumptions raw_inherited_premise_pruning.

Theorem raw_rule_premise_pruning : forall r C Ps,
  raw_rule r C Ps -> exists sites origins,
    length sites <= rule_active_bound r /\
    Forall (valid_rule_site C) sites /\ length origins=length Ps /\
    forall mark, Forall (keeps_rule_site mark keep_all_formulas) sites ->
      exists D Qs, rule_restriction_trace mark keep_all_formulas r C Ps D Qs /\
        premises_pruned origins mark Ps Qs.
Proof.
  intros r C Ps HR. pose proof HR as HR0. destruct HR;
    try solve [destruct (raw_inherited_premise_pruning _ _ _ HR0
      ltac:(discriminate) ltac:(discriminate)) as [sites HS];
      eexists; eexists; exact HS].
  - exists [(context_address c,Some (Diamond A))], [fresh_origin c].
    split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; simpl; auto|constructor].
    + split; [reflexivity|]. intros mark HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM HK] _]. cbn in HM,HK.
      eexists; eexists. split; [apply trace_diamond_input; assumption|].
      apply pp_cons; [|apply pp_nil]. rewrite trace_inputs_all.
      now apply prune_fresh_child_restricted.
  - exists [(context_address c,None)], [fresh_origin c].
    split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; exact I|constructor].
    + split; [reflexivity|]. intros mark HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM _] _]. cbn in HM.
      eexists; eexists. split; [apply trace_box_output; assumption|].
      apply pp_cons; [|apply pp_nil]. rewrite trace_inputs_all.
      now apply prune_fresh_child_restricted.
Qed.

Print Assumptions raw_rule_premise_pruning.
