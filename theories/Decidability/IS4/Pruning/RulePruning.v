From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus IS4.Nested.NestedStructural IS4.Embedding.TreeAddresses IS4.Embedding.Embedding
  IS4.Embedding.EmbeddingComposition IS4.Embedding.EmbeddingDisplay IS4.Decidability.Pruning.MarkedPruning IS4.Decidability.Pruning.MarkedPruningEmbedding
  IS4.Decidability.Pruning.MarkedPruningSets IS4.Decidability.Pruning.PruningContexts.
Import ListNotations.

(** Filtering occurrences, rather than subtracting a principal formula,
    preserves the original choice of consuming or retaining side context. *)
Definition select_inputs (keep : address -> formula -> bool)
    (a : address) (Gamma : list formula) : list formula :=
  filter (keep a) Gamma.

Lemma select_inputs_incl : forall keep a Gamma,
  incl (select_inputs keep a Gamma) Gamma.
Proof.
  intros keep a Gamma A HA. apply filter_In in HA. tauto.
Qed.

Definition rule_site := (address * option formula)%type.

(** Every site must survive. Some sites additionally require a principal
    input occurrence to survive; output formulas are retained by marking. *)
Definition keeps_rule_site (mark : address -> bool)
    (keep : address -> formula -> bool) (site : rule_site) : Prop :=
  mark (fst site) = true /\
  match snd site with None => True | Some A => keep (fst site) A = true end.

Definition valid_rule_site (C : tree) (site : rule_site) : Prop :=
  In (fst site) (tree_addresses C) /\
  match snd site with
  | None => True
  | Some A => In A (node_inputs C (fst site))
  end.

Definition rule_active_bound (r : rule_name) : nat :=
  match r with ImpInput | PropDiamond | PropBox => 2 | _ => 1 end.

(** [rule_restriction_support] records finite, sufficient conditions on
    pruning an actual raw inference. The conclusion is reconstructed with
    the SAME rule schema; no derivability or admissibility is substituted. *)
Definition rule_restriction_support (r : rule_name) (C : tree)
    (sites : list rule_site) : Prop :=
  length sites <= rule_active_bound r /\
  Forall (valid_rule_site C) sites /\
  forall mark keep,
    Forall (keeps_rule_site mark keep) sites ->
    exists D Qs,
      prune_marked mark (select_inputs keep) C = Some D /\ raw_rule r D Qs.

Lemma subtree_at_hole : forall c t,
  subtree_at (fill c t) (context_address c) = Some t.
Proof.
  induction c as [|Gamma o before c IH after]; intro t; [reflexivity|].
  cbn [fill context_address subtree_at].
  rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. apply IH.
Qed.

Lemma local_rule_site : forall c Gamma o ts f,
  (match f with None => True | Some A => In A Gamma end) ->
  valid_rule_site (fill c (Node Gamma o ts)) (context_address c, f).
Proof.
  intros c Gamma o ts f H. split; cbn.
  - apply tree_addresses_spec. eexists. apply subtree_at_hole.
  - unfold node_inputs. rewrite subtree_at_hole. exact H.
Qed.

Definition restricted_children c mark keep ts : list tree :=
  prune_children
    (fun i s => prune_marked (shift_mark (context_mark c mark) i)
      (shift_select (context_select c (select_inputs keep)) i) s) 0 ts.

Lemma prune_at_rule_site : forall c Gamma o ts mark keep,
  mark (context_address c) = true ->
  prune_marked mark (select_inputs keep) (fill c (Node Gamma o ts)) =
  Some (fill (prune_context mark (select_inputs keep) c)
    (Node (filter (keep (context_address c)) Gamma) o
      (restricted_children c mark keep ts))).
Proof.
  intros c Gamma o ts mark keep HM. apply prune_marked_fill.
  rewrite prune_marked_root.
  - unfold restricted_children. rewrite context_select_at, app_nil_r. reflexivity.
  - rewrite context_mark_at, app_nil_r. exact HM.
Qed.

Lemma prune_marked_free : forall mark select t u,
  output_free t -> prune_marked mark select t = Some u -> output_free u.
Proof.
  intros mark select t u HF HE.
  pose proof (prune_marked_erase mark select t) as HH.
  rewrite (erase_free _ HF), HE in HH. cbn in HH.
  injection HH as HU. rewrite HU. apply erase_output_free.
Qed.

Lemma prune_marked_put_output : forall mark select t A,
  mark [] = true ->
  prune_marked mark select (put_output A t) =
  option_map (put_output A) (prune_marked mark select t).
Proof.
  intros mark select [Gamma o ts] A HM. cbn [put_output].
  rewrite !prune_marked_root by exact HM. reflexivity.
Qed.

Lemma prune_marked_root_has : forall mark keep t u A,
  mark [] = true -> keep [] A = true -> root_has A t ->
  prune_marked mark (select_inputs keep) t = Some u -> root_has A u.
Proof.
  intros mark keep [Gamma o ts] u A HM HK HA HE.
  rewrite prune_marked_root in HE by exact HM. inversion HE; subst u.
  unfold root_has, select_inputs. apply filter_In. auto.
Qed.

Lemma hole_rule_site : forall c t,
  valid_rule_site (fill c t) (context_address c, None).
Proof. intros c [Gamma o ts]. apply local_rule_site. exact I. Qed.

Lemma input_hole_rule_site : forall c t A,
  root_has A t -> valid_rule_site (fill c t) (context_address c, Some A).
Proof. intros c [Gamma o ts] A HA. now apply local_rule_site. Qed.

Lemma deep_hole_rule_site : forall c d t,
  valid_rule_site (fill c (fill d t))
    (context_address c ++ context_address d, None).
Proof.
  intros. split; [|exact I]. cbn. apply tree_addresses_spec. exists t.
  rewrite subtree_at_append, !subtree_at_hole. reflexivity.
Qed.

Lemma deep_output_hole_rule_site : forall c d t A,
  reflexive_context d ->
  valid_rule_site (fill c (put_output A (fill d t)))
    (context_address c ++ context_address d, None).
Proof.
  intros c [|Gamma o before d after] t A HD.
  - simpl. rewrite app_nil_r. apply hole_rule_site.
  - split; [|exact I]. cbn [fst]. apply tree_addresses_spec. exists t.
  rewrite subtree_at_append, subtree_at_hole.
  cbn [context_address fill put_output subtree_at].
  rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. apply subtree_at_hole.
Qed.

Lemma raw_rule_restriction_sites : forall r C Ps,
  raw_rule r C Ps -> exists sites, rule_restriction_support r C sites.
Proof.
  intros r C Ps HR. destruct HR.
  - exists [(context_address c, Some (Atom p))]. split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; simpl; auto|constructor].
    + intros mark keep HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM HK] _]. cbn in HM, HK.
      rewrite prune_at_rule_site by exact HM.
      eexists; eexists; split; [reflexivity|]. cbn [filter]. rewrite HK. apply r_id.
  - exists [(context_address c, Some Bot)]. split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; simpl; auto|constructor].
    + intros mark keep HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM HK] _]. cbn in HM, HK.
      rewrite prune_at_rule_site by exact HM.
      eexists; eexists; split; [reflexivity|]. cbn [filter]. rewrite HK. apply r_bot.
  - exists [(context_address c, Some (And A B))]. split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; simpl; auto|constructor].
    + intros mark keep HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM HK] _]. cbn in HM, HK.
      rewrite prune_at_rule_site by exact HM.
      eexists; eexists; split; [reflexivity|]. cbn [filter]. rewrite HK. apply r_and_input.
  - exists [(context_address c, None)]. split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; exact I|constructor].
    + intros mark keep HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM _] _]. cbn in HM.
      rewrite prune_at_rule_site by exact HM.
      eexists; eexists; split; [reflexivity|]. apply r_and_output.
  - exists [(context_address c, Some (Or A B))]. split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; simpl; auto|constructor].
    + intros mark keep HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM HK] _]. cbn in HM, HK.
      rewrite prune_at_rule_site by exact HM.
      eexists; eexists; split; [reflexivity|]. cbn [filter]. rewrite HK. apply r_or_input.
  - exists [(context_address c, None)]. split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; exact I|constructor].
    + intros mark keep HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM _] _]. cbn in HM.
      rewrite prune_at_rule_site by exact HM.
      eexists; eexists; split; [reflexivity|]. apply r_or_output_left.
  - exists [(context_address c, None)]. split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; exact I|constructor].
    + intros mark keep HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM _] _]. cbn in HM.
      rewrite prune_at_rule_site by exact HM.
      eexists; eexists; split; [reflexivity|]. apply r_or_output_right.
  - exists [(context_address c, None)]. split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; exact I|constructor].
    + intros mark keep HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM _] _]. cbn in HM.
      rewrite prune_at_rule_site by exact HM.
      eexists; eexists; split; [reflexivity|]. apply r_imp_output.
  - exists [(context_address c, Some (Imp A B))]. split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; simpl; auto|constructor].
    + intros mark keep HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM HK] _]. cbn in HM, HK.
      rewrite prune_at_rule_site by exact HM.
      eexists; eexists; split; [reflexivity|]. cbn [filter]. rewrite HK. apply r_imp_input.
  - exists [(context_address c, Some (Diamond A))]. split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; simpl; auto|constructor].
    + intros mark keep HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM HK] _]. cbn in HM, HK.
      rewrite prune_at_rule_site by exact HM.
      eexists; eexists; split; [reflexivity|]. cbn [filter]. rewrite HK. apply r_diamond_input.
  - exists [(context_address c, None)]. split; [simpl; lia|]. split.
    + constructor; [apply local_rule_site; exact I|constructor].
    + intros mark keep HS. rewrite Forall_cons_iff in HS.
      destruct HS as [[HM _] _]. cbn in HM.
      rewrite prune_at_rule_site by exact HM.
      eexists; eexists; split; [reflexivity|]. apply r_box_output.
  - exists [(context_address outer, None);
      (context_address outer ++ context_address path, None)].
    split; [simpl; lia|]. split.
    + constructor; [apply hole_rule_site|].
      constructor; [now apply deep_output_hole_rule_site|constructor].
    + intros mark keep HS. rewrite !Forall_cons_iff in HS.
      destruct HS as [[HM _] [[HP _] _]]. cbn in HM, HP.
      set (m := context_mark outer mark).
      set (sel := context_select outer (select_inputs keep)).
      assert (Hm : m [] = true).
      { unfold m. rewrite context_mark_at, app_nil_r. exact HM. }
      assert (Hp : context_mark path m [] = true).
      { unfold m. rewrite !context_mark_at, app_nil_r. exact HP. }
      destruct (prune_marked_root_exists (context_mark path m)
        (context_select path sel) t Hp) as [u Hu].
      pose proof (prune_marked_fill path m sel t u Hu) as HE.
      set (d := prune_context mark (select_inputs keep) outer).
      set (e := prune_context m sel path).
      assert (HC : prune_marked mark (select_inputs keep)
        (fill outer (put_output (Diamond A) (fill path t))) =
        Some (fill d (put_output (Diamond A) (fill e u)))).
      { unfold d, e. apply prune_marked_fill.
        fold m sel.
        rewrite prune_marked_put_output by exact Hm.
        rewrite HE. reflexivity. }
      exists (fill d (put_output (Diamond A) (fill e u))),
        [fill d (fill e (put_output A u))]. split; [exact HC|].
      apply r_prop_diamond.
      * apply reflexive_context_all.
      * eapply prune_marked_free; [exact H0|].
        unfold d, e. now apply prune_marked_fill.
  - exists [(context_address outer, Some (Box A));
      (context_address outer ++ context_address path, None)].
    split; [simpl; lia|]. split.
    + constructor; [now apply input_hole_rule_site|].
      constructor; [apply deep_hole_rule_site|constructor].
    + intros mark keep HS. rewrite !Forall_cons_iff in HS.
      destruct HS as [[HM HK] [[HP _] _]]. cbn in HM, HK, HP.
      set (m := context_mark outer mark).
      set (sel := context_select outer (select_inputs keep)).
      assert (Hm : m [] = true).
      { unfold m. rewrite context_mark_at, app_nil_r. exact HM. }
      assert (Hp : context_mark path m [] = true).
      { unfold m. rewrite !context_mark_at, app_nil_r. exact HP. }
      destruct (prune_marked_root_exists (context_mark path m)
        (context_select path sel) t Hp) as [u Hu].
      pose proof (prune_marked_fill path m sel t u Hu) as HE.
      set (d := prune_context mark (select_inputs keep) outer).
      set (e := prune_context m sel path).
      exists (fill d (fill e u)), [fill d (fill e (add_input A u))]. split.
      * unfold d, e. now apply prune_marked_fill.
      * apply r_prop_box.
        -- apply reflexive_context_all.
        -- destruct (fill path t) as [Gamma o ts] eqn:ET.
           rewrite prune_marked_root in HE by exact Hm.
           injection HE as EE. unfold e. rewrite <- EE.
           unfold root_has, sel. rewrite context_select_at, app_nil_r.
           unfold select_inputs. apply filter_In. auto.
Qed.

(** The finite marked-list interface permits repeated or invalid marks.
    Marking the root and all outputs gives a full reduced sequent and the
    precise rooted embedding, in addition to a reconstructed inference. *)
Theorem raw_rule_marked_restriction : forall r C Ps,
  raw_rule r C Ps -> full C ->
  exists sites,
    length sites <= rule_active_bound r /\
    Forall (valid_rule_site C) sites /\
    forall marked keep,
      In [] marked -> mark_outputs (mark_addresses marked) C ->
      Forall (keeps_rule_site (mark_addresses marked) keep) sites ->
      exists D Qs,
        prune_marked (mark_addresses marked) (select_inputs keep) C = Some D /\
        rule r D Qs /\ sequent_embedding D C /\
        nodes D <= 2 * length marked - 1.
Proof.
  intros r C Ps HR HF.
  destruct (raw_rule_restriction_sites r C Ps HR)
    as [sites [HL [HV HS]]]. exists sites. split; [exact HL|]. split; [exact HV|].
  intros marked keep Hroot Houtput Hsites.
  destruct (HS (mark_addresses marked) keep Hsites) as [D [Qs [HP HQ]]].
  assert (HD : full D) by (eapply prune_marked_full; eauto).
  exists D, Qs. split; [exact HP|]. split.
  - now apply rule_of_raw.
  - split.
    + split; [exact HD|]. split; [exact HF|].
      eapply prune_marked_embedding; [apply select_inputs_incl| |exact HP].
      now apply mark_addresses_spec.
    + now apply prune_marked_addresses_bound in HP.
Qed.

(** Changes of display are handled by choosing an actual displayed raw
    instance. Marks refer to that presentation; the final reduced sequent
    embeds into the user's original conclusion. The premise displays are
    retained as witnesses for subsequent inherited-node bookkeeping. *)
Theorem rule_marked_restriction : forall r C Ps,
  rule r C Ps ->
  exists C0 Ps0 sites,
    raw_rule r C0 Ps0 /\ display C0 C /\ Forall2 display Ps0 Ps /\
    length sites <= rule_active_bound r /\
    Forall (valid_rule_site C0) sites /\
    forall marked keep,
      In [] marked -> mark_outputs (mark_addresses marked) C0 ->
      Forall (keeps_rule_site (mark_addresses marked) keep) sites ->
      exists D Qs,
        prune_marked (mark_addresses marked) (select_inputs keep) C0 = Some D /\
        rule r D Qs /\ sequent_embedding D C /\
        nodes D <= 2 * length marked - 1.
Proof.
  intros r C Ps Hrule. inversion Hrule as [r' C' Ps' C0 Ps0 HR HC HP HF HFP]; subst.
  assert (HF0 : full C0) by (now apply (proj2 (display_full _ _ HC))).
  destruct (raw_rule_marked_restriction r C0 Ps0 HR HF0)
    as [sites [HL [HV HS]]].
  exists C0, Ps0, sites. split; [exact HR|]. split; [exact HC|].
  split; [exact HP|]. split; [exact HL|]. split; [exact HV|].
  intros marked keep Hroot Houtput Hsites.
  destruct (HS marked keep Hroot Houtput Hsites) as [D [Qs [HE [HQ [HD HN]]]]].
  exists D, Qs. split; [exact HE|]. split; [exact HQ|]. split; [|exact HN].
  destruct HD as [HDF [_ Hembed]]. split; [exact HDF|]. split; [exact HF|].
  eapply homeomorphic_embedding_trans; [exact Hembed|]. now apply display_embedding.
Qed.

Print Assumptions raw_rule_restriction_sites.
Print Assumptions raw_rule_marked_restriction.
Print Assumptions rule_marked_restriction.
