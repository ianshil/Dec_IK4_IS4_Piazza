From Stdlib Require Import Lists.List Sorting.Permutation Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus IS4.Nested.NestedStructural IS4.Nested.NestedWeakening.
Import ListNotations.
Scheme All for and.
Scheme All for ex.
Scheme All for Forall.

(** Rooted simulations may identify sibling nodes and replace one source
    edge by a possibly empty downward path. A source output must be mapped to the
    same target output. Extra target formulas and nodes are allowed. *)
Inductive tree_simulation : tree -> tree -> Prop :=
| simulation_node : forall Gamma Delta o p ts us,
    incl Gamma Delta -> (forall A, o = Some A -> p = Some A) ->
    Forall (fun s => exists c t,
      reflexive_context c /\ Node Delta p us = fill c t /\ tree_simulation s t) ts ->
    tree_simulation (Node Gamma o ts) (Node Delta p us).

Lemma simulation_root_has : forall s t A,
  tree_simulation s t -> root_has A s -> root_has A t.
Proof. intros s t A H. destruct H; simpl; auto. Qed.

Lemma simulation_focus : forall c s t,
  tree_simulation (fill c s) t ->
  exists d u, t = fill d u /\ tree_simulation s u /\
    (reflexive_context c -> reflexive_context d).
Proof.
  induction c as [|Gamma o before c IH after]; intros s t H.
  - exists Hole, t. repeat split; auto.
  - simpl in H. inversion H as [G D oo p ts us Hi Ho Hchildren]; subst.
    assert (Hin : In (fill c s) (before ++ fill c s :: after))
      by (apply in_or_app; right; now left).
    apply (proj1 (Forall_forall _ _) Hchildren) in Hin.
    destruct Hin as [d [u [Hd [E Hsu]]]].
    destruct (IH s u Hsu) as [e [v [Eu [Hv He]]]].
    exists (compose d e), v. split.
    + rewrite fill_compose, <- Eu. exact E.
    + split; [exact Hv |]. intros _. apply reflexive_context_all.
Qed.

Lemma simulation_erase : forall s t,
  tree_simulation s t -> tree_simulation (erase s) (erase t).
Proof.
  fix IH 3. intros s t H. destruct H as [G D o p ts us Hi Ho Hts].
  simpl. constructor; [exact Hi |intros A H; discriminate |].
  induction Hts as [|s ss Hs Hss IHss]; simpl; constructor; [|exact IHss].
  destruct Hs as [c [t [Hc [E Hst]]]].
  exists (erase_context c), (erase t). split.
  - apply reflexive_context_all.
  - split; [|now apply IH]. rewrite <- erase_fill, <- E. reflexivity.
Qed.

Lemma simulation_source_inputs : forall G D o ts t,
  incl G D -> tree_simulation (Node D o ts) t ->
  tree_simulation (Node G o ts) t.
Proof.
  intros G D o ts t Hin H. inversion H; subst. constructor; auto.
  eapply incl_tran; eassumption.
Qed.

Lemma simulation_source_children : forall G o ts us t,
  Permutation ts us -> tree_simulation (Node G o ts) t ->
  tree_simulation (Node G o us) t.
Proof.
  intros G o ts us t HP H. inversion H; subst. constructor; auto.
  eapply Permutation_Forall; eassumption.
Qed.

Lemma simulation_source_inside : forall c s u,
  (forall t, tree_simulation s t -> tree_simulation u t) ->
  forall t, tree_simulation (fill c s) t -> tree_simulation (fill c u) t.
Proof.
  induction c as [|G o before c IH after]; intros s u Hmap t Hsim;
    [now apply Hmap |]. simpl in *.
  inversion Hsim as [G' D oo p ts us Hi Ho Hchildren]; subst.
  constructor; [exact Hi |exact Ho |].
  apply Forall_app in Hchildren. destruct Hchildren as [Hb Hr].
  inversion Hr as [|a ass Ha Has]; subst.
  apply Forall_app. split; [exact Hb |]. constructor; [|exact Has].
  destruct Ha as [d [v [Hd [E Hv]]]].
  exists d, v. repeat split; auto. eapply IH; eauto.
Qed.

Theorem simulation_display_source : forall s t,
  display s t -> forall u, tree_simulation s u <-> tree_simulation t u.
Proof.
  intros s t H. induction H; intro target.
  - tauto.
  - symmetry. apply IHdisplay.
  - specialize (IHdisplay1 target). specialize (IHdisplay2 target). tauto.
  - split; apply simulation_source_inputs; intros A HA; apply H; exact HA.
  - split; apply simulation_source_children; auto using Permutation_sym.
  - split; apply simulation_source_inside; intro v; apply IHdisplay.
Qed.

Lemma simulation_target_extension : forall s t,
  tree_simulation s t -> forall u,
  tree_extension t u -> tree_simulation s u.
Proof.
  fix IH 3. intros s t H u He.
  destruct H as [G D o p ts us Hi Ho Hts].
  inversion He as [D' E p' us' vs extra HDE Huv Hex]; subst.
  constructor; [eapply incl_tran; eassumption |exact Ho |].
  induction Hts as [|s ss Hs Hss IHss]; constructor; [|exact IHss].
  destruct Hs as [c [v [Hc [Ecv Hsv]]]].
  assert (Hfocus : tree_extension (fill c v) (Node E p (vs ++ extra)))
    by (rewrite <- Ecv; exact He).
  destruct (extension_focus c v _ Hfocus) as [d [w [Ed [Hcd Hvw]]]].
  exists d, w. split; [apply reflexive_context_all |].
  split; [exact Ed |eapply IH; eassumption].
Qed.

Lemma simulation_erase_children_focus : forall before t after vs,
  map erase (before ++ t :: after) = map erase vs ->
  exists before' t' after',
    vs = before' ++ t' :: after' /\
    map erase before = map erase before' /\ erase t = erase t' /\
    map erase after = map erase after'.
Proof.
  induction before as [|s before IH]; intros t after [|v vs] E;
    simpl in E; try discriminate.
  - injection E as Et Ea. exists [], v, vs. simpl. auto.
  - injection E as Es E.
    destruct (IH t after vs E) as [bs [v' [as' [Ev [Eb [Et Ea]]]]]].
    exists (v :: bs), v', as'. simpl. subst vs. repeat split; congruence.
Qed.

Lemma simulation_erase_fill_decompose : forall c t u,
  erase (fill c t) = erase u ->
  exists c' t', u = fill c' t' /\
    erase_context c = erase_context c' /\ erase t = erase t'.
Proof.
  induction c as [|Gamma o before c IH after]; intros t u E.
  - exists Hole, u. simpl in *. auto.
  - destruct u as [Delta o' us]. cbn [fill erase] in E.
    injection E as EG E. subst Delta.
    destruct (simulation_erase_children_focus before (fill c t) after us E)
      as [bs [v [as' [Eu [Eb [Ev Ea]]]]]].
    destruct (IH t v Ev) as [c' [t' [Et [Ec Er]]]].
    exists (Under Gamma o' bs c' as'), t'. cbn [fill erase_context].
    subst us v. repeat split; congruence.
Qed.

Lemma simulation_repaint : forall s t,
  tree_simulation s t -> output_free s -> forall u,
  erase t = erase u -> tree_simulation s u.
Proof.
  fix IH 3. intros s t H Hfree u E.
  destruct H as [G D o p ts us Hi Ho Hts].
  destruct u as [Delta q vs]. simpl in E. inversion E; subst Delta.
  unfold output_free in Hfree. simpl in Hfree.
  destruct o; [simpl in Hfree; lia |].
  constructor; [exact Hi |intros A H; discriminate |].
  induction Hts as [|s ss Hs Hss IHss]; constructor.
  - destruct Hs as [c [v [Hc [Ecv Hsv]]]].
    assert (Ec : erase (fill c v) = erase (Node D q vs))
      by (rewrite <- Ecv; exact E).
    destruct (simulation_erase_fill_decompose c v _ Ec) as [d [w [Ed [Hcd Hvw]]]].
    exists d, w. split.
    + apply reflexive_context_all.
    + split; [exact Ed |]. eapply IH; [exact Hsv | |exact Hvw].
      unfold output_free. simpl in Hfree. lia.
  - apply IHss. simpl in *. lia.
Qed.

Lemma simulation_target_erased_extension : forall s t u,
  tree_simulation s t -> output_free s ->
  tree_extension (erase t) (erase u) -> tree_simulation s u.
Proof.
  intros s t u H Hfree He.
  assert (Hs : erase s = s) by (now apply erase_free).
  pose proof (simulation_erase s t H) as HE. rewrite Hs in HE.
  eapply simulation_repaint; [eapply simulation_target_extension; eassumption |exact Hfree |].
  rewrite erase_free; [reflexivity |apply erase_output_free].
Qed.

Lemma simulation_replace_child : forall Gamma o before after s t u,
  tree_simulation (Node Gamma o (before ++ s :: after)) u ->
  (exists c v, reflexive_context c /\ u = fill c v /\ tree_simulation t v) ->
  tree_simulation (Node Gamma o (before ++ t :: after)) u.
Proof.
  intros Gamma o before after s t u Hsim Ht.
  inversion Hsim as [G D oo p ts us Hi Ho Hts]; subst.
  constructor; [exact Hi |exact Ho |].
  apply Forall_app in Hts. destruct Hts as [Hb Hr].
  inversion Hr; subst. apply Forall_app. split; [exact Hb |].
  now constructor.
Qed.

Lemma simulation_focus_extension : forall c s t,
  tree_simulation (fill c s) t ->
  exists d u, t = fill d u /\ tree_simulation s u /\
    (reflexive_context c -> reflexive_context d) /\
    (forall s' u', tree_extension u u' -> tree_simulation s' u' ->
      tree_simulation (fill c s') (fill d u')).
Proof.
  induction c as [|G o before c IH after]; intros s t Hsim.
  - exists Hole, t. repeat split; auto.
  - simpl in Hsim.
    inversion Hsim as [G' D oo p ts us Hi Ho Hts]; subst.
    assert (Hfocus : In (fill c s) (before ++ fill c s :: after))
      by (apply in_or_app; right; now left).
    apply (proj1 (Forall_forall _ _) Hts) in Hfocus.
    destruct Hfocus as [d [v [Hd [Et Hsv]]]].
    destruct (IH s v Hsv) as [e [u [Ev [Hsu [He Hupdate]]]]].
    exists (compose d e), u. split.
    + rewrite fill_compose, <- Ev. exact Et.
    + split; [exact Hsu |]. split.
      * intros _. apply reflexive_context_all.
      * intros s' u' Heu Hs'u'. simpl.
        eapply simulation_replace_child.
        -- eapply simulation_target_extension; [exact Hsim |].
           rewrite Et, Ev, <- fill_compose.
           eapply context_extension_fill; [apply context_extension_refl |exact Heu].
        -- exists d, (fill e u'). split; [exact Hd |].
           split; [apply fill_compose |now apply Hupdate].
Qed.

Lemma simulation_erased_source : forall s t,
  tree_simulation s t -> tree_simulation (erase s) t.
Proof.
  intros s t H. eapply simulation_repaint with (t := erase t).
  - now apply simulation_erase.
  - apply erase_output_free.
  - rewrite erase_free; [reflexivity |apply erase_output_free].
Qed.

Lemma simulation_focus_repaint : forall c s t,
  tree_simulation (fill c s) t ->
  exists d u, t = fill d u /\ tree_simulation s u /\
    (reflexive_context c -> reflexive_context d) /\
    (forall s' u', tree_extension (erase u) (erase u') -> tree_simulation s' u' ->
      tree_simulation (fill (erase_context c) s') (fill (erase_context d) u')).
Proof.
  induction c as [|G o before c IH after]; intros s t Hsim.
  - exists Hole, t. repeat split; auto.
  - simpl in Hsim.
    inversion Hsim as [G' D oo p ts us Hi Ho Hts]; subst.
    assert (Hfocus : In (fill c s) (before ++ fill c s :: after))
      by (apply in_or_app; right; now left).
    apply (proj1 (Forall_forall _ _) Hts) in Hfocus.
    destruct Hfocus as [d [v [Hd [Et Hsv]]]].
    destruct (IH s v Hsv) as [e [u [Ev [Hsu [He Hupdate]]]]].
    exists (compose d e), u. split.
    + rewrite fill_compose, <- Ev. exact Et.
    + split; [exact Hsu |]. split.
      * intros _. apply reflexive_context_all.
      * intros s' u' Heu Hs'u'. simpl.
        assert (Hold : tree_simulation
          (erase (Node G o (before ++ fill c s :: after)))
          (fill (erase_context (compose d e)) u')).
        { eapply simulation_target_erased_extension.
          - exact (simulation_erased_source _ _ Hsim).
          - apply erase_output_free.
          - rewrite Et, Ev, <- fill_compose, !erase_fill.
            rewrite (erase_free_context (erase_context (compose d e))) by
              (unfold free_context, output_free; rewrite outputs_erased_context; reflexivity).
            eapply context_extension_fill; [apply context_extension_refl |exact Heu]. }
        simpl in Hold. rewrite map_app in Hold. simpl in Hold.
        eapply simulation_replace_child; [exact Hold |].
        exists (erase_context d), (fill (erase_context e) u'). split.
        -- apply reflexive_context_all.
        -- split; [rewrite erase_compose; apply fill_compose |now apply Hupdate].
Qed.

Definition repaint_root (o : option formula) (t : tree) :=
  match t with Node G _ ts => Node G o ts end.
Definition repaint_outer (o : option formula) (c : context) :=
  match c with
  | Hole => Hole
  | Under G _ before d after => Under G o before d after
  end.
Lemma repaint_fill : forall o c t,
  strict_context c -> repaint_root o (fill c t) = fill (repaint_outer o c) t.
Proof. intros o [|G p before d after] t H; [contradiction |reflexivity]. Qed.

(** Collapsing simulations can map a source child to the target root.
    Repainting that root is safe only when source children carry no output. *)
Lemma simulation_repaint_roots : forall G D o p ts us o' p',
  tree_simulation (Node G o ts) (Node D p us) ->
  (forall A, o' = Some A -> p' = Some A) ->
  Forall output_free ts ->
  tree_simulation (Node G o' ts) (Node D p' us).
Proof.
  intros G D o p ts us o' p' H Ho' Hfree.
  inversion H as [G0 D0 o0 p0 ts0 us0 Hi Ho Hts]; subst.
  constructor; auto. apply Forall_forall. intros s Hs.
  pose proof (proj1 (Forall_forall _ _) Hfree s Hs) as Hsf.
  apply (proj1 (Forall_forall _ _) Hts) in Hs.
  destruct Hs as [c [t [Hc [E Hst]]]].
  assert (HE : erase (fill c t) = erase (Node D p' us)) by (rewrite <- E; reflexivity).
  destruct (simulation_erase_fill_decompose c t _ HE)
    as [d [u [Ed [Hcd Htu]]]].
  exists d, u. split; [apply reflexive_context_all |].
  split; [exact Ed |]. eapply simulation_repaint; eassumption.
Qed.

Lemma simulation_extend_target_root : forall s t,
  tree_simulation s t -> forall Delta extra,
  tree_simulation s (extend_root Delta extra t).
Proof.
  fix IH 3. intros s t H Delta extra.
  destruct H as [G D o p ts us Hi Ho Hts].
  simpl. constructor.
  - intros A HA. apply in_or_app. left. now apply Hi.
  - exact Ho.
  - induction Hts as [|s ss Hs Hss IHss]; constructor; [|exact IHss].
    destruct Hs as [c [t [Hc [E Hst]]]].
    destruct c as [|G' o' before inner after].
    + simpl in E. subst t.
      exists Hole, (extend_root Delta extra (Node D p us)).
      split; [apply reflexive_context_all |]. split; [reflexivity |now apply IH].
    + exists (extend_context Delta extra (Under G' o' before inner after)), t.
      split; [apply reflexive_context_all |]. split; [|exact Hst].
      change (extend_root Delta extra (Node D p us) =
        fill (extend_context Delta extra (Under G' o' before inner after)) t).
      rewrite E. apply extend_fill. discriminate.
Qed.

Lemma simulation_input_roots : forall G D o p ts us G' D',
  tree_simulation (Node G o ts) (Node D p us) ->
  incl D D' -> incl G' D' ->
  tree_simulation (Node G' o ts) (Node D' p us).
Proof.
  intros G D o p ts us G' D' H HDD' HGD'.
  assert (He : tree_extension (Node D p us) (Node D' p us)).
  { replace (Node D' p us) with (Node D' p (us ++ [])) by now rewrite app_nil_r.
    constructor; [exact HDD' | |constructor].
    clear H. induction us; constructor; auto using extension_refl. }
  pose proof (simulation_target_extension _ _ H _ He) as HS.
  inversion HS; subst. now constructor.
Qed.

Lemma simulation_add_input_roots : forall s t A,
  tree_simulation s t -> tree_simulation (add_input A s) (add_input A t).
Proof.
  intros [G o ts] [D p us] A H. simpl.
  eapply simulation_input_roots; [exact H | |].
  - intros X HX. now right.
  - inversion H as [G0 D0 o0 p0 ts0 us0 Hi Ho Hts]; subst.
    intros X [<- |HX]; [now left |right; now apply Hi].
Qed.

Lemma simulation_output_free_children : forall G o ts,
  output_free (Node G o ts) -> Forall output_free ts.
Proof.
  intros G o ts H. unfold output_free in H. simpl in H.
  induction ts as [|s ts IH]; constructor.
  - unfold output_free. simpl in H. lia.
  - apply IH. simpl in H |- *. lia.
Qed.

Lemma simulation_put_output_roots : forall s t A,
  tree_simulation s t -> output_free s ->
  tree_simulation (put_output A s) (put_output A t).
Proof.
  intros [G o ts] [D p us] A H Hfree. simpl.
  eapply simulation_repaint_roots; [exact H |congruence |].
  now apply (simulation_output_free_children G o ts).
Qed.

Lemma simulation_append_child : forall G D o p ts us s t,
  tree_simulation (Node G o ts) (Node D p us) ->
  tree_simulation s t ->
  tree_simulation (Node G o (s :: ts)) (Node D p (us ++ [t])).
Proof.
  intros G D o p ts us s t Hsim Hst.
  pose proof (simulation_extend_target_root _ _ Hsim [] [t]) as HE.
  change (tree_simulation (Node G o ts) (Node (D ++ []) p (us ++ [t]))) in HE.
  rewrite app_nil_r in HE. inversion HE; subst.
  constructor; auto. constructor; [|assumption].
  exists (Under D p us Hole []), t. repeat split; auto using reflexive_context_all.
Qed.

Lemma simulation_focus_both : forall c s t,
  tree_simulation (fill c s) t ->
  exists d u, t = fill d u /\ tree_simulation s u /\
    (reflexive_context c -> reflexive_context d) /\
    (forall s' u', tree_extension u u' -> tree_simulation s' u' ->
      tree_simulation (fill c s') (fill d u')) /\
    (forall s' u', tree_extension (erase u) (erase u') -> tree_simulation s' u' ->
      tree_simulation (fill (erase_context c) s') (fill (erase_context d) u')).
Proof.
  induction c as [|G o before c IH after]; intros s t Hsim.
  - exists Hole, t. repeat split; auto.
  - simpl in Hsim.
    inversion Hsim as [G' D oo p ts us Hi Ho Hts]; subst.
    assert (Hfocus : In (fill c s) (before ++ fill c s :: after))
      by (apply in_or_app; right; now left).
    apply (proj1 (Forall_forall _ _) Hts) in Hfocus.
    destruct Hfocus as [d [v [Hd [Et Hsv]]]].
    destruct (IH s v Hsv) as [e [u [Ev [Hsu [He [Hupdate Hrepaint]]]]]].
    exists (compose d e), u. split.
    + rewrite fill_compose, <- Ev. exact Et.
    + split; [exact Hsu |]. split.
      * intros _. apply reflexive_context_all.
      * split.
        -- intros s' u' Heu Hs'u'. simpl.
        eapply simulation_replace_child.
           ++ eapply simulation_target_extension; [exact Hsim |].
           rewrite Et, Ev, <- fill_compose.
           eapply context_extension_fill; [apply context_extension_refl |exact Heu].
           ++ exists d, (fill e u'). split; [exact Hd |].
           split; [apply fill_compose |now apply Hupdate].


        -- intros s' u' Heu Hs'u'. simpl.
        assert (Hold : tree_simulation
          (erase (Node G o (before ++ fill c s :: after)))
          (fill (erase_context (compose d e)) u')).
        { eapply simulation_target_erased_extension.
          - exact (simulation_erased_source _ _ Hsim).
          - apply erase_output_free.
          - rewrite Et, Ev, <- fill_compose, !erase_fill.
            rewrite (erase_free_context (erase_context (compose d e))) by
              (unfold free_context, output_free; rewrite outputs_erased_context; reflexivity).
            eapply context_extension_fill; [apply context_extension_refl |exact Heu]. }
        simpl in Hold. rewrite map_app in Hold. simpl in Hold.
        eapply simulation_replace_child; [exact Hold |].
        exists (erase_context d), (fill (erase_context e) u'). split.
           ++ apply reflexive_context_all.
           ++ split; [rewrite erase_compose; apply fill_compose |now apply Hrepaint].
Qed.
