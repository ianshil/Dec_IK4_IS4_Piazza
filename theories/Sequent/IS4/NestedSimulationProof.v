From Stdlib Require Import Lists.List Sorting.Permutation Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus IS4.Nested.NestedStructural
  IS4.Nested.NestedWeakening IS4.Nested.NestedIdentity IS4.Nested.NestedProofInduction IS4.Nested.NestedSimulation.
Import ListNotations.

Lemma full_output_erase_context : forall c Gamma A ts,
  full (fill c (Node Gamma (Some A) ts)) -> erase_context c = c.
Proof.
  intros c Gamma A ts HF. apply erase_free_context.
  unfold free_context, output_free, full in *.
  rewrite outputs_fill in HF. simpl in HF. lia.
Qed.

Lemma rule_displayed_conclusion : forall r C D Ps,
  raw_rule r C Ps -> display C D -> full D -> rule r D Ps.
Proof.
  intros r C D Ps Hr HD HF.
  eapply rule_change_conclusion; [|exact HD]. apply rule_of_raw; [exact Hr |].
  now apply (proj2 (display_full _ _ HD)).
Qed.

Lemma rule_displayed_premises : forall r C Ps Qs,
  rule r C Ps -> Forall2 display Ps Qs -> rule r C Qs.
Proof.
  intros r C Ps Qs Hr HD. destruct Hr as [r C Ps C0 Ps0 Hraw HC HP HF HPF].
  eapply rule_display with (C0 := C0) (Ps0 := Ps0); auto.
  - clear Hraw HPF. revert Qs HD. induction HP; intros Qs HD; inversion HD; subst; constructor; eauto using display_trans.
  - clear Hraw HP. induction HD; inversion HPF; subst; constructor; auto.
    now apply (proj1 (display_full _ _ H)).
Qed.

Lemma rule_retained_input : forall r c A Delta o ts Ps,
  raw_rule r (fill c (Node (A :: Delta) o ts)) Ps ->
  In A Delta -> full (fill c (Node Delta o ts)) ->
  rule r (fill c (Node Delta o ts)) Ps.
Proof.
  intros. eapply rule_displayed_conclusion; eauto using display_input_member.
Qed.

Lemma simulation_input_change : forall c s T,
  tree_simulation (fill c s) T ->
  exists d u, T = fill d u /\ tree_simulation s u /\
    (reflexive_context c -> reflexive_context d) /\
    (forall s' u', tree_extension u u' -> tree_simulation s' u' ->
      tree_simulation (fill c s') (fill d u')) /\
    (forall s' u', tree_extension (erase u) (erase u') -> tree_simulation s' u' ->
      tree_simulation (fill (erase_context c) s') (fill (erase_context d) u')).
Proof. exact simulation_focus_both. Qed.

Lemma erase_twice : forall t, erase (erase t) = erase t.
Proof. intro t. apply erase_free, erase_output_free. Qed.

Lemma erase_children_twice : forall ts, map erase (map erase ts) = map erase ts.
Proof. induction ts; simpl; [reflexivity |now rewrite erase_twice, IHts]. Qed.

Lemma extension_append_child : forall Delta p us t,
  output_free t -> tree_extension (Node Delta p us) (Node Delta p (us ++ [t])).
Proof.
  intros Delta p us t Ht. constructor; [apply incl_refl | |now constructor].
  induction us; constructor; auto using extension_refl.
Qed.

Lemma displayed_append_child : forall d Delta p us t,
  display (fill d (Node Delta p (t :: us))) (fill d (Node Delta p (us ++ [t]))).
Proof. intros. apply display_inside, display_children, Permutation_cons_append. Qed.

Lemma erase_put_output : forall A t, erase (put_output A t) = erase t.
Proof. intros A [G o ts]. reflexivity. Qed.

Lemma output_free_context_part : forall c t,
  output_free (fill c t) -> free_context c /\ output_free t.
Proof.
  intros c t H. unfold free_context, output_free in *. rewrite outputs_fill in H. lia.
Qed.

Lemma full_root_restore : forall Gamma A ts,
  full (Node Gamma (Some A) ts) -> put_output A (erase (Node Gamma (Some A) ts)) =
    Node Gamma (Some A) ts.
Proof.
  intros Gamma A ts HF. simpl. rewrite erased_children_free; [reflexivity |].
  unfold full in HF. simpl in HF. lia.
Qed.

Lemma erase_context_twice : forall c, erase_context (erase_context c) = erase_context c.
Proof.
  intro c. apply erase_free_context. unfold free_context, output_free.
  rewrite outputs_erased_context. reflexivity.
Qed.

Lemma simulation_full_output_children : forall c G A ts,
  full (fill c (Node G (Some A) ts)) -> Forall output_free ts.
Proof.
  intros c G A ts HF.
  assert (HZ : fold_right (fun t n => outputs t + n) 0 ts = 0).
  { unfold full in HF. rewrite outputs_fill in HF. simpl in HF. lia. }
  clear HF. induction ts as [|s ts IH]; constructor.
  - unfold output_free. simpl in HZ. lia.
  - apply IH. simpl in HZ. lia.
Qed.

Lemma simulation_erased_children_free : forall ts, Forall output_free (map erase ts).
Proof. intros ts. apply Forall_map, Forall_forall. intros; apply erase_output_free. Qed.

Theorem raw_rule_simulation : forall r C Ps,
  raw_rule r C Ps -> full C -> forall T,
  tree_simulation C T -> full T ->
  exists Qs, rule r T Qs /\ Forall2 tree_simulation Ps Qs.
Proof.
  intros r C Ps Hr. destruct Hr; intros HC T Hsim HT.
  - destruct (simulation_focus c _ _ Hsim) as [d [u [-> [Hu Hd]]]].
    destruct u as [Delta q us]. inversion Hu as [G D oo p' ts' us' Hi Ho Hts]; subst.
    specialize (Ho (Atom p) eq_refl). subst q.
    exists []. split; [apply rule_id_member; [apply Hi; now left |exact HT] |constructor].
  - destruct (simulation_focus c _ _ Hsim) as [d [u [-> [Hu Hd]]]].
    destruct u as [Delta p us]. inversion Hu as [G D oo p' ts' us' Hi Ho Hts]; subst.
    exists []. split; [|constructor].
    eapply rule_retained_input; [apply r_bot |apply Hi; now left |exact HT].
  - destruct (simulation_focus_both c _ _ Hsim)
      as [d [u [-> [Hu [Hd [Hupdate Hrepaint]]]]]].
    destruct u as [Delta p us]. inversion Hu as [G D oo p' ts' us' Hi Ho Hts]; subst.
    exists [fill d (Node (A :: B :: Delta) p us)]. split.
    + eapply rule_retained_input; [apply r_and_input |apply Hi; now left |exact HT].
    + constructor; [|constructor]. apply Hupdate.
      * apply extension_input_inclusion. intros X HX. now right; right.
      * eapply simulation_input_roots; [exact Hu | |].
        -- intros X HX. now right; right.
        -- intros X [<- |[<- |HX]]; simpl; auto. right; right. apply Hi. now right.
  - destruct (simulation_focus_both c _ _ Hsim)
      as [d [u [-> [Hu [Hd [Hupdate Hrepaint]]]]]].
    destruct u as [Delta p us]. inversion Hu as [G D oo p' ts' us' Hi Ho Hts]; subst.
    specialize (Ho (And A B) eq_refl). subst p.
    pose proof (full_output_erase_context _ _ _ _ HC) as EC.
    pose proof (full_output_erase_context _ _ _ _ HT) as ED.
    exists [fill d (Node Delta (Some A) us); fill d (Node Delta (Some B) us)]. split.
    + apply rule_of_raw; [apply r_and_output |exact HT].
    + apply Forall2_cons.
      * rewrite <- EC, <- ED. apply Hrepaint; [apply extension_refl |].
        eapply simulation_repaint_roots; [exact Hu |congruence |].
        eapply simulation_full_output_children; exact HC.
      * apply Forall2_cons; [|constructor].
        rewrite <- EC, <- ED. apply Hrepaint; [apply extension_refl |].
        eapply simulation_repaint_roots; [exact Hu |congruence |].
        eapply simulation_full_output_children; exact HC.
  - destruct (simulation_focus_both c _ _ Hsim)
      as [d [u [-> [Hu [Hd [Hupdate Hrepaint]]]]]].
    destruct u as [Delta p us]. inversion Hu as [G D oo p' ts' us' Hi Ho Hts]; subst.
    exists [fill d (Node (A :: Delta) p us); fill d (Node (B :: Delta) p us)]. split.
    + eapply rule_retained_input; [apply r_or_input |apply Hi; now left |exact HT].
    + apply Forall2_cons.
      * apply Hupdate; [apply extension_input_inclusion; intros X HX; now right |].
        eapply simulation_input_roots; [exact Hu |intros X HX; now right |].
        intros X [<- |HX]; [now left |right; apply Hi; now right].
      * apply Forall2_cons; [|constructor].
        apply Hupdate; [apply extension_input_inclusion; intros X HX; now right |].
        eapply simulation_input_roots; [exact Hu |intros X HX; now right |].
        intros X [<- |HX]; [now left |right; apply Hi; now right].
  - destruct (simulation_focus_both c _ _ Hsim)
      as [d [u [-> [Hu [Hd [Hupdate Hrepaint]]]]]].
    destruct u as [Delta p us]. inversion Hu as [G D oo p' ts' us' Hi Ho Hts]; subst.
    specialize (Ho (Or A B) eq_refl). subst p.
    pose proof (full_output_erase_context _ _ _ _ HC) as EC.
    pose proof (full_output_erase_context _ _ _ _ HT) as ED.
    exists [fill d (Node Delta (Some A) us)]. split.
    + apply rule_of_raw; [apply r_or_output_left |exact HT].
    + constructor; [|constructor]. rewrite <- EC, <- ED. apply Hrepaint;
        [apply extension_refl |].
      eapply simulation_repaint_roots; [exact Hu |congruence |].
        eapply simulation_full_output_children; exact HC.
  - destruct (simulation_focus_both c _ _ Hsim)
      as [d [u [-> [Hu [Hd [Hupdate Hrepaint]]]]]].
    destruct u as [Delta p us]. inversion Hu as [G D oo p' ts' us' Hi Ho Hts]; subst.
    specialize (Ho (Or A B) eq_refl). subst p.
    pose proof (full_output_erase_context _ _ _ _ HC) as EC.
    pose proof (full_output_erase_context _ _ _ _ HT) as ED.
    exists [fill d (Node Delta (Some B) us)]. split.
    + apply rule_of_raw; [apply r_or_output_right |exact HT].
    + constructor; [|constructor]. rewrite <- EC, <- ED. apply Hrepaint;
        [apply extension_refl |].
      eapply simulation_repaint_roots; [exact Hu |congruence |].
        eapply simulation_full_output_children; exact HC.
  - destruct (simulation_focus_both c _ _ Hsim)
      as [d [u [-> [Hu [Hd [Hupdate Hrepaint]]]]]].
    destruct u as [Delta p us]. inversion Hu as [G D oo p' ts' us' Hi Ho Hts]; subst.
    specialize (Ho (Imp A B) eq_refl). subst p.
    pose proof (full_output_erase_context _ _ _ _ HC) as EC.
    pose proof (full_output_erase_context _ _ _ _ HT) as ED.
    exists [fill d (Node (A :: Delta) (Some B) us)]. split.
    + apply rule_of_raw; [apply r_imp_output |exact HT].
    + constructor; [|constructor]. rewrite <- EC, <- ED. apply Hrepaint.
      * apply extension_input_inclusion. intros X HX. now right.
      * pose proof (simulation_add_input_roots _ _ A Hu) as Ha.
        simpl in Ha. eapply simulation_repaint_roots; [exact Ha |congruence |].
        eapply simulation_full_output_children; exact HC.
  - destruct (simulation_focus_both c _ _ Hsim)
      as [d [u [-> [Hu [Hd [Hupdate Hrepaint]]]]]].
    destruct u as [Delta p us]. inversion Hu as [G D oo p' ts' us' Hi Ho Hts]; subst.
    exists [fill (erase_context d) (Node (Imp A B :: Delta) (Some A) (map erase us));
      fill d (Node (B :: Delta) p us)]. split.
    + eapply rule_retained_input; [apply r_imp_input |apply Hi; now left |exact HT].
    + constructor.
      * apply Hrepaint.
        -- simpl. rewrite erase_children_twice. apply extension_input_inclusion.
           intros X HX. now right.
        -- pose proof (simulation_erase _ _ Hu) as HE. simpl in HE.
           eapply simulation_repaint_roots; [|congruence |apply simulation_erased_children_free].
           eapply simulation_input_roots; [exact HE |intros X HX; now right |].
           intros X HX. right. now apply Hi.
      * constructor; [|constructor]. apply Hupdate.
        -- apply extension_input_inclusion. intros X HX. now right.
        -- eapply simulation_input_roots; [exact Hu |intros X HX; now right |].
           intros X [<- |HX]; [now left |right; apply Hi; now right].
  - destruct (simulation_focus_both c _ _ Hsim)
      as [d [u [-> [Hu [Hd [Hupdate Hrepaint]]]]]].
    destruct u as [Delta p us]. inversion Hu as [G D oo p' ts' us' Hi Ho Hts]; subst.
    exists [fill d (Node Delta p (us ++ [input_leaf [A]]))]. split.
    + eapply rule_displayed_premises.
      * eapply rule_retained_input; [apply r_diamond_input |apply Hi; now left |exact HT].
      * constructor; [apply displayed_append_child |constructor].
    + constructor; [|constructor]. apply Hupdate.
      * apply extension_append_child. reflexivity.
      * apply simulation_append_child.
        -- eapply simulation_source_inputs; [|exact Hu]. intros X HX. now right.
        -- constructor; [apply incl_refl |intros X H; discriminate |constructor].
  - destruct (simulation_focus_both c _ _ Hsim)
      as [d [u [-> [Hu [Hd [Hupdate Hrepaint]]]]]].
    destruct u as [Delta p us]. inversion Hu as [G D oo p' ts' us' Hi Ho Hts]; subst.
    specialize (Ho (Box A) eq_refl). subst p.
    pose proof (full_output_erase_context _ _ _ _ HC) as EC.
    pose proof (full_output_erase_context _ _ _ _ HT) as ED.
    exists [fill d (Node Delta None (us ++ [formula_sequent A]))]. split.
    + eapply rule_displayed_premises.
      * apply rule_of_raw; [apply r_box_output |exact HT].
      * constructor; [apply displayed_append_child |constructor].
    + constructor; [|constructor]. rewrite <- EC, <- ED. apply Hrepaint.
      * simpl. rewrite map_app. apply extension_append_child. reflexivity.
      * apply simulation_append_child.
        -- eapply simulation_repaint_roots; [exact Hu |intros X H; discriminate |].
           eapply simulation_full_output_children; exact HC.
        -- constructor; [apply incl_refl |congruence |constructor].
  - destruct (output_free_context_part _ _ H0) as [Houter Hbase].
    destruct (output_free_context_part _ _ Hbase) as [Hpath Ht].
    pose proof (erase_free_context _ Houter) as Eouter.
    pose proof (erase_free_context _ Hpath) as Epath.
    destruct (simulation_focus_both outer _ _ Hsim)
      as [d [u [ET [Hu [Hd [Hupdate Hrepaint]]]]]]. subst T.
    assert (HS : tree_simulation (fill path t) u).
    { pose proof (simulation_erased_source _ _ Hu) as HS.
      rewrite erase_put_output, (erase_free _ Hbase) in HS. exact HS. }
    destruct u as [Delta p us].
    destruct (fill path t) as [G o ts] eqn:Esource.
    simpl in Hu. inversion Hu as [G' D oo p' ts' us' Hi Ho Hts]; subst.
    specialize (Ho (Diamond A) eq_refl). subst p.
    pose proof (full_output_erase_context _ _ _ _ HT) as ED.
    assert (HFu : full (Node Delta (Some (Diamond A)) us)).
    { unfold full in *. rewrite outputs_fill in HT. simpl in *. lia. }
    rewrite <- Esource in HS.
    destruct (simulation_focus_both path t _ HS)
      as [e [v [EU [Hv [He [Hinner Hinnerpaint]]]]]].
    assert (Hestrict : reflexive_context e) by now apply He.
    exists [fill d (fill (erase_context e) (put_output A (erase v)))]. split.
    + assert (HR : rule PropDiamond
        (fill d (put_output (Diamond A) (fill (erase_context e) (erase v))))
        [fill d (fill (erase_context e) (put_output A (erase v)))]).
      { apply rule_of_raw.
        - apply r_prop_diamond.
          + apply reflexive_context_all.
          + apply free_context_fill.
            * rewrite <- ED. unfold free_context, output_free.
              rewrite outputs_erased_context. reflexivity.
            * rewrite <- erase_fill. apply erase_output_free.
        - rewrite <- erase_fill, <- EU, full_root_restore by exact HFu. exact HT. }
      rewrite <- erase_fill, <- EU, full_root_restore in HR by exact HFu. exact HR.
    + constructor; [|constructor]. rewrite <- Eouter, <- ED. apply Hrepaint.
      * rewrite EU, !erase_fill, erase_context_twice, erase_put_output, erase_twice.
        apply extension_refl.
      * rewrite <- Epath. apply Hinnerpaint.
        -- rewrite erase_put_output, erase_twice. apply extension_refl.
        -- apply simulation_put_output_roots; [|exact Ht].
           pose proof (simulation_erase _ _ Hv) as HV.
           rewrite (erase_free _ Ht) in HV. exact HV.
  - destruct (simulation_focus_both outer _ _ Hsim)
      as [d [u [ET [Hu [Hd [Hupdate Hrepaint]]]]]]. subst T.
    destruct (simulation_focus_both path t u Hu)
      as [e [v [EU [Hv [He [Hinner Hinnerpaint]]]]]].
    exists [fill d (fill e (add_input A v))]. split.
    + rewrite EU in HT |- *. apply rule_of_raw; [|exact HT].
      apply r_prop_box; [now apply He |].
      rewrite <- EU. eapply simulation_root_has; eassumption.
    + constructor; [|constructor]. apply Hupdate.
      * rewrite EU. apply extension_inside.
        destruct v. apply extension_input_inclusion. intros X HX. now right.
      * apply Hinner.
        -- destruct v. apply extension_input_inclusion. intros X HX. now right.
        -- now apply simulation_add_input_roots.
Qed.

(** Native height-preserving proof transport. The relation permits world
    identification, path contraction, and path extension. The conclusion
    remains a full sequent of the IS4 calculus; the empty propagation path
    is essential when source edges collapse. No labelled-to-nested
    translation is assumed. *)
Theorem derivation_simulation : forall C h,
  derivation C h -> forall T, tree_simulation C T -> full T ->
  inhabited (derivation T h).
Proof.
  intros C h d.
  eapply (derivation_ind_raw
    (fun h C => forall T, tree_simulation C T -> full T -> provable_height h T));
    [| | | |exact d].
  - intros n S U HD IH T Hsim HT. apply IH; [|exact HT].
    now apply (proj2 (simulation_display_source S U HD T)).
  - intros r S Hr HS T Hsim HT.
    destruct (raw_rule_simulation _ _ _ Hr HS _ Hsim HT) as [Qs [Hrule Hqs]].
    inversion Hqs; subst. constructor. now apply (d_initial r).
  - intros r S P n Hr HS IH T Hsim HT.
    destruct (raw_rule_simulation _ _ _ Hr HS _ Hsim HT) as [Qs [Hrule Hqs]].
    inversion Hqs as [|P' Q rest rest' HP Hrest]; subst.
    inversion Hrest; subst.
    pose proof (rule_premises_full _ _ _ Hrule) as HF. inversion HF; subst.
    destruct (IH Q HP H1) as [dq]. constructor. eapply d_unary; eassumption.
  - intros r S P Q n m Hr HS IHP IHQ T Hsim HT.
    destruct (raw_rule_simulation _ _ _ Hr HS _ Hsim HT) as [Qs [Hrule Hqs]].
    inversion Hqs as [|P' P'' rest rest' HP Hrest]; subst.
    inversion Hrest as [|Q' Q'' rest2 rest2' HQ Hrest2]; subst.
    inversion Hrest2; subst.
    pose proof (rule_premises_full _ _ _ Hrule) as HF.
    inversion HF as [|p ps HFp HFrest]; subst.
    inversion HFrest as [|q qs HFq HFrest2]; subst.
    destruct (IHP P'' HP HFp) as [dp]. destruct (IHQ Q'' HQ HFq) as [dq].
    constructor. eapply d_binary; eassumption.
Qed.

Corollary provable_simulation : forall C T,
  tree_simulation C T -> full T -> provable C -> provable T.
Proof.
  intros C T Hsim HT [h [d]]. exists h. now apply (derivation_simulation C h d).
Qed.
