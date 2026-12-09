From Stdlib Require Import Lists.List Sorting.Permutation Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus IS4.Nested.NestedIdentity IS4.Nested.NestedStructural IS4.Nested.NestedOccurrences IS4.Nested.CutReduction.
Import ListNotations.

(** Output reassignment changes neither inputs nor the underlying tree. *)
Lemma erase_children_focus : forall before t after vs,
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

Lemma erase_fill_decompose : forall c t u,
  erase (fill c t) = erase u ->
  exists c' t', u = fill c' t' /\
    erase_context c = erase_context c' /\ erase t = erase t'.
Proof.
  induction c as [|Gamma o before c IH after]; intros t u E.
  - exists Hole, u. simpl in *. auto.
  - destruct u as [Delta o' us]. cbn [fill erase] in E.
    injection E as EG E. subst Delta.
    destruct (erase_children_focus before (fill c t) after us E)
      as [bs [v [as' [Eu [Eb [Ev Ea]]]]]].
    destruct (IH t v Ev) as [c' [t' [Et [Ec Er]]]].
    exists (Under Gamma o' bs c' as'), t'. cbn [fill erase_context].
    subst us v. repeat split; congruence.
Qed.

Definition repaint_display s t := forall u, erase s = erase u ->
  exists v, erase t = erase v /\ display u v.

Lemma repaint_display_inputs : forall Gamma Delta o ts,
  same_inputs Gamma Delta -> repaint_display (Node Gamma o ts) (Node Delta o ts).
Proof.
  intros Gamma Delta o ts H [Xi p us] E. cbn [erase] in E.
  injection E as EG Et. subst Xi. exists (Node Delta p us). split.
  - cbn [erase]. now rewrite Et.
  - now apply display_inputs.
Qed.

Lemma repaint_display_children : forall Gamma o ts us,
  Permutation ts us -> repaint_display (Node Gamma o ts) (Node Gamma o us).
Proof.
  intros Gamma o ts us H [Xi p vs] E. cbn [erase] in E.
  injection E as EG Et. subst Xi.
  assert (HP : Permutation (map erase us) (map erase vs)).
  { rewrite <- Et. apply Permutation_map. now apply Permutation_sym. }
  destruct (Permutation_map_inv erase _ HP) as [ws [Ew Hw]].
  exists (Node Gamma p ws). split; [cbn [erase]; now rewrite Ew |].
  now apply display_children.
Qed.

Lemma repaint_display_inside : forall c s t,
  repaint_display s t -> repaint_display (fill c s) (fill c t).
Proof.
  intros c s t H u E.
  destruct (erase_fill_decompose c s u E) as [c' [s' [Eu [Ec Es]]]].
  destruct (H s' Es) as [t' [Et HD]].
  exists (fill c' t'). split.
  - rewrite !erase_fill, Ec, Et. reflexivity.
  - subst u. now apply display_inside.
Qed.

Lemma display_repaint_both : forall s t, display s t ->
  repaint_display s t /\ repaint_display t s.
Proof.
  intros s t H. induction H.
  - split; intros u E; exists u; auto using display_refl.
  - tauto.
  - destruct IHdisplay1 as [Hst Hts]. destruct IHdisplay2 as [Htu Hut].
    split; intros v E.
    + destruct (Hst v E) as [w [Ew Hvw]].
      destruct (Htu w Ew) as [x [Ex Hwx]]. exists x.
      split; eauto using display_trans.
    + destruct (Hut v E) as [w [Ew Hvw]].
      destruct (Hts w Ew) as [x [Ex Hwx]]. exists x.
      split; eauto using display_trans.
  - split; apply repaint_display_inputs; [exact H |].
    intro A. symmetry. apply H.
  - split; apply repaint_display_children; auto using Permutation_sym.
  - destruct IHdisplay as [Hst Hts]. split; now apply repaint_display_inside.
Qed.

Lemma display_repaint : forall s t, display s t -> forall u,
  erase t = erase u -> exists v, erase s = erase v /\ display v u.
Proof.
  intros s t H u E. destruct (proj2 (display_repaint_both s t H) u E)
    as [v [Ev Hv]]. exists v. auto using display_sym.
Qed.

Definition bottom_only t :=
  ~ some_node (fun _ o => exists A, o = Some A /\ A <> Bot) t.

Lemma bottom_only_display : forall s t,
  display s t -> (bottom_only s <-> bottom_only t).
Proof.
  intros s t H. unfold bottom_only. rewrite (some_node_display (fun _ o => exists A, o = Some A /\ A <> Bot)
    ltac:(intros; reflexivity) s t H). reflexivity.
Qed.

Lemma bottom_only_fill : forall c t,
  bottom_only (fill c t) <->
  ~ some_context (fun _ o => exists A, o = Some A /\ A <> Bot) c /\ bottom_only t.
Proof. intros. unfold bottom_only. rewrite some_node_fill. tauto. Qed.

Lemma bottom_only_node : forall Gamma o ts,
  bottom_only (Node Gamma o ts) <->
  (forall A, o = Some A -> A = Bot) /\ Forall bottom_only ts.
Proof.
  intros. unfold bottom_only. rewrite some_node_node.
  rewrite Forall_forall, Exists_exists. split.
  - intros H. split.
    + intros A E. destruct (formula_eq_dec A Bot); auto. exfalso. apply H.
      left. exists A. auto.
    + intros t Ht Hbad. apply H. right. exists t. auto.
  - intros [Ho Hts] [Hbad |[t [Ht Hbad]]].
    + destruct Hbad as [A [E Hne]]. apply Hne. now apply Ho.
    + now apply (Hts t Ht).
Qed.

Lemma bottom_only_inputs : forall Gamma Delta o ts,
  bottom_only (Node Gamma o ts) <-> bottom_only (Node Delta o ts).
Proof. intros. rewrite !bottom_only_node. reflexivity. Qed.

Lemma bottom_only_erase : forall t, bottom_only (erase t).
Proof.
  induction t as [Gamma o ts IH]. cbn [erase]. rewrite bottom_only_node.
  split; [discriminate |]. rewrite Forall_forall. intros u Hu.
  apply in_map_iff in Hu. destruct Hu as [v [E Hv]]. subst u.
  exact (nested_induction_member _ _ IH v Hv).
Qed.

Lemma bottom_only_output : forall c Gamma ts A,
  bottom_only (fill c (Node Gamma (Some A) ts)) -> A = Bot.
Proof.
  intros c Gamma ts A H. apply bottom_only_fill in H. destruct H as [_ H].
  apply bottom_only_node in H. now apply (proj1 H).
Qed.

Lemma bottom_only_add_input : forall c A t,
  bottom_only (fill c (add_input A t)) <-> bottom_only (fill c t).
Proof.
  intros c A [Gamma o ts]. rewrite !bottom_only_fill.
  cbn [add_input]. rewrite (bottom_only_inputs (A :: Gamma) Gamma o ts). reflexivity.
Qed.

Definition bottom_replacement_property C :=
  provable C /\ (bottom_only C -> forall D, erase C = erase D -> full D -> provable D).

Lemma bottom_replacement_display : forall C D,
  display C D -> bottom_replacement_property C -> bottom_replacement_property D.
Proof.
  intros C D H [HP HI]. split.
  - now apply (proj1 (provable_change_display C D H)).
  - intros HB E HE HF.
    destruct (display_repaint C D H E HE) as [E' [HE' HD]].
    apply (proj1 (provable_change_display E' E HD)).
    apply HI; [now apply (proj2 (bottom_only_display C D H)) |exact HE' |].
    now apply (proj2 (display_full E' E HD)).
Qed.

Lemma bottom_only_change_inputs : forall c Gamma Delta o ts,
  bottom_only (fill c (Node Gamma o ts)) -> bottom_only (fill c (Node Delta o ts)).
Proof.
  intros. rewrite bottom_only_fill in *. rewrite <- (bottom_only_inputs Gamma Delta o ts).
  exact H.
Qed.

Lemma raw_bottom_replacement : forall r C Ps,
  raw_rule r C Ps -> Forall bottom_replacement_property Ps ->
  bottom_only C -> forall D, erase C = erase D -> full D -> provable D.
Proof.
  intros r C Ps Hr HP HB D HE HF. destruct Hr.
  - pose proof (bottom_only_output c (Atom p :: Gamma) ts (Atom p) HB).
    discriminate.
  - destruct (erase_fill_decompose c (Node (Bot :: Gamma) o ts) D HE)
      as [c' [[Delta p us] [ED [Ec Et]]]].
    cbn [erase] in Et. injection Et as EG Ets. subst Delta D.
    eapply provable_initial; [apply r_bot |exact HF].
  - inversion HP as [|P Ps' [P0 PI] Htail]; subst.
    destruct (erase_fill_decompose c (Node (And A B :: Gamma) o ts) D HE)
      as [c' [[Delta p us] [ED [Ec Et]]]].
    cbn [erase] in Et. injection Et as EG Ets. subst Delta D.
    eapply provable_unary; [apply r_and_input |exact HF |].
    apply PI.
    + eapply bottom_only_change_inputs. exact HB.
    + rewrite !erase_fill. cbn [erase map]. now rewrite Ec, Ets.
    + eapply full_replace; [|exact HF]. reflexivity.
  - pose proof (bottom_only_output c Gamma ts (And A B) HB). discriminate.
  - inversion HP as [|P Ps' [P0 PI] Htail]; subst.
    inversion Htail as [|Q Ps'' [Q0 QI] Hnil]; subst.
    destruct (erase_fill_decompose c (Node (Or A B :: Gamma) o ts) D HE)
      as [c' [[Delta p us] [ED [Ec Et]]]].
    cbn [erase] in Et. injection Et as EG Ets. subst Delta D.
    eapply provable_binary; [apply r_or_input |exact HF | |].
    + apply PI.
      * eapply bottom_only_change_inputs. exact HB.
      * rewrite !erase_fill. cbn [erase map]. now rewrite Ec, Ets.
      * eapply full_replace; [|exact HF]. reflexivity.
    + apply QI.
      * eapply bottom_only_change_inputs. exact HB.
      * rewrite !erase_fill. cbn [erase map]. now rewrite Ec, Ets.
      * eapply full_replace; [|exact HF]. reflexivity.
  - pose proof (bottom_only_output c Gamma ts (Or A B) HB). discriminate.
  - pose proof (bottom_only_output c Gamma ts (Or A B) HB). discriminate.
  - pose proof (bottom_only_output c Gamma ts (Imp A B) HB). discriminate.
  - inversion HP as [|P Ps' [P0 PI] Htail]; subst.
    inversion Htail as [|Q Ps'' [Q0 QI] Hnil]; subst.
    destruct (erase_fill_decompose c (Node (Imp A B :: Gamma) o ts) D HE)
      as [c' [[Delta p us] [ED [Ec Et]]]].
    cbn [erase] in Et. injection Et as EG Ets. subst Delta D.
    eapply provable_binary; [apply r_imp_input |exact HF | |].
    + now rewrite <- Ec, <- Ets.
    + apply QI.
      * eapply bottom_only_change_inputs. exact HB.
      * rewrite !erase_fill. cbn [erase map]. now rewrite Ec, Ets.
      * eapply full_replace; [|exact HF]. reflexivity.
  - inversion HP as [|P Ps' [P0 PI] Htail]; subst.
    destruct (erase_fill_decompose c (Node (Diamond A :: Gamma) o ts) D HE)
      as [c' [[Delta p us] [ED [Ec Et]]]].
    cbn [erase] in Et. injection Et as EG Ets. subst Delta D.
    eapply provable_unary; [apply r_diamond_input |exact HF |].
    apply PI.
    + rewrite bottom_only_fill in *. destruct HB as [HB HBt]. split; [exact HB |].
      rewrite bottom_only_node in *. destruct HBt as [Ho Hts]. split; [exact Ho |].
      constructor; [unfold input_leaf; rewrite bottom_only_node; split; [discriminate |constructor] |exact Hts].
    + rewrite !erase_fill. cbn [erase map]. now rewrite Ec, Ets.
    + eapply full_replace; [|exact HF]. reflexivity.
  - pose proof (bottom_only_output c Gamma ts (Box A) HB). discriminate.
  - destruct (fill path t) as [Gamma o ts] eqn:E.
    cbn [put_output] in HB.
    pose proof (bottom_only_output outer Gamma ts (Diamond A) HB). discriminate.
  - inversion HP as [|P Ps' [P0 PI] Htail]; subst.
    destruct (erase_fill_decompose outer (fill path t) D HE)
      as [outer' [u [ED [Eouter Eu]]]].
    destruct (erase_fill_decompose path t u Eu)
      as [path' [t' [Eu' [Epath Et]]]]. subst D u.
    eapply provable_unary with (r := PropBox).
    + apply r_prop_box.
      * apply reflexive_context_all.
      * destruct (fill path t) as [Gamma o ts] eqn:Eold.
        destruct (fill path' t') as [Delta p us] eqn:Enew.
        cbn [erase] in Eu. injection Eu as EG Ets. subst Delta. exact H0.
    + exact HF.
    + apply PI.
      * rewrite <- fill_compose. apply (proj2 (bottom_only_add_input (compose outer path) A t)).
        now rewrite fill_compose.
      * rewrite !erase_fill. rewrite Eouter, Epath.
        destruct t as [Gamma o ts], t' as [Delta p us]. cbn [erase] in Et.
        injection Et as EG Ets. subst Delta. cbn [erase add_input]. now rewrite Ets.
      * eapply full_replace; [|exact HF].
        rewrite (outputs_fill path' t'), (outputs_fill path' (add_input A t')).
        now rewrite outputs_add_input.
Qed.

Lemma bottom_properties_display : forall Ps Qs,
  Forall2 display Ps Qs -> Forall bottom_replacement_property Qs ->
  Forall bottom_replacement_property Ps.
Proof.
  intros Ps Qs H. induction H; intros HQ; constructor.
  - inversion HQ; subst. eapply bottom_replacement_display;
      [exact (display_sym x y H) |eassumption].
  - inversion HQ; subst. now apply IHForall2.
Qed.

Lemma rule_bottom_replacement : forall r C Ps,
  rule r C Ps -> Forall bottom_replacement_property Ps ->
  bottom_only C -> forall D, erase C = erase D -> full D -> provable D.
Proof.
  intros r C Ps H HP HB D HE HF.
  destruct H as [r C Ps C0 Ps0 Hr HC Hps HCfull HPfull].
  destruct (display_repaint C0 C HC D HE) as [D0 [ED HD]].
  apply (proj1 (provable_change_display D0 D HD)).
  eapply raw_bottom_replacement; [exact Hr | | |exact ED |].
  - eapply bottom_properties_display; eassumption.
  - now apply (proj2 (bottom_only_display C0 C HC)).
  - now apply (proj2 (display_full D0 D HD)).
Qed.

(** Replace the unique bottom output by an arbitrary output at any node.
    In particular, the output is allowed to move across modal edges.
    The proof uses only the original full-sequent calculus. *)
Theorem derivation_bottom_replacement : forall C h,
  derivation C h -> bottom_only C -> forall D,
  erase C = erase D -> full D -> provable D.
Proof.
  intros C h d.
  assert (H : bottom_replacement_property C).
  { induction d; split.
    - exists 0. constructor. now apply (d_initial r).
    - eapply rule_bottom_replacement; [exact r0 |constructor].
    - exists (S h). constructor. eapply d_unary; eassumption.
    - eapply rule_bottom_replacement; [exact r0 |constructor; [exact IHd |constructor]].
    - exists (S (Nat.max h k)). constructor. eapply d_binary; eassumption.
    - eapply rule_bottom_replacement; [exact r0 |].
      constructor; [exact IHd1 |constructor; [exact IHd2 |constructor]]. }
  exact (proj2 H).
Qed.

Lemma bottom_only_cut_left : forall c Gamma ts,
  bottom_only (cut_left Bot c Gamma ts).
Proof.
  intros c Gamma ts. unfold cut_left. rewrite bottom_only_fill. split.
  - pose proof (bottom_only_erase (fill c (input_leaf []))) as H.
    rewrite erase_fill, bottom_only_fill in H. exact (proj1 H).
  - rewrite bottom_only_node. split; [intros A E; now injection E |].
    rewrite Forall_forall. intros t Ht. apply in_map_iff in Ht.
    destruct Ht as [u [E Hu]]. subst t. apply bottom_only_erase.
Qed.

Theorem bottom_output_replacement : forall c Gamma o ts h,
  derivation (cut_left Bot c Gamma ts) h ->
  full (fill c (Node Gamma o ts)) -> provable (fill c (Node Gamma o ts)).
Proof.
  intros c Gamma o ts h d HF.
  eapply derivation_bottom_replacement; [exact d |apply bottom_only_cut_left | |exact HF].
  apply cut_left_erased.
Qed.

Theorem cut_bottom_admissible : CutAdmissible Bot.
Proof.
  intros h k c Gamma o ts d e. eapply bottom_output_replacement; [exact d |].
  eapply cut_conclusion_full, derivation_full. exact e.
Qed.

Theorem cut_initial_right : forall A h, CutAt A h 0.
Proof.
  intros A h. destruct (formula_eq_dec A Bot) as [E |H].
  - subst A. apply cut_bottom_admissible.
  - now apply cut_initial_right_nonbottom.
Qed.
