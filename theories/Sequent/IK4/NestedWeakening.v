From Stdlib Require Import Lists.List Sorting.Permutation Lia.
From IK4V2 Require Import Foundations.Syntax.
From IK4V2 Require Import IK4.Nested.NestedSequents IK4.Nested.Calculus IK4.Nested.NestedStructural IK4.Nested.NestedIdentity.
Import ListNotations.
Scheme All for Forall2.

(** Ordered embeddings permit additional inputs at every node and additional
    output-free children. The proof transport below also handles changes of
    display, so the choice of child order is immaterial. *)
Inductive tree_extension : tree -> tree -> Prop :=
| extension_node : forall Gamma Delta o ts vs extra,
    incl Gamma Delta -> Forall2 tree_extension ts vs ->
    Forall output_free extra ->
    tree_extension (Node Gamma o ts) (Node Delta o (vs ++ extra)).

Lemma extension_refl : forall t, tree_extension t t.
Proof.
  fix IH 1. intros [Gamma o ts]. rewrite <- (app_nil_r ts).
  constructor; [apply incl_refl | |constructor].
  induction ts; constructor; auto.
Qed.

Lemma forall2_permutation_transport : forall (A B : Type) (R : A -> B -> Prop)
    xs ys, Permutation xs ys -> forall us, Forall2 R xs us ->
    exists vs, Forall2 R ys vs /\ Permutation us vs.
Proof.
  intros A B R xs ys H. induction H; intros us Hu.
  - inversion Hu; subst. exists []; split; constructor.
  - inversion Hu as [|a b ll rest Hab Hr]; subst.
    destruct (IHPermutation _ Hr) as [vs [Hv Hp]].
    exists (b :: vs). split; now constructor.
  - inversion Hu as [|a b ll rest Hab Hr]; subst.
    inversion Hr as [|a' b' ll' rest' Hab' Hr']; subst.
    exists (b' :: b :: rest'); split; [repeat constructor; assumption |constructor].
  - destruct (IHPermutation1 _ Hu) as [vs [Hv Hp]].
    destruct (IHPermutation2 _ Hv) as [ws [Hw Hq]].
    exists ws; split; auto. now transitivity vs.
Qed.

Lemma extension_outputs : forall s t,
  tree_extension s t -> outputs s = outputs t.
Proof.
  fix IH 3. intros s t H. destruct H as [Gamma Delta o ts vs extra Hi Hts He].
  simpl. rewrite fold_right_app.
  rewrite (fold_plus outputs vs (fold_right (fun t n => outputs t + n) 0 extra)).
  assert (E : fold_right (fun t n => outputs t + n) 0 ts =
    fold_right (fun t n => outputs t + n) 0 vs).
  { induction Hts; simpl; [reflexivity |]. rewrite (IH _ _ H), IHHts. reflexivity. }
  assert (F : fold_right (fun t n => outputs t + n) 0 extra = 0).
  { induction He; simpl; [reflexivity |]. unfold output_free in H. lia. }
  lia.
Qed.

Lemma extension_erase : forall s t,
  tree_extension s t -> tree_extension (erase s) (erase t).
Proof.
  fix IH 3. intros s t H. destruct H as [Gamma Delta o ts vs extra Hi Hts He].
  simpl. rewrite map_app. constructor; [exact Hi | |].
  - induction Hts; simpl; constructor; auto.
  - apply Forall_forall. intros x Hx. apply in_map_iff in Hx.
    destruct Hx as [y [<- _]]. apply erase_output_free.
Qed.

Lemma extension_add_input : forall s t A,
  tree_extension s t -> tree_extension (add_input A s) (add_input A t).
Proof.
  intros s t A H. destruct H. simpl. constructor; auto.
  intros X [<- |HX]; [now left |right; now apply H].
Qed.

Lemma extension_put_output : forall s t A,
  tree_extension s t -> tree_extension (put_output A s) (put_output A t).
Proof. intros s t A H. destruct H. simpl. now constructor. Qed.

Lemma extension_root_has : forall s t A,
  tree_extension s t -> root_has A s -> root_has A t.
Proof. intros s t A H. destruct H. simpl. exact (H A). Qed.

Lemma extension_unput : forall s t A,
  output_free s -> tree_extension (put_output A s) t ->
  exists u, t = put_output A u /\ tree_extension s u.
Proof.
  intros [Gamma o ts] t A Hf H. unfold output_free in Hf. simpl in Hf.
  destruct o; [simpl in Hf; lia |].
  inversion H; subst. exists (Node Delta None (vs ++ extra)).
  split; [reflexivity |now constructor].
Qed.

Inductive context_extension : context -> context -> Prop :=
| extension_hole : context_extension Hole Hole
| extension_under : forall Gamma Delta o before before' c d after after' extra,
    incl Gamma Delta -> Forall2 tree_extension before before' ->
    context_extension c d -> Forall2 tree_extension after after' ->
    Forall output_free extra ->
    context_extension (Under Gamma o before c after)
      (Under Delta o before' d (after' ++ extra)).

Lemma context_extension_fill : forall c d,
  context_extension c d -> forall s t, tree_extension s t ->
  tree_extension (fill c s) (fill d t).
Proof.
  intros c d H. induction H; intros s t Hst; simpl; [exact Hst |].
  replace (before' ++ fill d t :: after' ++ extra)
    with ((before' ++ fill d t :: after') ++ extra)
    by (rewrite <- app_assoc; reflexivity).
  constructor; auto.
  apply Forall2_app; [exact H0 |]. constructor; auto.
Qed.

Lemma context_extension_strict : forall c d,
  context_extension c d -> strict_context c -> strict_context d.
Proof. intros c d H. destruct H; unfold strict_context; congruence. Qed.

Lemma context_extension_erase : forall c d,
  context_extension c d -> context_extension (erase_context c) (erase_context d).
Proof.
  intros c d H. induction H; simpl; [constructor |].
  rewrite map_app. constructor; auto.
  - induction H0; simpl; constructor; auto using extension_erase.
  - induction H2; simpl; constructor; auto using extension_erase.
  - apply Forall_forall. intros x Hx. apply in_map_iff in Hx.
    destruct Hx as [y [<- _]]. apply erase_output_free.
Qed.

Lemma extension_focus : forall c s t,
  tree_extension (fill c s) t ->
  exists d v, t = fill d v /\ context_extension c d /\ tree_extension s v.
Proof.
  induction c as [|Gamma o before c IH after]; intros s t H.
  - exists Hole, t. repeat split; auto using extension_hole.
  - simpl in H. inversion H as [G D oo ts vs extra Hi Hts He]; subst.
    apply Forall2_app_inv_l in Hts.
    destruct Hts as [bs [rest [Hb [Hr E]]]]. subst vs.
    inversion Hr as [|ss v ass vs Hsv Has]; subst.
    destruct (IH s v Hsv) as [d [w [E [Hcd Hsw]]]]. subst v.
    exists (Under D o bs d (vs ++ extra)), w. split.
    + simpl. now rewrite <- app_assoc.
    + split; [now constructor |exact Hsw].
Qed.

Definition extension_display_commutes s t := forall u,
  tree_extension s u -> exists v, tree_extension t v /\ display u v.

Lemma extension_display_commutes_refl : forall s,
  extension_display_commutes s s.
Proof. intros s u H; exists u; split; auto using display_refl. Qed.

Lemma extension_display_commutes_trans : forall s t u,
  extension_display_commutes s t -> extension_display_commutes t u ->
  extension_display_commutes s u.
Proof.
  intros s t u H K v Hv. destruct (H v Hv) as [w [Hw Hvw]].
  destruct (K w Hw) as [z [Hz Hwz]].
  exists z; split; eauto using display_trans.
Qed.

Lemma extension_display_commutes_inputs : forall Gamma Delta o ts,
  same_inputs Gamma Delta ->
  extension_display_commutes (Node Gamma o ts) (Node Delta o ts).
Proof.
  intros Gamma Delta o ts H u Hu. inversion Hu; subst.
  exists (Node Delta0 o (vs ++ extra)). split; [|apply display_refl].
  constructor; auto. intros A HA. apply H3, (proj2 (H A)), HA.
Qed.

Lemma extension_display_commutes_children : forall Gamma o ts us,
  Permutation ts us ->
  extension_display_commutes (Node Gamma o ts) (Node Gamma o us).
Proof.
  intros Gamma o ts us H u Hu.
  inversion Hu as [G D oo xs vs extra Hi Hxs He]; subst.
  destruct (forall2_permutation_transport _ _ _ _ _ H _ Hxs) as [ws [Hw HP]].
  exists (Node D o (ws ++ extra)). split; [now constructor |].
  apply display_children. now apply Permutation_app_tail.
Qed.

Lemma extension_display_commutes_context : forall c s t,
  extension_display_commutes s t ->
  extension_display_commutes (fill c s) (fill c t).
Proof.
  intros c s t H u Hu. destruct (extension_focus c s u Hu)
    as [d [v [-> [Hcd Hsv]]]].
  destruct (H v Hsv) as [w [Htw Hvw]].
  exists (fill d w). split; eauto using context_extension_fill, display_inside.
Qed.

Theorem extension_display : forall s t,
  display s t -> extension_display_commutes s t /\ extension_display_commutes t s.
Proof.
  intros s t H. induction H.
  - split; apply extension_display_commutes_refl.
  - tauto.
  - destruct IHdisplay1, IHdisplay2. split;
      eauto using extension_display_commutes_trans.
  - split; apply extension_display_commutes_inputs; unfold same_inputs in *;
      firstorder.
  - split; apply extension_display_commutes_children; auto using Permutation_sym.
  - destruct IHdisplay. split; now apply extension_display_commutes_context.
Qed.

Lemma extension_focus_node : forall c Gamma o ts u,
  tree_extension (fill c (Node Gamma o ts)) u ->
  exists d Delta vs extra,
    u = fill d (Node Delta o (vs ++ extra)) /\
    context_extension c d /\ incl Gamma Delta /\
    Forall2 tree_extension ts vs /\ Forall output_free extra.
Proof.
  intros c Gamma o ts u H. destruct (extension_focus c _ u H)
    as [d [v [-> [Hcd Hsv]]]].
  inversion Hsv; subst. eauto 10.
Qed.

Ltac extension_focus_node_in H :=
  let d := fresh "d" in let Delta := fresh "Delta" in
  let vs := fresh "vs" in let extra := fresh "extra" in
  let Hcd := fresh "Hcd" in let Hi := fresh "Hi" in
  let Hvs := fresh "Hvs" in let He := fresh "He" in
  match type of H with
  | tree_extension (fill ?c (Node ?Gamma ?o ?ts)) ?u =>
    destruct (extension_focus_node c Gamma o ts u H)
      as [d [Delta [vs [extra [-> [Hcd [Hi [Hvs He]]]]]]]]
  end.

Lemma raw_rule_extension : forall r C Ps,
  raw_rule r C Ps -> forall D, tree_extension C D ->
  exists D0 Qs, raw_rule r D0 Qs /\ display D0 D /\ Forall2 tree_extension Ps Qs.
Proof.
  intros r C Ps Hr. destruct Hr; intros D HD.
  - extension_focus_node_in HD.
    eexists _, []; repeat split; [apply r_id | |constructor].
    apply display_input_member, Hi. now left.
  - extension_focus_node_in HD.
    eexists _, []; repeat split; [apply r_bot | |constructor].
    apply display_input_member, Hi. now left.
  - extension_focus_node_in HD.
    eexists _, [_]; repeat split; [apply r_and_input | |].
    + apply display_input_member, Hi. now left.
    + constructor; [|constructor]. apply (context_extension_fill _ _ Hcd).
      constructor; auto. unfold incl in *. simpl in *. firstorder congruence.
  - extension_focus_node_in HD.
    eexists _, [_; _]; repeat split; [apply r_and_output |apply display_refl |].
    repeat constructor; apply (context_extension_fill _ _ Hcd);
      now constructor.
  - extension_focus_node_in HD.
    eexists _, [_; _]; repeat split; [apply r_or_input | |].
    + apply display_input_member, Hi. now left.
    + repeat constructor; apply (context_extension_fill _ _ Hcd);
        constructor; auto; unfold incl in *; simpl in *; firstorder congruence.
  - extension_focus_node_in HD.
    eexists _, [_]; repeat split; [apply r_or_output_left |apply display_refl |].
    constructor; [|constructor]. apply (context_extension_fill _ _ Hcd).
    now constructor.
  - extension_focus_node_in HD.
    eexists _, [_]; repeat split; [apply r_or_output_right |apply display_refl |].
    constructor; [|constructor]. apply (context_extension_fill _ _ Hcd).
    now constructor.
  - extension_focus_node_in HD.
    eexists _, [_]; repeat split; [apply r_imp_output |apply display_refl |].
    constructor; [|constructor]. apply (context_extension_fill _ _ Hcd).
    constructor; auto. unfold incl in *; simpl in *; firstorder congruence.
  - extension_focus_node_in HD.
    eexists _, [_; _]; repeat split; [apply r_imp_input | |].
    + apply display_input_member, Hi. now left.
    + constructor.
      * apply (context_extension_fill _ _ (context_extension_erase _ _ Hcd)).
        rewrite map_app. constructor.
        -- unfold incl in *; simpl in *; firstorder congruence.
        -- clear HD. induction Hvs; simpl; constructor; auto using extension_erase.
        -- apply Forall_forall. intros x Hx. apply in_map_iff in Hx.
           destruct Hx as [y [<- _]]. apply erase_output_free.
      * constructor; [|constructor]. apply (context_extension_fill _ _ Hcd).
        constructor; auto. unfold incl in *; simpl in *; firstorder congruence.
  - extension_focus_node_in HD.
    eexists _, [_]; repeat split; [apply r_diamond_input | |].
    + apply display_input_member, Hi. now left.
    + constructor; [|constructor]. apply (context_extension_fill _ _ Hcd).
      change (tree_extension (Node Gamma o (input_leaf [A] :: ts))
        (Node Delta o ((input_leaf [A] :: vs) ++ extra))).
      constructor; auto.
      * intros X HX. apply Hi. now right.
      * constructor; auto using extension_refl.
  - extension_focus_node_in HD.
    eexists _, [_]; repeat split; [apply r_box_output |apply display_refl |].
    constructor; [|constructor]. apply (context_extension_fill _ _ Hcd).
    change (tree_extension (Node Gamma None (formula_sequent A :: ts))
      (Node Delta None ((formula_sequent A :: vs) ++ extra))).
    constructor; auto. constructor; auto using extension_refl.
  - destruct (extension_focus outer _ D HD)
      as [d [v [-> [Hod Hv]]]].
    assert (Hfree : output_free (fill path t)).
    { unfold output_free in *. rewrite outputs_fill in H0. lia. }
    destruct (extension_unput _ _ (◊ A) Hfree Hv)
      as [u [-> Hu]].
    destruct (extension_focus path t u Hu)
      as [e [w [-> [Hpe Htw]]]].
    eexists _, [_]; repeat split; [apply r_prop_diamond |apply display_refl |].
    + eapply context_extension_strict; eassumption.
    + unfold output_free in *. rewrite <- (extension_outputs _ _
        (context_extension_fill _ _ Hod _ _ Hu)). exact H0.
    + constructor; [|constructor].
      apply (context_extension_fill _ _ Hod), (context_extension_fill _ _ Hpe).
      now apply extension_put_output.
  - destruct (extension_focus outer _ D HD)
      as [d [v [-> [Hod Hv]]]].
    destruct (extension_focus path t v Hv)
      as [e [w [-> [Hpe Htw]]]].
    eexists _, [_]; repeat split; [apply r_prop_box |apply display_refl |].
    + eapply context_extension_strict; eassumption.
    + eapply extension_root_has; eassumption.
    + constructor; [|constructor].
      apply (context_extension_fill _ _ Hod), (context_extension_fill _ _ Hpe).
      now apply extension_add_input.
Qed.

Lemma extension_displays : forall ss ts,
  Forall2 display ss ts -> forall us, Forall2 tree_extension ss us ->
  exists vs, Forall2 tree_extension ts vs /\ Forall2 display us vs.
Proof.
  intros ss ts H. induction H; intros us Hu.
  - inversion Hu; subst. exists []; split; constructor.
  - inversion Hu as [|s u ss' us' Hsu Hus]; subst.
    destruct (proj1 (extension_display _ _ H) _ Hsu) as [v [Htv Huv]].
    destruct (IHForall2 _ Hus) as [vs [Hvs Hd]].
    exists (v :: vs). split; now constructor.
Qed.

Theorem rule_extension : forall r C Ps,
  rule r C Ps -> forall D, tree_extension C D ->
  exists Qs, rule r D Qs /\ Forall2 tree_extension Ps Qs.
Proof.
  intros r C Ps Hr D HD.
  destruct Hr as [r C Ps C0 Ps0 Hraw HC HP HF HFs].
  destruct (proj2 (extension_display _ _ HC) _ HD) as [D0 [HD0 HDD0]].
  destruct (raw_rule_extension _ _ _ Hraw _ HD0)
    as [D1 [Qs0 [Hraw' [HD1 HQs0]]]].
  destruct (extension_displays _ _ HP _ HQs0) as [Qs [HQs HQdisplay]].
  exists Qs. split; [|exact HQs].
  eapply rule_display; [exact Hraw' | |exact HQdisplay | |].
  - eapply display_trans; [exact HD1 |now apply display_sym].
  - unfold full in *. now rewrite <- (extension_outputs _ _ HD).
  - clear Hraw Hraw' HP HQs0 HQdisplay. induction HQs; [constructor |].
    inversion HFs; subst. constructor; auto.
    unfold full in *. now rewrite <- (extension_outputs _ _ H).
Qed.

Theorem derivation_extension : forall C h,
  derivation C h -> forall D, tree_extension C D -> inhabited (derivation D h).
Proof.
  intros C h d. induction d; intros D HD.
  - destruct (rule_extension _ _ _ r0 _ HD) as [Qs [Hr HQs]].
    inversion HQs; subst. constructor. now apply (d_initial r).
  - destruct (rule_extension _ _ _ r0 _ HD) as [Qs [Hr HQs]].
    inversion HQs as [|s t ss ts Hst Hsts]; subst.
    inversion Hsts; subst. destruct (IHd _ Hst) as [dt].
    constructor. eapply d_unary; eassumption.
  - destruct (rule_extension _ _ _ r0 _ HD) as [Qs [Hr HQs]].
    inversion HQs as [|s t ss ts Hst Hsts]; subst.
    inversion Hsts as [|s' t' ss' ts' Hst' Hsts']; subst.
    inversion Hsts'; subst.
    destruct (IHd1 _ Hst) as [dt]. destruct (IHd2 _ Hst') as [dt'].
    constructor. eapply d_binary; eassumption.
Qed.

Lemma context_extension_refl : forall c, context_extension c c.
Proof.
  induction c as [|Gamma o before c IH after]; [constructor |].
  rewrite <- (app_nil_r after) at 2. constructor; auto using incl_refl.
  - induction before; constructor; auto using extension_refl.
  - induction after; constructor; auto using extension_refl.
Qed.

Lemma extension_inside : forall c s t,
  tree_extension s t -> tree_extension (fill c s) (fill c t).
Proof. intros c s t H. now apply (context_extension_fill _ _ (context_extension_refl c)). Qed.

Lemma extension_input_inclusion : forall Gamma Delta o ts,
  incl Gamma Delta -> tree_extension (Node Gamma o ts) (Node Delta o ts).
Proof.
  intros Gamma Delta o ts H. rewrite <- (app_nil_r ts) at 2.
  constructor; auto. induction ts; constructor; auto using extension_refl.
Qed.

Corollary derivation_deep_input_inclusion : forall c Gamma Delta o ts h,
  derivation (fill c (Node Gamma o ts)) h -> incl Gamma Delta ->
  inhabited (derivation (fill c (Node Delta o ts)) h).
Proof.
  intros c Gamma Delta o ts h d H. eapply derivation_extension; [exact d |].
  now apply extension_inside, extension_input_inclusion.
Qed.

Theorem derivation_deep_weakening : forall c Gamma o ts h,
  derivation (fill c (Node Gamma o ts)) h -> forall Delta extra,
  Forall output_free extra ->
  inhabited (derivation (fill c (Node (Gamma ++ Delta) o (ts ++ extra))) h).
Proof.
  intros c Gamma o ts h d Delta extra He. eapply derivation_extension; [exact d |].
  apply (context_extension_fill _ _ (context_extension_refl c)).
  constructor; auto using incl_appl, incl_refl.
  clear d. induction ts; constructor; auto using extension_refl.
Qed.

Corollary derivation_deep_input_weakening : forall c Gamma o ts h,
  derivation (fill c (Node Gamma o ts)) h -> forall Delta,
  inhabited (derivation (fill c (Node (Gamma ++ Delta) o ts)) h).
Proof.
  intros c Gamma o ts h d Delta.
  rewrite <- (app_nil_r ts). now apply derivation_deep_weakening.
Qed.

Corollary derivation_deep_external_weakening : forall c Gamma o ts h,
  derivation (fill c (Node Gamma o ts)) h -> forall extra,
  Forall output_free extra ->
  inhabited (derivation (fill c (Node Gamma o (ts ++ extra))) h).
Proof.
  intros c Gamma o ts h d extra He.
  rewrite <- (app_nil_r Gamma). now apply derivation_deep_weakening.
Qed.

Corollary provable_extension : forall C D,
  tree_extension C D -> provable C -> provable D.
Proof.
  intros C D H [h [d]]. exists h. now apply (derivation_extension C h d).
Qed.

Corollary provable_deep_weakening : forall c Gamma o ts Delta extra,
  Forall output_free extra -> provable (fill c (Node Gamma o ts)) ->
  provable (fill c (Node (Gamma ++ Delta) o (ts ++ extra))).
Proof.
  intros c Gamma o ts Delta extra He [h [d]].
  exists h. now apply derivation_deep_weakening.
Qed.

Corollary provable_deep_input_inclusion : forall c Gamma Delta o ts,
  incl Gamma Delta -> provable (fill c (Node Gamma o ts)) ->
  provable (fill c (Node Delta o ts)).
Proof.
  intros c Gamma Delta o ts H [h [d]]. exists h.
  now apply (derivation_deep_input_inclusion c Gamma Delta o ts h d).
Qed.
