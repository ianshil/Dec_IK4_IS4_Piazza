From Stdlib Require Import Lists.List Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus
  IS4.Nested.NestedIdentity IS4.Nested.NestedStructural IS4.Nested.NestedWeakening IS4.Nested.NestedRetaining IS4.Nested.NestedProofInduction.
Import ListNotations.

(** An equivalent presentation in which every principal input is retained.
    Membership tests express the set-valued interpretation of inputs. *)
Inductive retained_raw_rule : rule_name -> tree -> list tree -> Prop :=
| rr_id : forall c Gamma ts p,
    In (Atom p) Gamma ->
    retained_raw_rule Id (fill c (Node Gamma (Some (Atom p)) ts)) []
| rr_bot : forall c Gamma o ts,
    In Bot Gamma ->
    retained_raw_rule BotInput (fill c (Node Gamma o ts)) []
| rr_and_input : forall c Gamma o ts A B,
    In (And A B) Gamma ->
    retained_raw_rule AndInput (fill c (Node Gamma o ts))
      [fill c (Node (A :: B :: Gamma) o ts)]
| rr_and_output : forall c Gamma ts A B,
    retained_raw_rule AndOutput (fill c (Node Gamma (Some (And A B)) ts))
      [fill c (Node Gamma (Some A) ts); fill c (Node Gamma (Some B) ts)]
| rr_or_input : forall c Gamma o ts A B,
    In (Or A B) Gamma ->
    retained_raw_rule OrInput (fill c (Node Gamma o ts))
      [fill c (Node (A :: Gamma) o ts); fill c (Node (B :: Gamma) o ts)]
| rr_or_output_left : forall c Gamma ts A B,
    retained_raw_rule OrOutputLeft (fill c (Node Gamma (Some (Or A B)) ts))
      [fill c (Node Gamma (Some A) ts)]
| rr_or_output_right : forall c Gamma ts A B,
    retained_raw_rule OrOutputRight (fill c (Node Gamma (Some (Or A B)) ts))
      [fill c (Node Gamma (Some B) ts)]
| rr_imp_output : forall c Gamma ts A B,
    retained_raw_rule ImpOutput (fill c (Node Gamma (Some (Imp A B)) ts))
      [fill c (Node (A :: Gamma) (Some B) ts)]
| rr_imp_input : forall c Gamma o ts A B,
    In (Imp A B) Gamma ->
    retained_raw_rule ImpInput (fill c (Node Gamma o ts))
      [fill (erase_context c) (Node Gamma (Some A) (map erase ts));
       fill c (Node (B :: Gamma) o ts)]
| rr_diamond_input : forall c Gamma o ts A,
    In (Diamond A) Gamma ->
    retained_raw_rule DiamondInput (fill c (Node Gamma o ts))
      [fill c (Node Gamma o (input_leaf [A] :: ts))]
| rr_box_output : forall c Gamma ts A,
    retained_raw_rule BoxOutput (fill c (Node Gamma (Some (Box A)) ts))
      [fill c (Node Gamma None (formula_sequent A :: ts))]
| rr_prop_diamond : forall outer path t A,
    reflexive_context path -> output_free (fill outer (fill path t)) ->
    retained_raw_rule PropDiamond
      (fill outer (put_output (Diamond A) (fill path t)))
      [fill outer (fill path (put_output A t))]
| rr_prop_box : forall outer path t A,
    reflexive_context path -> root_has (Box A) (fill path t) ->
    retained_raw_rule PropBox (fill outer (fill path t))
      [fill outer (fill path (add_input A t))].

Lemma retained_raw_original : forall r C Ps,
  retained_raw_rule r C Ps -> full C -> rule r C Ps.
Proof.
  intros r C Ps H HF. destruct H.
  - now apply rule_id_member.
  - apply rule_change_conclusion with (C := fill c (Node (Bot :: Gamma) o ts)).
    + apply rule_of_raw; [apply r_bot |].
      eapply full_replace; [|exact HF]. reflexivity.
    + now apply display_input_member.
  - now apply (rule_and_input_member c Gamma o ts A B).
  - apply rule_of_raw; [apply r_and_output |exact HF].
  - now apply (rule_or_input_member c Gamma o ts A B).
  - apply rule_of_raw; [apply r_or_output_left |exact HF].
  - apply rule_of_raw; [apply r_or_output_right |exact HF].
  - apply rule_of_raw; [apply r_imp_output |exact HF].
  - now apply (rule_imp_input_member c Gamma o ts A B).
  - now apply (rule_diamond_input_member c Gamma o ts A).
  - apply rule_of_raw; [apply r_box_output |exact HF].
  - apply rule_of_raw; [now apply r_prop_diamond |exact HF].
  - apply rule_of_raw; [now apply r_prop_box |exact HF].
Qed.

Inductive retained_rule : rule_name -> tree -> list tree -> Prop :=
| retained_rule_display : forall r C Ps C0 Ps0,
    retained_raw_rule r C0 Ps0 ->
    display C0 C -> Forall2 display Ps0 Ps ->
    full C -> Forall full Ps -> retained_rule r C Ps.

Lemma retained_displays_trans : forall xs ys zs,
  Forall2 display xs ys -> Forall2 display ys zs -> Forall2 display xs zs.
Proof.
  intros xs ys zs H. revert zs. induction H; intros zs Hz; inversion Hz; subst;
    constructor; eauto using display_trans.
Qed.

Lemma retained_rule_original : forall r C Ps,
  retained_rule r C Ps -> rule r C Ps.
Proof.
  intros r C Ps H. destruct H as [r C Ps C0 Ps0 Hraw HC HP HF HFs].
  assert (HF0 : full C0) by (now apply (proj2 (display_full _ _ HC))).
  destruct (retained_raw_original _ _ _ Hraw HF0)
    as [r C0 Ps0 C1 Ps1 Hr HC1 HP1 HF1 HFs1].
  eapply rule_display; [exact Hr |eapply display_trans; eassumption | |exact HF |exact HFs].
  eapply retained_displays_trans; eassumption.
Qed.

Lemma retained_raw_full : forall r C Ps,
  retained_raw_rule r C Ps -> full C -> Forall full Ps.
Proof. intros r C Ps H HF. eapply rule_premises_full, retained_raw_original; eassumption. Qed.

Lemma retained_rule_of_raw : forall r C Ps,
  retained_raw_rule r C Ps -> full C -> retained_rule r C Ps.
Proof.
  intros r C Ps H HF. eapply retained_rule_display;
    eauto using display_refl, displays_refl, retained_raw_full.
Qed.

Inductive retained_derivation : tree -> nat -> Type :=
| rd_initial : forall r C, retained_rule r C [] -> retained_derivation C 0
| rd_unary : forall r C P h,
    retained_rule r C [P] -> retained_derivation P h -> retained_derivation C (S h)
| rd_binary : forall r C P Q h k,
    retained_rule r C [P; Q] -> retained_derivation P h -> retained_derivation Q k ->
    retained_derivation C (S (Nat.max h k)).

Definition retained_provable_height h C := inhabited (retained_derivation C h).
Definition retained_provable C := exists h, retained_provable_height h C.

Theorem retained_to_original : forall C h,
  retained_derivation C h -> derivation C h.
Proof.
  intros C h d. induction d.
  - eapply d_initial. exact (retained_rule_original _ _ _ r0).
  - eapply d_unary; [exact (retained_rule_original _ _ _ r0) |exact IHd].
  - eapply d_binary; [exact (retained_rule_original _ _ _ r0) |exact IHd1 |exact IHd2].
Defined.

Lemma retained_rule_change_conclusion : forall r C D Ps,
  retained_rule r C Ps -> display C D -> retained_rule r D Ps.
Proof.
  intros r C D Ps H HD. destruct H. eapply retained_rule_display;
    eauto using display_trans. now apply (proj1 (display_full _ _ HD)).
Qed.

Theorem retained_derivation_display : forall C h,
  retained_derivation C h -> forall D, display C D -> retained_derivation D h.
Proof.
  intros C h d D HD. destruct d.
  - eapply rd_initial. eapply retained_rule_change_conclusion; eauto.
  - eapply rd_unary; [eapply retained_rule_change_conclusion; eauto |eassumption].
  - eapply rd_binary; [eapply retained_rule_change_conclusion; eauto |eassumption |eassumption].
Defined.

Lemma raw_rule_retained_extension : forall r C Ps,
  raw_rule r C Ps -> forall D, tree_extension C D ->
  exists D0 Qs, retained_raw_rule r D0 Qs /\ display D0 D /\ Forall2 tree_extension Ps Qs.
Proof.
  intros r C Ps Hr. destruct Hr; intros D HD.
  - extension_focus_node_in HD.
    eexists _, []; repeat split; [apply rr_id |apply display_refl |constructor].
    apply Hi. now left.
  - extension_focus_node_in HD.
    eexists _, []; repeat split; [apply rr_bot |apply display_refl |constructor].
    apply Hi. now left.
  - extension_focus_node_in HD.
    eexists _, [_]; repeat split; [apply rr_and_input |apply display_refl |].
    + apply Hi. now left.
    + constructor; [|constructor]. apply (context_extension_fill _ _ Hcd).
      constructor; auto. unfold incl in *. simpl in *. firstorder congruence.
  - extension_focus_node_in HD.
    eexists _, [_; _]; repeat split; [apply rr_and_output |apply display_refl |].
    repeat constructor; apply (context_extension_fill _ _ Hcd);
      now constructor.
  - extension_focus_node_in HD.
    eexists _, [_; _]; repeat split; [apply rr_or_input |apply display_refl |].
    + apply Hi. now left.
    + repeat constructor; apply (context_extension_fill _ _ Hcd);
        constructor; auto; unfold incl in *; simpl in *; firstorder congruence.
  - extension_focus_node_in HD.
    eexists _, [_]; repeat split; [apply rr_or_output_left |apply display_refl |].
    constructor; [|constructor]. apply (context_extension_fill _ _ Hcd).
    now constructor.
  - extension_focus_node_in HD.
    eexists _, [_]; repeat split; [apply rr_or_output_right |apply display_refl |].
    constructor; [|constructor]. apply (context_extension_fill _ _ Hcd).
    now constructor.
  - extension_focus_node_in HD.
    eexists _, [_]; repeat split; [apply rr_imp_output |apply display_refl |].
    constructor; [|constructor]. apply (context_extension_fill _ _ Hcd).
    constructor; auto. unfold incl in *; simpl in *; firstorder congruence.
  - extension_focus_node_in HD.
    eexists _, [_; _]; repeat split; [apply rr_imp_input |apply display_refl |].
    + apply Hi. now left.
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
    eexists _, [_]; repeat split; [apply rr_diamond_input |apply display_refl |].
    + apply Hi. now left.
    + constructor; [|constructor]. apply (context_extension_fill _ _ Hcd).
      change (tree_extension (Node Gamma o (input_leaf [A] :: ts))
        (Node Delta o ((input_leaf [A] :: vs) ++ extra))).
      constructor; auto.
      * intros X HX. apply Hi. now right.
      * constructor; auto using extension_refl.
  - extension_focus_node_in HD.
    eexists _, [_]; repeat split; [apply rr_box_output |apply display_refl |].
    constructor; [|constructor]. apply (context_extension_fill _ _ Hcd).
    change (tree_extension (Node Gamma None (formula_sequent A :: ts))
      (Node Delta None ((formula_sequent A :: vs) ++ extra))).
    constructor; auto. constructor; auto using extension_refl.
  - destruct (extension_focus outer _ D HD)
      as [d [v [-> [Hod Hv]]]].
    assert (Hfree : output_free (fill path t)).
    { unfold output_free in *. rewrite outputs_fill in H0. lia. }
    destruct (extension_unput _ _ (Diamond A) Hfree Hv)
      as [u [-> Hu]].
    destruct (extension_focus path t u Hu)
      as [e [w [-> [Hpe Htw]]]].
    eexists _, [_]; repeat split; [apply rr_prop_diamond |apply display_refl |].
    + apply reflexive_context_all.
    + unfold output_free in *. rewrite <- (extension_outputs _ _
        (context_extension_fill _ _ Hod _ _ Hu)). exact H0.
    + constructor; [|constructor].
      apply (context_extension_fill _ _ Hod), (context_extension_fill _ _ Hpe).
      now apply extension_put_output.
  - destruct (extension_focus outer _ D HD)
      as [d [v [-> [Hod Hv]]]].
    destruct (extension_focus path t v Hv)
      as [e [w [-> [Hpe Htw]]]].
    eexists _, [_]; repeat split; [apply rr_prop_box |apply display_refl |].
    + apply reflexive_context_all.
    + eapply extension_root_has; eassumption.
    + constructor; [|constructor].
      apply (context_extension_fill _ _ Hod), (context_extension_fill _ _ Hpe).
      now apply extension_add_input.
Qed.

Theorem rule_retained_extension : forall r C Ps,
  rule r C Ps -> forall D, tree_extension C D ->
  exists Qs, retained_rule r D Qs /\ Forall2 tree_extension Ps Qs.
Proof.
  intros r C Ps Hr D HD.
  destruct Hr as [r C Ps C0 Ps0 Hraw HC HP HF HFs].
  destruct (proj2 (extension_display _ _ HC) _ HD) as [D0 [HD0 HDD0]].
  destruct (raw_rule_retained_extension _ _ _ Hraw _ HD0)
    as [D1 [Qs0 [Hraw' [HD1 HQs0]]]].
  destruct (extension_displays _ _ HP _ HQs0) as [Qs [HQs HQdisplay]].
  exists Qs. split; [|exact HQs].
  eapply retained_rule_display; [exact Hraw' | |exact HQdisplay | |].
  - eapply display_trans; [exact HD1 |now apply display_sym].
  - unfold full in *. now rewrite <- (extension_outputs _ _ HD).
  - clear Hraw Hraw' HP HQs0 HQdisplay. induction HQs; [constructor |].
    inversion HFs; subst. constructor; auto.
    unfold full in *. now rewrite <- (extension_outputs _ _ H).
Qed.

Theorem original_retained_extension : forall C h,
  derivation C h -> forall D, tree_extension C D -> inhabited (retained_derivation D h).
Proof.
  intros C h d. induction d; intros D HD.
  - destruct (rule_retained_extension _ _ _ r0 _ HD) as [Qs [Hr HQs]].
    inversion HQs; subst. constructor. now apply (rd_initial r).
  - destruct (rule_retained_extension _ _ _ r0 _ HD) as [Qs [Hr HQs]].
    inversion HQs as [|s t ss ts Hst Hsts]; subst.
    inversion Hsts; subst. destruct (IHd _ Hst) as [dt].
    constructor. eapply rd_unary; eassumption.
  - destruct (rule_retained_extension _ _ _ r0 _ HD) as [Qs [Hr HQs]].
    inversion HQs as [|s t ss ts Hst Hsts]; subst.
    inversion Hsts as [|s' t' ss' ts' Hst' Hsts']; subst.
    inversion Hsts'; subst.
    destruct (IHd1 _ Hst) as [dt]. destruct (IHd2 _ Hst') as [dt'].
    constructor. eapply rd_binary; eassumption.
Qed.

Theorem original_to_retained : forall C h,
  derivation C h -> inhabited (retained_derivation C h).
Proof.
  intros C h d. apply (original_retained_extension C h d C), extension_refl.
Qed.

Theorem retained_height_iff : forall C h,
  provable_height h C <-> retained_provable_height h C.
Proof.
  intros C h. split; intros [d].
  - now apply original_to_retained.
  - constructor. now apply retained_to_original.
Qed.

Theorem retained_provable_iff : forall C,
  provable C <-> retained_provable C.
Proof.
  intro C. split; intros [h Hd]; exists h; apply retained_height_iff; exact Hd.
Qed.

Lemma retained_derivation_full : forall C h,
  retained_derivation C h -> full C.
Proof. intros C h d. exact (derivation_full C h (retained_to_original C h d)). Qed.

Theorem retained_derivation_extension : forall C h,
  retained_derivation C h -> forall D,
  tree_extension C D -> inhabited (retained_derivation D h).
Proof.
  intros C h d D H. exact (original_retained_extension C h
    (retained_to_original C h d) D H).
Qed.

Lemma retained_provable_height_display : forall h C D,
  display C D -> retained_provable_height h C -> retained_provable_height h D.
Proof.
  intros h C D H [d]. constructor. exact (retained_derivation_display C h d D H).
Qed.

Lemma retained_provable_height_full : forall h C,
  retained_provable_height h C -> full C.
Proof. intros h C [d]. exact (retained_derivation_full C h d). Qed.

Theorem retained_derivation_ind_raw : forall (P : nat -> tree -> Prop),
  (forall h C D, display C D -> P h C -> P h D) ->
  (forall r C, retained_raw_rule r C [] -> full C -> P 0 C) ->
  (forall r C D h, retained_raw_rule r C [D] -> full C -> P h D -> P (S h) C) ->
  (forall r C D E h k, retained_raw_rule r C [D; E] -> full C ->
     P h D -> P k E -> P (S (Nat.max h k)) C) ->
  forall C h, retained_derivation C h -> P h C.
Proof.
  intros P HD H0 H1 H2 C h d. induction d.
  - inversion r0 as [r' C' Ps C0 Ps0 Hr HC HP HF HFs]; subst.
    inversion HP; subst. eapply HD; [exact HC |].
    apply (H0 r); [exact Hr |]. now apply (proj2 (display_full _ _ HC)).
  - inversion r0 as [r' C' Ps C0 Ps0 Hr HC HP HF HFs]; subst.
    inversion HP; subst. match goal with H : Forall2 _ _ [] |- _ => inversion H; subst end.
    eapply HD; [exact HC |]. eapply H1; [exact Hr | |].
    + now apply (proj2 (display_full _ _ HC)).
    + eapply HD; [apply display_sym; eassumption |exact IHd].
  - inversion r0 as [r' C' Ps C0 Ps0 Hr HC HP HF HFs]; subst.
    inversion HP; subst.
    match goal with H : Forall2 _ _ [_] |- _ => inversion H; subst end.
    match goal with H : Forall2 _ _ [] |- _ => inversion H; subst end.
    eapply HD; [exact HC |]. eapply H2; [exact Hr | | |].
    + now apply (proj2 (display_full _ _ HC)).
    + eapply HD; [apply display_sym; eassumption |exact IHd1].
    + eapply HD; [apply display_sym; eassumption |exact IHd2].
Qed.

Theorem retained_provable_height_ind_raw : forall (P : nat -> tree -> Prop),
  (forall h C D, display C D -> P h C -> P h D) ->
  (forall r C, retained_raw_rule r C [] -> full C -> P 0 C) ->
  (forall r C D h, retained_raw_rule r C [D] -> full C -> P h D -> P (S h) C) ->
  (forall r C D E h k, retained_raw_rule r C [D; E] -> full C ->
    P h D -> P k E -> P (S (Nat.max h k)) C) ->
  forall h C, retained_provable_height h C -> P h C.
Proof.
  intros P HD H0 H1 H2 h C [d].
  exact (retained_derivation_ind_raw P HD H0 H1 H2 C h d).
Qed.

Lemma retained_proof_initial : forall r C,
  retained_raw_rule r C [] -> full C -> retained_provable_height 0 C.
Proof.
  intros r C Hr HF. constructor. eapply rd_initial, retained_rule_of_raw; eassumption.
Qed.

Lemma retained_proof_unary : forall r C D h,
  retained_raw_rule r C [D] -> full C ->
  retained_provable_height h D -> retained_provable_height (S h) C.
Proof.
  intros r C D h Hr HF [d]. constructor.
  eapply rd_unary; [eapply retained_rule_of_raw; eassumption |exact d].
Qed.

Lemma retained_proof_binary : forall r C D E h k,
  retained_raw_rule r C [D; E] -> full C ->
  retained_provable_height h D -> retained_provable_height k E ->
  retained_provable_height (S (Nat.max h k)) C.
Proof.
  intros r C D E h k Hr HF [d] [e]. constructor.
  eapply rd_binary; [eapply retained_rule_of_raw; eassumption |exact d |exact e].
Qed.

Lemma retained_proof_extension : forall h C D,
  tree_extension C D -> retained_provable_height h C -> retained_provable_height h D.
Proof.
  intros h C D H [d]. exact (retained_derivation_extension C h d D H).
Qed.

Lemma retained_proof_input_inclusion : forall c Gamma Delta o ts h,
  incl Gamma Delta -> retained_provable_height h (fill c (Node Gamma o ts)) ->
  retained_provable_height h (fill c (Node Delta o ts)).
Proof.
  intros c Gamma Delta o ts h H. apply retained_proof_extension.
  now apply extension_inside, extension_input_inclusion.
Qed.
