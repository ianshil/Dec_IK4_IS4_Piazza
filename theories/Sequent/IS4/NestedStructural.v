From Stdlib Require Import Lists.List Sorting.Permutation Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus.
Import ListNotations.

(** Structural transformations of the existing nested proof certificates.
    No structural rule is added to [raw_rule] or [derivation]. *)

Lemma erase_free : forall t, output_free t -> erase t = t.
Proof.
  fix IH 1. intros [Gamma o ts] H. unfold output_free in H. simpl in H.
  destruct o; [simpl in H; lia |]. simpl. f_equal.
  induction ts as [|t ts IHts]; simpl in *; [reflexivity |].
  rewrite IH by (unfold output_free; lia). f_equal. apply IHts. lia.
Qed.

Definition free_context c := output_free (fill c (input_leaf [])).

Lemma erase_free_context : forall c, free_context c -> erase_context c = c.
Proof.
  induction c as [|Gamma o before c IH after]; intros H; [reflexivity |].
  unfold free_context, output_free in H. simpl in H.
  rewrite fold_right_app in H. simpl in H.
  rewrite (fold_plus outputs before
    (outputs (fill c (input_leaf [])) + fold_right (fun t n => outputs t + n) 0 after)) in H.
  destruct o; [simpl in H; lia |]. simpl in *.
  rewrite IH by (unfold free_context, output_free; lia).
  assert (E : forall ts, fold_right (fun t n => outputs t + n) 0 ts = 0 ->
      map erase ts = ts).
  { intros ts. induction ts; simpl; intro Hts; [reflexivity |].
    rewrite erase_free by (unfold output_free; lia). f_equal. apply IHts. lia. }
  rewrite E by lia. rewrite E by lia. reflexivity.
Qed.

Lemma erase_compose : forall c d,
  erase_context (compose c d) = compose (erase_context c) (erase_context d).
Proof. induction c; intro d; simpl; [reflexivity |now rewrite IHc]. Qed.

Lemma free_context_full : forall c t,
  free_context c -> full t -> full (fill c t).
Proof.
  intros c t Hc Ht. unfold free_context, output_free, full in *.
  rewrite outputs_fill. lia.
Qed.

Lemma free_context_fill : forall c t,
  free_context c -> output_free t -> output_free (fill c t).
Proof.
  intros c t Hc Ht. unfold free_context, output_free in *.
  rewrite outputs_fill. lia.
Qed.

Theorem raw_rule_in_context : forall r C Ps,
  raw_rule r C Ps -> forall d, free_context d ->
  raw_rule r (fill d C) (map (fill d) Ps).
Proof.
  intros r C Ps H. destruct H; intros d Hd; simpl;
    repeat rewrite <- fill_compose.
  - apply r_id.
  - apply r_bot.
  - apply r_and_input.
  - apply r_and_output.
  - apply r_or_input.
  - apply r_or_output_left.
  - apply r_or_output_right.
  - apply r_imp_output.
  - rewrite <- (erase_free_context d Hd) at 2.
    rewrite <- erase_compose. apply r_imp_input.
  - apply r_diamond_input.
  - apply r_box_output.
  - rewrite (fill_compose (compose d outer) path).
    apply r_prop_diamond; [exact H |].
    rewrite fill_compose. now apply free_context_fill.
  - rewrite (fill_compose (compose d outer) path).
    rewrite (fill_compose (compose d outer) path).
    now apply r_prop_box.
Qed.

Theorem rule_in_context : forall r C Ps,
  rule r C Ps -> forall c, free_context c ->
  rule r (fill c C) (map (fill c) Ps).
Proof.
  intros r C Ps H c Hc. destruct H as [r C Ps C0 Ps0 Hr HC HP HF HFs].
  eapply rule_display with (C0 := fill c C0) (Ps0 := map (fill c) Ps0).
  - now apply raw_rule_in_context.
  - now apply display_inside.
  - clear Hr HFs. induction HP; simpl; constructor; auto using display_inside.
  - now apply free_context_full.
  - clear Hr HP. induction HFs; simpl; constructor; auto using free_context_full.
Qed.

Theorem derivation_in_context : forall C h,
  derivation C h -> forall c, free_context c -> derivation (fill c C) h.
Proof.
  intros C h d. induction d; intros c Hc.
  - eapply d_initial. exact (rule_in_context r C [] r0 c Hc).
  - eapply d_unary; [exact (rule_in_context r C [P] r0 c Hc) |now apply IHd].
  - eapply d_binary; [exact (rule_in_context r C [P; Q] r0 c Hc) |
      now apply IHd1 |now apply IHd2].
Defined.

(** Add arbitrary inputs and output-free sibling trees at the root. *)
Definition extend_root Delta us t :=
  match t with Node Gamma o ts => Node (Gamma ++ Delta) o (ts ++ us) end.

Definition extend_context Delta us c :=
  match c with
  | Hole => Hole
  | Under Gamma o before inner after =>
      Under (Gamma ++ Delta) o before inner (after ++ us)
  end.

Lemma extend_fill : forall Delta us c t,
  c <> Hole -> extend_root Delta us (fill c t) = fill (extend_context Delta us c) t.
Proof.
  intros Delta us [|Gamma o before inner after] t H; [contradiction |].
  simpl. now rewrite <- app_assoc.
Qed.

Lemma extend_outputs : forall Delta us t,
  outputs (extend_root Delta us t) =
  outputs t + fold_right (fun t n => outputs t + n) 0 us.
Proof.
  intros Delta us [Gamma o ts]. simpl. rewrite fold_right_app, fold_plus. lia.
Qed.

Lemma extend_display : forall s t, display s t -> forall Delta us,
  display (extend_root Delta us s) (extend_root Delta us t).
Proof.
  intros s t H. induction H; intros Delta0 us0; simpl;
    eauto using display_refl, display_sym, display_trans.
  - apply display_inputs. intro A. rewrite !in_app_iff. now rewrite (H A).
  - apply display_children. now apply Permutation_app_tail.
  - destruct c.
    + apply IHdisplay.
    + rewrite !extend_fill by discriminate. now apply display_inside.
Qed.

Lemma extend_erase_context : forall Delta us c,
  map erase us = us ->
  erase_context (extend_context Delta us c) = extend_context Delta us (erase_context c).
Proof. intros Delta us [|Gamma o before inner after] H; simpl; [reflexivity |].
  rewrite map_app, H. reflexivity. Qed.

Lemma extend_put_output : forall Delta us A t,
  extend_root Delta us (put_output A t) = put_output A (extend_root Delta us t).
Proof. intros Delta us A [Gamma o ts]. reflexivity. Qed.

Lemma extend_root_has : forall Delta us A t,
  root_has A t -> root_has A (extend_root Delta us t).
Proof. intros Delta us A [Gamma o ts] H. apply in_or_app. now left. Qed.

Lemma erased_children_free : forall us,
  fold_right (fun t n => outputs t + n) 0 us = 0 -> map erase us = us.
Proof.
  induction us; simpl; intro H; [reflexivity |].
  rewrite erase_free by (unfold output_free; lia). f_equal. apply IHus. lia.
Qed.

Theorem raw_rule_extend_root : forall r C Ps,
  raw_rule r C Ps -> forall Delta us,
  fold_right (fun t n => outputs t + n) 0 us = 0 ->
  raw_rule r (extend_root Delta us C) (map (extend_root Delta us) Ps).
Proof.
  intros r C Ps H. destruct H; intros Delta us Hus; simpl.
  - destruct c; [apply (r_id Hole) |]. rewrite extend_fill by discriminate. apply r_id.
  - destruct c; [apply (r_bot Hole) |]. rewrite extend_fill by discriminate. apply r_bot.
  - destruct c; [apply (r_and_input Hole) |]. rewrite !extend_fill by discriminate. apply r_and_input.
  - destruct c; [apply (r_and_output Hole) |]. rewrite !extend_fill by discriminate. apply r_and_output.
  - destruct c; [apply (r_or_input Hole) |]. rewrite !extend_fill by discriminate. apply r_or_input.
  - destruct c; [apply (r_or_output_left Hole) |]. rewrite !extend_fill by discriminate. apply r_or_output_left.
  - destruct c; [apply (r_or_output_right Hole) |]. rewrite !extend_fill by discriminate. apply r_or_output_right.
  - destruct c; [apply (r_imp_output Hole) |]. rewrite !extend_fill by discriminate. apply r_imp_output.
  - destruct c.
    + change (raw_rule ImpInput
        (fill Hole (Node (Imp A B :: (Gamma ++ Delta)) o (ts ++ us)))
        [fill (erase_context Hole)
          (Node (Imp A B :: (Gamma ++ Delta)) (Some A) (map erase ts ++ us));
         fill Hole (Node (B :: (Gamma ++ Delta)) o (ts ++ us))]).
      rewrite <- (erased_children_free us Hus) at 2.
      rewrite <- map_app. apply r_imp_input.
    + rewrite !extend_fill by discriminate.
      rewrite <- extend_erase_context by now apply erased_children_free.
      apply r_imp_input.
  - destruct c; [apply (r_diamond_input Hole) |]. rewrite !extend_fill by discriminate. apply r_diamond_input.
  - destruct c; [apply (r_box_output Hole) |]. rewrite !extend_fill by discriminate. apply r_box_output.
  - destruct outer.
    + destruct (reflexive_context_all path) as [->|Hstrict].
      * cbn [fill]. rewrite !extend_put_output.
        apply (r_prop_diamond Hole Hole).
        -- apply reflexive_context_all.
        -- cbn [fill]. unfold output_free in *. change (outputs (extend_root Delta us t) = 0).
           rewrite extend_outputs, Hus.
           cbn [fill] in H0. lia.
      * simpl. rewrite extend_put_output.
        rewrite !extend_fill by exact Hstrict.
        apply (r_prop_diamond Hole).
        -- apply reflexive_context_all.
        -- cbn [fill]. rewrite <- extend_fill by exact Hstrict. unfold output_free in *.
           rewrite extend_outputs, Hus. cbn [fill] in H0. lia.
    + rewrite !extend_fill by discriminate. apply r_prop_diamond; [exact H |].
      rewrite <- extend_fill by discriminate. unfold output_free in *.
      rewrite extend_outputs, Hus. lia.
  - destruct outer.
    + destruct (reflexive_context_all path) as [->|Hstrict].
      * destruct t as [G o ts]. cbn [fill extend_root add_input] in *.
        apply (r_prop_box Hole Hole (Node (G ++ Delta) o (ts ++ us)) A).
        -- apply reflexive_context_all.
        -- apply in_or_app. now left.
      * simpl. rewrite !extend_fill by exact Hstrict.
        apply (r_prop_box Hole).
        -- apply reflexive_context_all.
        -- cbn [fill]. rewrite <- extend_fill by exact Hstrict. now apply extend_root_has.
    + rewrite !extend_fill by discriminate. now apply r_prop_box.

Qed.

Theorem rule_extend_root : forall r C Ps,
  rule r C Ps -> forall Delta us,
  fold_right (fun t n => outputs t + n) 0 us = 0 ->
  rule r (extend_root Delta us C) (map (extend_root Delta us) Ps).
Proof.
  intros r C Ps H Delta us Hus. destruct H as [r C Ps C0 Ps0 Hr HC HP HF HFs].
  eapply rule_display with
    (C0 := extend_root Delta us C0) (Ps0 := map (extend_root Delta us) Ps0).
  - now apply raw_rule_extend_root.
  - now apply extend_display.
  - clear Hr HFs. induction HP; simpl; constructor; auto using extend_display.
  - unfold full in *. rewrite extend_outputs, Hus. lia.
  - clear Hr HP. induction HFs; simpl; constructor; auto.
    unfold full in *. rewrite extend_outputs, Hus. lia.
Qed.

Theorem derivation_extend_root : forall C h,
  derivation C h -> forall Delta us,
  fold_right (fun t n => outputs t + n) 0 us = 0 ->
  derivation (extend_root Delta us C) h.
Proof.
  intros C h d. induction d; intros Delta us Hus.
  - eapply d_initial. exact (rule_extend_root r C [] r0 Delta us Hus).
  - eapply d_unary; [exact (rule_extend_root r C [P] r0 Delta us Hus) |now apply IHd].
  - eapply d_binary; [exact (rule_extend_root r C [P; Q] r0 Delta us Hus) |
      now apply IHd1 |now apply IHd2].
Defined.
