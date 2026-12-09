From Stdlib Require Import Lists.List Lia.
From PiazzaIS4 Require Import IS4.FormulaTranslation.InterpretationProperties
  IS4.FormulaTranslation.Propositional IS4.Nested.NestedSequents.
Import ListNotations.

Definition propagated_output (path : context) (A : formula) : formula :=
  match path with Hole => A | Under _ _ _ _ _ => Diamond A end.

(** One edge turns the local output into a diamond.  Further edges collapse
    the iterated diamonds by the transitivity axiom. *)
Lemma diamond_path_output : forall path t A,
  himpl (formula_reading (fill path (put_output A t)))
    (Imp (input_reading (fill path t)) (propagated_output path A)).
Proof.
  induction path as [|Gamma o before path IH after]; intros t A.
  - destruct t. simpl. hpropositional.
  - change (himpl
      (formula_reading (Node Gamma o (before ++ fill path (put_output A t) :: after)))
      (Imp (input_reading (Node Gamma o (before ++ fill path t :: after))) (Diamond A))).
    apply himpl_intro, consequence_deduction.
    set (G := fun X =>
      X = formula_reading (Node Gamma o (before ++ fill path (put_output A t) :: after)) \/
      X = input_reading (Node Gamma o (before ++ fill path t :: after))).
    assert (HF : consequence G
      (formula_reading (Node Gamma o (before ++ fill path (put_output A t) :: after))))
      by (apply c_assume; left; reflexivity).
    assert (HE : consequence G
      (input_reading (Node Gamma o (before ++ fill path t :: after))))
      by (apply c_assume; now right).
    assert (HB : consequence G (Box (formula_reading (fill path (put_output A t))))).
    { eapply c_reading_child; [exact HF|exact HE]. }
    assert (HD : consequence G (Diamond (input_reading (fill path t)))).
    { eapply c_conj_member with
        (xs := map (fun s => Diamond (input_reading s)) (before ++ fill path t :: after)).
      - apply in_map_iff. exists (fill path t). split; [reflexivity|].
        apply in_or_app. right. now left.
      - eapply c_and_right. exact HE. }
    assert (HO : consequence G (Diamond (propagated_output path A))).
    { eapply c_diamond_mp; [|exact HD].
      eapply c_box_monotone; [apply IH|exact HB]. }
    destruct path; simpl in HO; [exact HO|].
    eapply himpl_use; [apply himpl_diamond_four|exact HO].
Qed.

Lemma reading_put_output_obligation : forall t A,
  himpl (And (formula_reading t) (Imp (input_reading t) A))
        (formula_reading (put_output A t)).
Proof. intros [Gamma o ts] A. simpl. hpropositional. Qed.

Lemma diamond_propagation_reading : forall path t A,
  reflexive_context path -> output_free (fill path t) ->
  himpl (formula_reading (fill path (put_output A t)))
        (formula_reading (put_output (Diamond A) (fill path t))).
Proof.
  intros path t A Hstrict Hfree.
  pose proof (diamond_path_output path t A) as Hpath.
  assert (Hout : himpl (propagated_output path A) (Diamond A)).
  { destruct path; simpl; [apply h_axiom, ax_diamond_t|apply himpl_refl]. }
  assert (Hpath' : himpl (formula_reading (fill path (put_output A t)))
      (Imp (input_reading (fill path t)) (Diamond A))).
  { eapply himpl_trans; [exact Hpath|].
    apply himpl_imp; [apply himpl_refl|exact Hout]. }
  eapply himpl_trans; [|apply reading_put_output_obligation].
  apply himpl_and_intro; [|exact Hpath'].
  apply himpl_theorem, formula_reading_output_free, Hfree.
Qed.

Lemma diamond_input_reading_fill : forall c s t,
  input_reading s = input_reading t ->
  input_reading (fill c s) = input_reading (fill c t).
Proof.
  induction c as [|Gamma o before c IH after]; intros s t H; simpl; [exact H|].
  rewrite !map_app. simpl. now rewrite (IH s t H).
Qed.

Theorem prop_diamond_formula_sound : forall outer path t A,
  reflexive_context path -> output_free (fill outer (fill path t)) ->
  hilbert (formula_reading (fill outer (fill path (put_output A t)))) ->
  hilbert (formula_reading (fill outer (put_output (Diamond A) (fill path t)))).
Proof.
  intros outer path t A Hstrict Hfree HP.
  assert (Hpath : output_free (fill path t)).
  { unfold output_free in *. rewrite outputs_fill in Hfree. lia. }
  eapply h_mp; [|exact HP]. apply reading_context_implication.
  - rewrite input_reading_put_output.
    rewrite (diamond_input_reading_fill path (put_output A t) t);
      [apply himpl_refl|apply input_reading_put_output].
  - apply diamond_propagation_reading; assumption.
Qed.
