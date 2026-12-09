From Stdlib Require Import Lists.List.
From PiazzaIS4 Require Import IS4.FormulaTranslation.InterpretationProperties
  IS4.FormulaTranslation.Propositional IS4.Nested.NestedSequents.
Import ListNotations.

Lemma c_conj_replace_fact : forall G xs A B ys,
  consequence G (conj (xs ++ A :: ys)) -> consequence G B ->
  consequence G (conj (xs ++ B :: ys)).
Proof.
  intros G xs. induction xs as [|X xs IH]; intros A B ys H HB; simpl in *.
  - apply c_and_intro; [exact HB|eapply c_and_right; exact H].
  - apply c_and_intro; [eapply c_and_left; exact H|].
    eapply IH; [eapply c_and_right; exact H|exact HB].
Qed.

Lemma c_node_replace_input : forall G Gamma o before after u s,
  consequence G (input_reading (Node Gamma o (before ++ u :: after))) ->
  consequence G (Diamond (input_reading s)) ->
  consequence G (input_reading (Node Gamma o (before ++ s :: after))).
Proof.
  intros G Gamma o before after u s H HD. simpl in *.
  apply c_and_intro; [eapply c_and_left; exact H|]. rewrite map_app. simpl.
  eapply c_conj_replace_fact; [|exact HD].
  apply c_and_right in H. rewrite map_app in H. exact H.
Qed.

Lemma input_reading_binary_node : forall Gamma o before after s t u,
  himpl (input_reading u) (Or (input_reading s) (input_reading t)) ->
  himpl (input_reading (Node Gamma o (before ++ u :: after)))
    (Or (input_reading (Node Gamma o (before ++ s :: after)))
        (input_reading (Node Gamma o (before ++ t :: after)))).
Proof.
  intros Gamma o before after s t u H. apply himpl_intro.
  set (G := fun X => X = input_reading (Node Gamma o (before ++ u :: after))).
  assert (HE : consequence G (input_reading (Node Gamma o (before ++ u :: after))))
    by (apply c_assume; reflexivity).
  assert (HD : consequence G (Diamond (input_reading u))).
  { eapply c_conj_member with (xs := map (fun r => Diamond (input_reading r)) (before ++ u :: after));
      [apply in_map_iff; exists u; split; [reflexivity|apply in_or_app; right; now left]|].
    eapply c_and_right; exact HE. }
  assert (HS : consequence G (Or (Diamond (input_reading s)) (Diamond (input_reading t)))).
  { eapply himpl_use; [exact (proj1 (hequiv_diamond_or _ _))|].
    eapply c_diamond_monotone; [exact H|exact HD]. }
  eapply c_or_elim; [exact HS| |].
  - apply c_or_left. eapply c_node_replace_input.
    + eapply (consequence_monotone G _ _); [intros; now left|exact HE].
    + apply c_assume. now right.
  - apply c_or_right. eapply c_node_replace_input.
    + eapply (consequence_monotone G _ _); [intros; now left|exact HE].
    + apply c_assume. now right.
Qed.

Lemma input_reading_binary_context : forall c s t u,
  himpl (input_reading u) (Or (input_reading s) (input_reading t)) ->
  himpl (input_reading (fill c u))
    (Or (input_reading (fill c s)) (input_reading (fill c t))).
Proof.
  induction c as [|Gamma o before c IH after]; intros s t u H; simpl; [exact H|].
  apply (input_reading_binary_node Gamma o before after), IH, H.
Qed.

Lemma c_node_replace_output : forall G Gamma o before after s u,
  consequence G (formula_reading (Node Gamma o (before ++ s :: after))) ->
  consequence G (input_reading (Node Gamma o (before ++ s :: after))) ->
  consequence G (Box (formula_reading u)) ->
  consequence G (And (output_formula o)
    (conj (map (fun r => Box (formula_reading r)) (before ++ u :: after)))).
Proof.
  intros G Gamma o before after s u HF HE HB.
  pose proof (c_mp G _ _ HF HE) as HO.
  apply c_and_intro; [eapply c_and_left; exact HO|]. rewrite map_app. simpl.
  eapply c_conj_replace_fact; [|exact HB].
  apply c_and_right in HO. rewrite map_app in HO. exact HO.
Qed.

(** Binary input rules use diamond's preservation of disjunction.  Both
    child obligations can be recovered before the branch is chosen: their
    own input guards disappear by Fischer--Servi. *)
Lemma reading_binary_context : forall c s t u,
  himpl (input_reading u) (Or (input_reading s) (input_reading t)) ->
  himpl (And (formula_reading s) (formula_reading t)) (formula_reading u) ->
  himpl (And (formula_reading (fill c s)) (formula_reading (fill c t)))
        (formula_reading (fill c u)).
Proof.
  induction c as [|Gamma o before c IH after]; intros s t u HE HF; [exact HF|].
  specialize (IH s t u HE HF).
  pose proof (input_reading_binary_context c s t u HE) as HEc.
  change (himpl
    (And (formula_reading (Node Gamma o (before ++ fill c s :: after)))
         (formula_reading (Node Gamma o (before ++ fill c t :: after))))
    (formula_reading (Node Gamma o (before ++ fill c u :: after)))).
  apply himpl_intro. unfold formula_reading at 3. apply consequence_deduction.
  set (G := fun X =>
    X = And (formula_reading (Node Gamma o (before ++ fill c s :: after)))
            (formula_reading (Node Gamma o (before ++ fill c t :: after))) \/
    X = input_reading (Node Gamma o (before ++ fill c u :: after))).
  assert (HS : consequence G (formula_reading (Node Gamma o (before ++ fill c s :: after)))).
  { eapply c_and_left. apply c_assume. left. reflexivity. }
  assert (HT : consequence G (formula_reading (Node Gamma o (before ++ fill c t :: after)))).
  { eapply c_and_right. apply c_assume. left. reflexivity. }
  assert (HU : consequence G (input_reading (Node Gamma o (before ++ fill c u :: after))))
    by (apply c_assume; now right).
  assert (HBS : consequence G (Box (formula_reading (fill c s)))).
  { eapply c_reading_child; [exact HS|exact HU]. }
  assert (HBT : consequence G (Box (formula_reading (fill c t)))).
  { eapply c_reading_child; [exact HT|exact HU]. }
  assert (HBU : consequence G (Box (formula_reading (fill c u)))).
  { eapply c_box_monotone; [exact IH|].
    eapply himpl_use; [exact (proj2 (hequiv_box_and _ _))|].
    now apply c_and_intro. }
  assert (HD : consequence G
    (Or (input_reading (Node Gamma o (before ++ fill c s :: after)))
        (input_reading (Node Gamma o (before ++ fill c t :: after))))).
  { eapply himpl_use; [apply (input_reading_binary_node Gamma o before after); exact HEc|exact HU]. }
  eapply c_or_elim; [exact HD| |]; c_lift_facts.
  - eapply c_node_replace_output with (s := fill c s); [eassumption|apply c_assume; now right|eassumption].
  - eapply c_node_replace_output with (s := fill c t); [eassumption|apply c_assume; now right|eassumption].
Qed.
