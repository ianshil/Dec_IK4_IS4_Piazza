From Stdlib Require Import Lists.List Sorting.Permutation Lia.
From PiazzaIS4 Require Export IS4.FormulaTranslation.HilbertTools
  IS4.FormulaTranslation.Interpretation.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents.
Import ListNotations.

Lemma formula_reading_output_free : forall t,
  output_free t -> hilbert (formula_reading t).
Proof.
  fix IH 1. intros [Gamma o ts] H.
  destruct (output_free_node Gamma o ts H) as [-> HF].
  apply himpl_theorem, consequence_empty, c_and_intro; [apply c_top|].
  apply c_conj_intro. clear H. induction ts as [|s ts IHts]; simpl; constructor.
  - inversion HF. apply c_theorem, h_nec, IH. assumption.
  - apply IHts. inversion HF. assumption.
Qed.

Lemma c_conj_insert_fact : forall G before after A,
  consequence G (conj (before ++ after)) -> consequence G A ->
  consequence G (conj (before ++ A :: after)).
Proof.
  intros G before. induction before as [|B before IH]; intros after A H HA; simpl in *.
  - now apply c_and_intro.
  - apply c_and_intro; [eapply c_and_left; exact H|].
    apply IH; [eapply c_and_right; exact H|exact HA].
Qed.

Lemma c_conj_remove_fact : forall G before after A,
  consequence G (conj (before ++ A :: after)) ->
  consequence G (conj (before ++ after)).
Proof.
  intros G before. induction before as [|B before IH]; intros after A H; simpl in *.
  - eapply c_and_right; exact H.
  - apply c_and_intro; [eapply c_and_left; exact H|].
    apply IH with (A := A). eapply c_and_right; exact H.
Qed.

Lemma c_reading_guarded_box : forall G s,
  consequence G (Imp (Diamond (input_reading s)) (Box (formula_reading s))) ->
  consequence G (Box (formula_reading s)).
Proof.
  intros G [Gamma o ts] H. eapply himpl_use; [apply himpl_guarded_box_imp|exact H].
Qed.

(** The parent input supplies all side requirements. The distinguished child
    requirement is temporarily assumed, then discharged by Fischer--Servi. *)
Lemma c_reading_child_without : forall G Gamma o before after s,
  consequence G (formula_reading (Node Gamma o (before ++ s :: after))) ->
  consequence G (input_reading (Node Gamma o (before ++ after))) ->
  consequence G (Box (formula_reading s)).
Proof.
  intros G Gamma o before after s HF HE. apply c_reading_guarded_box, consequence_deduction.
  set (D := fun X => G X \/ X = Diamond (input_reading s)).
  assert (HF' : consequence D (formula_reading (Node Gamma o (before ++ s :: after)))).
  { eapply consequence_monotone; [|exact HF]. intros X HX. now left. }
  assert (HE' : consequence D (input_reading (Node Gamma o (before ++ after)))).
  { eapply consequence_monotone; [|exact HE]. intros X HX. now left. }
  assert (HP : consequence D (input_reading (Node Gamma o (before ++ s :: after)))).
  { simpl in *. apply c_and_intro; [eapply c_and_left; exact HE'|].
    rewrite map_app. simpl. apply c_conj_insert_fact.
    - rewrite <- map_app. eapply c_and_right; exact HE'.
    - apply c_assume. now right. }
  pose proof (c_mp D _ _ HF' HP) as HO.
  eapply c_conj_member with (xs := map (fun r => Box (formula_reading r)) (before ++ s :: after)).
  - apply in_map_iff. exists s. split; [reflexivity|]. apply in_or_app. right. now left.
  - eapply c_and_right; exact HO.
Qed.

Lemma c_reading_child : forall G Gamma o before after s t,
  consequence G (formula_reading (Node Gamma o (before ++ s :: after))) ->
  consequence G (input_reading (Node Gamma o (before ++ t :: after))) ->
  consequence G (Box (formula_reading s)).
Proof.
  intros G Gamma o before after s t HF HE. eapply c_reading_child_without; [exact HF|].
  simpl in *. apply c_and_intro; [eapply c_and_left; exact HE|].
  rewrite map_app. eapply c_conj_remove_fact with (A := Diamond (input_reading t)).
  pose proof (c_and_right _ _ _ HE) as HC. rewrite map_app in HC. exact HC.
Qed.

Lemma himpl_conj_middle : forall before after A B,
  himpl A B ->
  himpl (conj (before ++ A :: after)) (conj (before ++ B :: after)).
Proof.
  intros before after A B H. induction before as [|X before IH]; simpl.
  - apply himpl_and; [exact H|apply himpl_refl].
  - apply himpl_and; [apply himpl_refl|exact IH].
Qed.

Lemma input_reading_context : forall c s t,
  himpl (input_reading s) (input_reading t) ->
  himpl (input_reading (fill c s)) (input_reading (fill c t)).
Proof.
  induction c as [|Gamma o before c IH after]; intros s t H; simpl; [exact H|].
  apply himpl_and; [apply himpl_refl|]. rewrite !map_app. simpl.
  apply himpl_conj_middle, himpl_diamond, IH, H.
Qed.

Lemma reading_context_implication : forall c s t,
  himpl (input_reading t) (input_reading s) ->
  himpl (formula_reading s) (formula_reading t) ->
  himpl (formula_reading (fill c s)) (formula_reading (fill c t)).
Proof.
  induction c as [|Gamma o before c IH after]; intros s t HE HF; simpl; [exact HF|].
  apply himpl_imp.
  - change (himpl (input_reading (fill (Under Gamma o before c after) t))
                  (input_reading (fill (Under Gamma o before c after) s))).
    now apply input_reading_context.
  - apply himpl_and; [apply himpl_refl|]. rewrite !map_app. simpl.
    apply himpl_conj_middle, himpl_box. now apply IH.
Qed.

Lemma reading_context_equivalence : forall c s t,
  hequiv (input_reading s) (input_reading t) ->
  hequiv (formula_reading s) (formula_reading t) ->
  hequiv (input_reading (fill c s)) (input_reading (fill c t)) /\
  hequiv (formula_reading (fill c s)) (formula_reading (fill c t)).
Proof.
  intros c s t [HE HE'] [HF HF']. split; split.
  - now apply input_reading_context.
  - now apply input_reading_context.
  - now apply reading_context_implication.
  - now apply reading_context_implication.
Qed.

Theorem reading_display : forall s t, display s t ->
  hequiv (input_reading s) (input_reading t) /\
  hequiv (formula_reading s) (formula_reading t).
Proof.
  intros s t H. induction H.
  - split; apply hequiv_refl.
  - destruct IHdisplay as [HE HF]. split; now apply hequiv_sym.
  - destruct IHdisplay1 as [HE HF], IHdisplay2 as [HE' HF'].
    split; eapply hequiv_trans; eassumption.
  - assert (HE : hequiv (input_reading (Node Gamma o ts))
                       (input_reading (Node Delta o ts))).
    { simpl. apply hequiv_and; [now apply hequiv_conj_set|apply hequiv_refl]. }
    split; [exact HE|]. apply hequiv_imp; [exact HE|apply hequiv_refl].
  - assert (HE : hequiv (input_reading (Node Gamma o ts))
                       (input_reading (Node Gamma o us))).
    { simpl. apply hequiv_and; [apply hequiv_refl|].
      apply hequiv_conj_permutation. now apply Permutation_map. }
    split; [exact HE|]. apply hequiv_imp; [exact HE|].
    apply hequiv_and; [apply hequiv_refl|].
    apply hequiv_conj_permutation. now apply Permutation_map.
  - destruct IHdisplay as [HE HF]. now apply reading_context_equivalence.
Qed.

Lemma formula_reading_formula_sequent : forall A,
  hequiv (formula_reading (formula_sequent A)) A.
Proof.
  intro A. split; simpl; apply himpl_intro.
  - eapply c_and_left. eapply c_mp.
    + apply c_assume. reflexivity.
    + apply c_and_intro; apply c_top.
  - apply consequence_deduction, c_and_intro.
    + apply c_assume. left. reflexivity.
    + apply c_top.
Qed.

Lemma c_box_readings_output_free : forall G ts,
  Forall output_free ts ->
  consequence G (conj (map (fun s => Box (formula_reading s)) ts)).
Proof.
  intros G ts HF. apply c_conj_intro. induction HF; simpl; constructor; auto.
  apply c_theorem, h_nec, formula_reading_output_free, H.
Qed.

Lemma reading_positive_node : forall Gamma before after s t,
  Forall output_free before -> Forall output_free after ->
  himpl (formula_reading s) (formula_reading t) ->
  himpl (formula_reading (Node Gamma None (before ++ s :: after)))
        (formula_reading (Node Gamma None (before ++ t :: after))).
Proof.
  intros Gamma before after s t HB HA H.
  apply himpl_intro, consequence_deduction.
  set (G := fun X => X = formula_reading (Node Gamma None (before ++ s :: after)) \/
                     X = input_reading (Node Gamma None (before ++ t :: after))).
  assert (HS : consequence G (formula_reading (Node Gamma None (before ++ s :: after))))
    by (apply c_assume; left; reflexivity).
  assert (HE : consequence G (input_reading (Node Gamma None (before ++ t :: after))))
    by (apply c_assume; right; reflexivity).
  assert (HF : consequence G (Box (formula_reading t))).
  { eapply c_box_monotone; [exact H|]. eapply c_reading_child; [exact HS|exact HE]. }
  apply c_and_intro; [apply c_top|]. rewrite map_app. simpl.
  apply c_conj_insert_fact; [|exact HF]. rewrite <- map_app.
  apply c_box_readings_output_free, Forall_app. now split.
Qed.

(** For an output-free surrounding context, implication is covariant even
    when the input readings of the replacement trees are unrelated. *)
Theorem reading_positive_context : forall c s t,
  output_free (fill c (input_leaf [])) ->
  himpl (formula_reading s) (formula_reading t) ->
  himpl (formula_reading (fill c s)) (formula_reading (fill c t)).
Proof.
  induction c as [|Gamma o before c IH after]; intros s t HC H; simpl; [exact H|].
  destruct (output_free_node Gamma o (before ++ fill c (input_leaf []) :: after) HC)
    as [-> HF].
  apply Forall_app in HF. destruct HF as [HB HF]. inversion HF as [|u us HU HA]; subst.
  apply reading_positive_node; [exact HB|exact HA|]. now apply IH.
Qed.
