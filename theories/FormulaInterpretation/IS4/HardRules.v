From Stdlib Require Import Lists.List.
From PiazzaIS4 Require Import IS4.FormulaTranslation.HilbertTools
  IS4.FormulaTranslation.Interpretation IS4.FormulaTranslation.Propositional.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents.
Import ListNotations.

(** A replacement has two directions: its input requirement grows, while
    its sequent formula becomes strong enough to imply the original one. *)
Definition reading_transition (s t : tree) : formula :=
  And (Imp (input_reading s) (input_reading t))
      (Imp (formula_reading t) (formula_reading s)).

Lemma hard_box_mp : forall G A B,
  consequence G (Box (Imp A B)) -> consequence G (Box A) ->
  consequence G (Box B).
Proof.
  intros G A B HAB HA. eapply c_mp; [|exact HA].
  eapply c_mp; [apply c_theorem, h_axiom, ax_box_k|exact HAB].
Qed.

Lemma hard_conj_middle : forall G xs A ys,
  consequence G (conj (xs ++ A :: ys)) -> consequence G A.
Proof.
  intros G xs A ys H. eapply c_conj_member; [|exact H].
  apply in_or_app. right. now left.
Qed.

Lemma hard_conj_replace : forall G xs A B ys,
  consequence G (Imp A B) -> consequence G (conj (xs ++ A :: ys)) ->
  consequence G (conj (xs ++ B :: ys)).
Proof.
  intros G xs. induction xs as [|X xs IH]; intros A B ys HAB H; simpl in *.
  - apply c_and_intro.
    + eapply c_mp; [exact HAB|eapply c_and_left; exact H].
    + eapply c_and_right. exact H.
  - apply c_and_intro.
    + eapply c_and_left. exact H.
    + apply IH with (A:=A); [exact HAB|eapply c_and_right; exact H].
Qed.

Lemma hard_erased_inputs : forall ts,
  map (fun t => Diamond (input_reading t)) (map erase ts) =
  map (fun t => Diamond (input_reading t)) ts.
Proof.
  intro ts. rewrite map_map. apply map_ext. intro t.
  now rewrite input_reading_erase.
Qed.

Lemma hard_input_erased_context : forall c u s,
  input_reading u = input_reading s ->
  input_reading (fill (erase_context c) u) = input_reading (fill c s).
Proof.
  induction c as [|Gamma o before c IH after]; intros u s H; simpl; [exact H|].
  rewrite !map_app. simpl. rewrite !hard_erased_inputs, (IH u s H).
  reflexivity.
Qed.

Lemma hard_evidence_under : forall G Gamma o before after u s,
  input_reading u = input_reading s ->
  consequence G (formula_reading
    (Node Gamma None (map erase before ++ u :: map erase after))) ->
  consequence G (input_reading (Node Gamma o (before ++ s :: after))) ->
  consequence G (Box (formula_reading u)).
Proof.
  intros G Gamma o before after u s HE HU HS.
  assert (HE' : input_reading (Node Gamma None
      (map erase before ++ u :: map erase after)) =
      input_reading (Node Gamma o (before ++ s :: after))).
  { simpl. rewrite !map_app. simpl. now rewrite !hard_erased_inputs, HE. }
  unfold formula_reading at 1 in HU. rewrite HE' in HU.
  pose proof (c_mp _ _ _ HU HS) as HO.
  apply c_and_right in HO. rewrite map_app in HO. simpl in HO.
  eapply hard_conj_middle. exact HO.
Qed.

Lemma hard_transition_under : forall G Gamma o before after s t,
  consequence G (Box (reading_transition s t)) ->
  consequence G (input_reading (Node Gamma o (before ++ s :: after))) ->
  consequence G (input_reading (Node Gamma o (before ++ t :: after))).
Proof.
  intros G Gamma o before after s t HT HE.
  simpl in HE |- *. apply c_and_intro.
  - eapply c_and_left. exact HE.
  - rewrite !map_app. simpl.
    eapply hard_conj_replace.
    + eapply c_mp; [apply c_theorem, h_axiom, ax_diamond_k|].
      eapply c_box_monotone; [apply himpl_and_left|exact HT].
    + rewrite map_app in HE. simpl in HE. eapply c_and_right. exact HE.
Qed.

Lemma hard_formula_transition_under : forall G Gamma o before after s t,
  consequence G (Box (reading_transition s t)) ->
  consequence G (input_reading (Node Gamma o (before ++ s :: after))) ->
  consequence G (formula_reading (Node Gamma o (before ++ t :: after))) ->
  consequence G
    (And (output_formula o)
       (conj (map (fun v => Box (formula_reading v)) (before ++ s :: after)))).
Proof.
  intros G Gamma o before after s t HT HE HF.
  pose proof (hard_transition_under _ _ _ _ _ _ _ HT HE) as HE'.
  unfold formula_reading at 1 in HF.
  pose proof (c_mp _ _ _ HF HE') as HO. apply c_and_intro.
  - eapply c_and_left. exact HO.
  - rewrite !map_app. simpl. eapply hard_conj_replace.
    + eapply c_mp; [apply c_theorem, h_axiom, ax_box_k|].
      eapply c_box_monotone; [apply himpl_and_right|exact HT].
    + apply c_and_right in HO. rewrite map_app in HO. simpl in HO. exact HO.
Qed.

(** The erased premise supplies exactly the boxed evidence needed at each
    ancestor.  No assumption about the location or number of old outputs
    is necessary for this invariant. *)
Theorem erased_evidence_context : forall c u s t,
  input_reading u = input_reading s ->
  himpl (formula_reading u) (reading_transition s t) ->
  himpl (formula_reading (fill (erase_context c) u))
    (reading_transition (fill c s) (fill c t)).
Proof.
  induction c as [|Gamma o before c IH after]; intros u s t HE HT; simpl;
    [exact HT|].
  specialize (IH u s t HE HT).
  pose proof (hard_input_erased_context c u s HE) as HEc.
  apply himpl_intro. unfold reading_transition at 1. apply c_and_intro.
  - apply consequence_deduction.
    eapply hard_transition_under.
    + eapply c_box_monotone; [exact IH|].
      eapply hard_evidence_under; [exact HEc| |].
      * apply c_assume. left. reflexivity.
      * apply c_assume. now right.
    + apply c_assume. now right.
  - apply consequence_deduction.
    unfold formula_reading at 1. apply consequence_deduction.
    eapply hard_formula_transition_under.
    + eapply c_box_monotone; [exact IH|].
      eapply hard_evidence_under; [exact HEc| |].
      * apply c_assume. left. left. reflexivity.
      * apply c_assume. now right.
    + apply c_assume. now right.
    + apply c_assume. left. now right.
Qed.

Lemma imp_input_local_transition : forall Gamma o ts A B,
  himpl
    (formula_reading (Node (Imp A B :: Gamma) (Some A) (map erase ts)))
    (reading_transition
      (Node (Imp A B :: Gamma) o ts) (Node (B :: Gamma) o ts)).
Proof.
  intros Gamma o ts A B. unfold reading_transition.
  cbn [formula_reading input_reading output_formula conj].
  rewrite hard_erased_inputs. hpropositional.
Qed.

Theorem imp_input_reading_transition : forall c Gamma o ts A B,
  himpl
    (formula_reading
      (fill (erase_context c)
        (Node (Imp A B :: Gamma) (Some A) (map erase ts))))
    (reading_transition
      (fill c (Node (Imp A B :: Gamma) o ts))
      (fill c (Node (B :: Gamma) o ts))).
Proof.
  intros c Gamma o ts A B. apply erased_evidence_context.
  - cbn [input_reading]. now rewrite hard_erased_inputs.
  - apply imp_input_local_transition.
Qed.

Theorem imp_input_formula_sound : forall c Gamma o ts A B,
  hilbert
    (formula_reading
      (fill (erase_context c)
        (Node (Imp A B :: Gamma) (Some A) (map erase ts)))) ->
  hilbert (formula_reading (fill c (Node (B :: Gamma) o ts))) ->
  hilbert (formula_reading (fill c (Node (Imp A B :: Gamma) o ts))).
Proof.
  intros c Gamma o ts A B Hfirst Hsecond.
  pose proof (h_mp _ _ (imp_input_reading_transition c Gamma o ts A B) Hfirst)
    as HT.
  unfold reading_transition in HT.
  eapply h_mp; [|exact Hsecond].
  eapply h_mp; [apply h_axiom, ax_and_right|exact HT].
Qed.
