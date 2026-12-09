From Stdlib Require Import Lists.List.
From PiazzaIS4 Require Import IS4.FormulaTranslation.InterpretationProperties
  IS4.FormulaTranslation.LocalRules IS4.FormulaTranslation.ContextRules
  IS4.FormulaTranslation.HardRules IS4.FormulaTranslation.ModalPropagation
  IS4.FormulaTranslation.DiamondPropagation.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus.
Import ListNotations.

Lemma reading_positive_context_theorem : forall c t,
  output_free (fill c (input_leaf [])) -> hilbert (formula_reading t) ->
  hilbert (formula_reading (fill c t)).
Proof.
  intros c t HC HT. eapply h_mp.
  - apply (reading_positive_context c (input_leaf []) t HC).
    now apply himpl_theorem.
  - now apply formula_reading_output_free.
Qed.

Lemma h_and_readings : forall s t,
  hilbert (formula_reading s) -> hilbert (formula_reading t) ->
  hilbert (And (formula_reading s) (formula_reading t)).
Proof.
  intros. apply consequence_empty, c_and_intro; now apply c_theorem.
Qed.

(** Every actual rule of the calculus is translated, including its deep
    context, erasure, and propagation side conditions. *)
Theorem raw_rule_formula_sound : forall r C Ps,
  raw_rule r C Ps -> full C ->
  Forall (fun P => hilbert (formula_reading P)) Ps ->
  hilbert (formula_reading C).
Proof.
  intros r C Ps HR. destruct HR; intros HC HP.
  - destruct (full_output_context c (Atom p :: Gamma) (Atom p) ts HC) as [Hc Hts].
    apply reading_positive_context_theorem; [exact Hc|now apply reading_id].
  - apply reading_context_bot.
  - inversion HP as [|P Ps Hprem Hnil]; subst.
    destruct (reading_and_input Gamma o ts A B) as [[HE _] [_ HF]].
    eapply h_mp; [eapply reading_context_implication; [exact HE|exact HF]|exact Hprem].
  - inversion HP as [|P Ps HA Htail]; subst.
    inversion Htail as [|Q Qs HB Hnil]; subst.
    eapply h_mp; [apply (reading_binary_context c
      (Node Gamma (Some A) ts) (Node Gamma (Some B) ts)
      (Node Gamma (Some (And A B)) ts))|apply h_and_readings; eassumption].
    + eapply himpl_trans; [apply himpl_refl|apply himpl_or_left].
    + apply reading_and_output.
  - inversion HP as [|P Ps HA Htail]; subst.
    inversion Htail as [|Q Qs HB Hnil]; subst.
    destruct (reading_or_input Gamma o ts A B) as [HE HF].
    eapply h_mp; [eapply reading_binary_context; eassumption|].
    apply h_and_readings; eassumption.
  - inversion HP as [|P Ps Hprem Hnil]; subst.
    eapply h_mp; [apply reading_context_implication|exact Hprem].
    + apply himpl_refl.
    + apply reading_or_output_left.
  - inversion HP as [|P Ps Hprem Hnil]; subst.
    eapply h_mp; [apply reading_context_implication|exact Hprem].
    + apply himpl_refl.
    + apply reading_or_output_right.
  - inversion HP as [|P Ps Hprem Hnil]; subst.
    destruct (full_output_context c Gamma (Imp A B) ts HC) as [Hc Hts].
    eapply h_mp; [apply reading_positive_context; [exact Hc|now apply reading_imp_output]|exact Hprem].
  - inversion HP as [|P Ps HA Htail]; subst.
    inversion Htail as [|Q Qs HB Hnil]; subst.
    eapply imp_input_formula_sound; eassumption.
  - inversion HP as [|P Ps Hprem Hnil]; subst.
    destruct (reading_diamond_input Gamma o ts A) as [[HE _] [_ HF]].
    eapply h_mp; [eapply reading_context_implication; [exact HE|exact HF]|exact Hprem].
  - inversion HP as [|P Ps Hprem Hnil]; subst.
    destruct (full_output_context c Gamma (Box A) ts HC) as [Hc Hts].
    eapply h_mp; [apply reading_positive_context; [exact Hc|now apply reading_box_output]|exact Hprem].
  - inversion HP as [|P Ps Hprem Hnil]; subst.
    eapply prop_diamond_formula_sound; eassumption.
  - inversion HP as [|P Ps Hprem Hnil]; subst.
    eapply prop_box_formula_sound; eassumption.
Qed.

Lemma display_reading_theorem : forall s t,
  display s t -> hilbert (formula_reading s) -> hilbert (formula_reading t).
Proof.
  intros s t HD HS. eapply h_mp; [exact (proj1 (proj2 (reading_display s t HD)))|exact HS].
Qed.

Theorem rule_formula_sound : forall r C Ps,
  rule r C Ps -> Forall (fun P => hilbert (formula_reading P)) Ps ->
  hilbert (formula_reading C).
Proof.
  intros r C Ps [r' C' Ps' C0 Ps0 HR HD Hds HC HPfull] HP.
  eapply display_reading_theorem; [exact HD|].
  eapply raw_rule_formula_sound; [exact HR| |].
  - apply (proj2 (display_full _ _ HD)), HC.
  - clear HR HD HC HPfull. induction Hds; inversion HP; subst; constructor.
    + eapply display_reading_theorem; [apply display_sym; exact H|eassumption].
    + now apply IHHds.
Qed.

Theorem derivation_formula_sound : forall C h,
  derivation C h -> hilbert (formula_reading C).
Proof.
  intros C h d. induction d;
    eapply rule_formula_sound; [eassumption|constructor|eassumption|
      constructor; [eassumption|constructor]|eassumption|
      constructor; [eassumption|constructor; [eassumption|constructor]]].
Qed.

Corollary provable_formula_sound : forall C,
  provable C -> hilbert (formula_reading C).
Proof. intros C [h [d]]. now apply (derivation_formula_sound C h d). Qed.

Theorem nested_hilbert : forall A, theorem A -> hilbert A.
Proof.
  intros A H. eapply h_mp; [exact (proj1 (formula_reading_formula_sequent A))|].
  now apply provable_formula_sound.
Qed.
