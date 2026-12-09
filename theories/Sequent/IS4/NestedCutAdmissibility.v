From Stdlib Require Import Lists.List Arith.PeanoNat Arith.Wf_nat Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus
  IS4.Nested.NestedIdentity IS4.Nested.NestedProofInduction IS4.Nested.NestedRetainedCalculus IS4.Nested.NestedCutAlignment
  IS4.Nested.NestedAlignedCut IS4.Nested.NestedCutFormula IS4.Nested.NestedCutLeft IS4.Nested.NestedPrincipalView
  IS4.Nested.NestedIntroducedCut IS4.Nested.CutReduction.
Import ListNotations.

(** The left side of the lexicographic cut induction. Once the last left
    inference introduces its output, the separate right-side analysis is
    applicable. All other left inferences have already been commuted. *)
Lemma aligned_cut_left_step : forall A,
  (forall h k L R C, AlignedCutBelow A (h + k) ->
    LeftIntroduced A h L -> provable_height k R -> cut_alignment A L R C -> provable C) ->
  forall h k, AlignedCutBelow A (h + k) -> AlignedCut A h k.
Proof.
  intros A Hintro h k IH L R C HL HR HA.
  destruct HL as [d]. destruct (original_to_retained L h d) as [dr].
  revert k IH R C HR HA.
  eapply (retained_derivation_cases_raw
    (fun n L => forall k, AlignedCutBelow A (n + k) -> forall R C,
      provable_height k R -> cut_alignment A L R C -> provable C));
    [| | | |exact dr].
  - intros n S T HD HS k HB R C HR HA.
    destruct (cut_alignment_display_left A T S (display_sym _ _ HD) R C HA)
      as [R' [C' [HA' [HR' HC']]]].
    apply (proj2 (provable_change_display C C' HC')).
    exact (HS k HB R' C' (provable_height_display k R R' HR' HR) HA').
  - intros r S Hr HF k HB R C HR HA.
    apply (aligned_cut_initial_left A k S R C); [|exact HR |exact HA].
    constructor. apply (d_initial r). exact (retained_raw_original _ _ _ Hr HF).
  - intros r S P n Hr HF HP k HB R C HR HA.
    inversion Hr; subst.
    + eapply aligned_cut_left_and_input; eassumption.
    + pose proof (ca_left_output_formula _ _ _ _ _ _ _ HA) as E. subst A.
      eapply Hintro; [exact HB |eapply left_introduced_or_left; eassumption |exact HR |exact HA].
    + pose proof (ca_left_output_formula _ _ _ _ _ _ _ HA) as E. subst A.
      eapply Hintro; [exact HB |eapply left_introduced_or_right; eassumption |exact HR |exact HA].
    + pose proof (ca_left_output_formula _ _ _ _ _ _ _ HA) as E. subst A.
      eapply Hintro; [exact HB |eapply left_introduced_imp; eassumption |exact HR |exact HA].
    + eapply aligned_cut_left_diamond_input; eassumption.
    + pose proof (ca_left_output_formula _ _ _ _ _ _ _ HA) as E. subst A.
      eapply Hintro; [exact HB |eapply left_introduced_box; eassumption |exact HR |exact HA].
    + pose proof (ca_left_put_formula _ _ _ _ _ _ HA) as E. subst A.
      eapply Hintro; [exact HB |eapply left_introduced_diamond; eassumption |exact HR |exact HA].
    + eapply aligned_cut_left_prop_box; eassumption.
  - intros r S P Q n m Hr HF HP HQ k HB R C HR HA.
    inversion Hr; subst.
    + pose proof (ca_left_output_formula _ _ _ _ _ _ _ HA) as E. subst A.
      eapply Hintro; [exact HB |eapply left_introduced_and; eassumption |exact HR |exact HA].
    + eapply aligned_cut_left_or_input; eassumption.
    + eapply aligned_cut_left_imp_input; eassumption.
Qed.

(** The complete well-founded induction scheme: formula size is primary,
    and the sum of the two proof heights is secondary. The only supplied
    argument is the independently proved principal/right-side analysis. *)
Theorem aligned_cut_from_introduced :
  (forall A, SmallerFormulaCuts A -> forall h k L R C,
    AlignedCutBelow A (h + k) -> LeftIntroduced A h L ->
    provable_height k R -> cut_alignment A L R C -> provable C) ->
  forall A h k, AlignedCut A h k.
Proof.
  intros Hintro.
  assert (Hsize : forall n A, cut_formula_size A = n -> forall h k, AlignedCut A h k).
  { intro n. induction n using lt_wf_ind. intros A EA.
    assert (Hsmall : SmallerFormulaCuts A).
    { intros B Hlt. apply (H (cut_formula_size B)); [lia |reflexivity]. }
    assert (Hsum : forall m h k, h + k = m -> AlignedCut A h k).
    { intro m. induction m using lt_wf_ind. intros h k Ehk.
      apply (aligned_cut_left_step A (Hintro A Hsmall) h k).
      intros i j Hij. apply (H0 (i + j)); [lia |reflexivity]. }
    intros h k. apply (Hsum (h + k)); reflexivity. }
  intros A h k. apply (Hsize (cut_formula_size A) A); reflexivity.
Qed.

(** Unconditional cut admissibility for the existing set-valued nested
    calculus. Both induction hypotheses are discharged, including the
    principal modal reductions and arbitrary changes of display. *)
Theorem aligned_cut_admissible : forall A h k, AlignedCut A h k.
Proof. exact (aligned_cut_from_introduced introduced_cut). Qed.

Theorem nested_cut_admissible : NestedCutAdmissibility.
Proof.
  intros A h k. apply aligned_cut_at, aligned_cut_admissible.
Qed.
