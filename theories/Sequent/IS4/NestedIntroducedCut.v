From Stdlib Require Import Lists.List Sorting.Permutation Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus IS4.Nested.NestedIdentity
  IS4.Nested.NestedStructural IS4.Nested.NestedProofInduction IS4.Nested.NestedRetainedCalculus IS4.Nested.NestedAlignedCut
  IS4.Nested.NestedCutAlignment IS4.Nested.NestedCutFormula IS4.Nested.NestedCutLeft IS4.Nested.NestedCutRightOutput IS4.Nested.NestedCutRightInput
  IS4.Nested.NestedOutputViews IS4.Nested.NestedPrincipalView IS4.Nested.NestedAlignedPrincipalCut IS4.Nested.NestedPrincipalModalCut.
Import ListNotations.

Lemma introduced_cut_for_right : forall R k,
  retained_derivation R k -> forall A h L C,
  SmallerFormulaCuts A -> AlignedCutBelow A (h + k) ->
  LeftIntroduced A h L -> cut_alignment A L R C -> provable C.
Proof.
  intros R k d. eapply (retained_derivation_cases_raw
    (fun k R => forall A h L C, SmallerFormulaCuts A -> AlignedCutBelow A (h + k) ->
      LeftIntroduced A h L -> cut_alignment A L R C -> provable C)); [| | | |exact d].
  - intros n S T HD HP A h L C HS HI Hintro Hal.
    destruct (cut_alignment_display_right A T S (display_sym _ _ HD) L C Hal)
      as [L' [C' [Hal' [HL' HC']]]].
    apply (proj2 (provable_change_display C C' HC')).
    apply (HP A h L' C' HS HI); [eapply left_introduced_display; eassumption |exact Hal'].
  - intros r S Hr HF A h L C HS HI Hintro Hal.
    apply (aligned_cut_initial_right A h L S C).
    + now apply left_introduced_height in Hintro.
    + apply retained_height_original. exact (retained_proof_initial r S Hr HF).
    + exact Hal.
  - intros r S P n Hr HF HP A h L C HS HI Hintro Hal.
    inversion Hr; subst.
    + pose proof (left_introduced_height _ _ _ Hintro) as HL.
      pose proof (ca_full _ _ _ _ Hal HF) as HC.
      destruct (ca_focus_right A c (Node Gamma o ts) L C Hal)
        as [lc [cc [l [ct [EL [EC [Hctx Hfocus]]]]]]].
      inversion Hfocus as [Lambda G Xi lo po ls rs cs Hi Hchildren]; subst.
      destruct (aligned_input_principal A lo Lambda Gamma Xi (And A0 B) Hi H2)
        as [Hin |[EA Eo]].
      * eapply aligned_cut_right_and_input; eassumption.
      * subst A lo. inversion Hintro; subst.
        eapply aligned_principal_and; eassumption.
    + eapply aligned_cut_right_or_output_left; eauto using left_introduced_height.
    + eapply aligned_cut_right_or_output_right; eauto using left_introduced_height.
    + eapply aligned_cut_right_imp_output; eauto using left_introduced_height.
    + pose proof (left_introduced_height _ _ _ Hintro) as HL.
      pose proof (ca_full _ _ _ _ Hal HF) as HC.
      destruct (ca_focus_right A c (Node Gamma o ts) L C Hal)
        as [lc [cc [l [ct [EL [EC [Hctx Hfocus]]]]]]].
      inversion Hfocus as [Lambda G Xi lo po ls rs cs Hi Hchildren]; subst.
      destruct (aligned_input_principal A lo Lambda Gamma Xi (Diamond A0) Hi H2)
        as [Hin |[EA Eo]].
      * eapply aligned_cut_right_diamond_input; eassumption.
      * subst A lo. inversion Hintro; subst.
        eapply aligned_principal_diamond; eassumption.
    + eapply aligned_cut_right_box_output; eauto using left_introduced_height.
    + eapply aligned_cut_right_prop_diamond; eauto using left_introduced_height.
    + pose proof (left_introduced_height _ _ _ Hintro) as HL.
      pose proof (ca_full _ _ _ _ Hal HF) as HC.
      destruct (ca_focus_right A outer (fill path t) L C Hal)
        as [lc [cc [l [ct [EL [EC [Hctx Hfocus]]]]]]]. subst L C.
      destruct (fill path t) as [Gamma o ts] eqn:Epath.
      inversion Hfocus as [Lambda G Xi lo po ls rs cs Hi Hchildren]; subst.
      simpl in H3.
      destruct (aligned_input_principal A lo Lambda Gamma Xi (Box A0) Hi H3)
        as [Hin |[EA Eo]].
      * eapply aligned_cut_right_prop_box; try eassumption.
        -- rewrite Epath. exact Hfocus.
      * subst A lo. inversion Hintro; subst.
        eapply aligned_principal_box; try eassumption. symmetry. exact Epath.
  - intros r S P Q n m Hr HF HP HQ A h L C HS HI Hintro Hal.
    inversion Hr; subst.
    + eapply aligned_cut_right_and_output; eauto using left_introduced_height.
    + pose proof (left_introduced_height _ _ _ Hintro) as HL.
      pose proof (ca_full _ _ _ _ Hal HF) as HC.
      destruct (ca_focus_right A c (Node Gamma o ts) L C Hal)
        as [lc [cc [l [ct [EL [EC [Hctx Hfocus]]]]]]].
      inversion Hfocus as [Lambda G Xi lo po ls rs cs Hi Hchildren]; subst.
      destruct (aligned_input_principal A lo Lambda Gamma Xi (Or A0 B) Hi H2)
        as [Hin |[EA Eo]].
      * eapply aligned_cut_right_or_input; eassumption.
      * subst A lo. inversion Hintro; subst.
        -- eapply aligned_principal_or_left; eassumption.
        -- eapply aligned_principal_or_right; eassumption.
    + pose proof (left_introduced_height _ _ _ Hintro) as HL.
      pose proof (ca_full _ _ _ _ Hal HF) as HC.
      destruct (ca_focus_right A c (Node Gamma o ts) L C Hal)
        as [lc [cc [l [ct [EL [EC [Hctx Hfocus]]]]]]].
      inversion Hfocus as [Lambda G Xi lo po ls rs cs Hi Hchildren]; subst.
      destruct (aligned_input_principal A lo Lambda Gamma Xi (Imp A0 B) Hi H2)
        as [Hin |[EA Eo]].
      * eapply aligned_cut_right_imp_input; eassumption.
      * subst A lo. inversion Hintro; subst.
        eapply aligned_principal_imp; eassumption.
Qed.

Theorem introduced_cut : forall A,
  SmallerFormulaCuts A -> forall h k L R C,
  AlignedCutBelow A (h + k) -> LeftIntroduced A h L ->
  provable_height k R -> cut_alignment A L R C -> provable C.
Proof.
  intros A HS h k L R C HI Hintro HR Hal.
  destruct (original_height_retained k R HR) as [dr].
  exact (introduced_cut_for_right R k dr A h L C HS HI Hintro Hal).
Qed.
