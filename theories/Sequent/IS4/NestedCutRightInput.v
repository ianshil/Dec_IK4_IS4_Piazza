From Stdlib Require Import Lists.List Sorting.Permutation Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus
  IS4.Nested.NestedIdentity IS4.Nested.NestedStructural IS4.Nested.NestedWeakening IS4.Nested.NestedRetaining IS4.Nested.NestedProofInduction
  IS4.Nested.NestedCutAlignment IS4.Nested.NestedAlignedCut IS4.Nested.NestedCutLeft IS4.Nested.NestedCutRightOutput IS4.Nested.CutReduction.
Import ListNotations.

(** A right input rule commutes with cut when its principal input is present
    in the common context. The three matched foci are explicit so these
    lemmas can be applied directly after [ca_focus_right]. *)
Theorem aligned_cut_right_and_input : forall A lc rc cc Gamma Delta Xi o p ls rs cs B D h k,
  cut_alignment_context A lc rc cc -> aligned_inputs A o Gamma Delta Xi ->
  cut_alignment_list A ls rs cs -> In (And B D) Xi ->
  full (fill cc (Node Xi p cs)) ->
  AlignedCutBelow A (h + S k) ->
  provable_height h (fill lc (Node Gamma o ls)) ->
  provable_height k (fill rc (Node (B :: D :: Delta) p rs)) ->
  provable (fill cc (Node Xi p cs)).
Proof.
  intros A lc rc cc Gamma Delta Xi o p ls rs cs B D h k Hctx Hi Hchildren HB HF IH HL HR.
  apply (cut_provable_and_member cc Xi p cs B D HB HF).
  apply (IH h k ltac:(lia)
    (fill lc (Node (B :: D :: Gamma) o ls))
    (fill rc (Node (B :: D :: Delta) p rs))).
  - exact (cut_height_input_prefix lc Gamma o ls h [B; D] HL).
  - exact HR.
  - apply ca_fill with (1 := Hctx). constructor; [|exact Hchildren].
    exact (aligned_inputs_prefix A o Gamma Delta Xi [B; D] Hi).
Qed.

Theorem aligned_cut_right_or_input : forall A lc rc cc Gamma Delta Xi o p ls rs cs B D h k j,
  cut_alignment_context A lc rc cc -> aligned_inputs A o Gamma Delta Xi ->
  cut_alignment_list A ls rs cs -> In (Or B D) Xi ->
  full (fill cc (Node Xi p cs)) ->
  AlignedCutBelow A (h + S (Nat.max k j)) ->
  provable_height h (fill lc (Node Gamma o ls)) ->
  provable_height k (fill rc (Node (B :: Delta) p rs)) ->
  provable_height j (fill rc (Node (D :: Delta) p rs)) ->
  provable (fill cc (Node Xi p cs)).
Proof.
  intros A lc rc cc Gamma Delta Xi o p ls rs cs B D h k j Hctx Hi Hchildren HB HF IH HL HR HS.
  apply (cut_provable_or_member cc Xi p cs B D HB HF).
  - apply (IH h k ltac:(lia) (fill lc (Node (B :: Gamma) o ls))
      (fill rc (Node (B :: Delta) p rs))).
    + exact (cut_height_input_prefix lc Gamma o ls h [B] HL).
    + exact HR.
    + apply ca_fill with (1 := Hctx). constructor; [|exact Hchildren].
      exact (aligned_inputs_prefix A o Gamma Delta Xi [B] Hi).
  - apply (IH h j ltac:(lia) (fill lc (Node (D :: Gamma) o ls))
      (fill rc (Node (D :: Delta) p rs))).
    + exact (cut_height_input_prefix lc Gamma o ls h [D] HL).
    + exact HS.
    + apply ca_fill with (1 := Hctx). constructor; [|exact Hchildren].
      exact (aligned_inputs_prefix A o Gamma Delta Xi [D] Hi).
Qed.

Lemma ca_erase_right : forall A L R C,
  cut_alignment A L R C -> cut_alignment A L (erase R) (erase C).
Proof.
  fix IH 5. intros A L R C H.
  destruct H as [Gamma Delta Xi o p ls rs cs Hi Hchildren].
  simpl. constructor; [exact Hi |].
  induction Hchildren; simpl; constructor; auto.
Qed.

Lemma ca_list_erase_right : forall A ls rs cs,
  cut_alignment_list A ls rs cs ->
  cut_alignment_list A ls (map erase rs) (map erase cs).
Proof. intros A ls rs cs H. induction H; simpl; constructor; auto using ca_erase_right. Qed.

Lemma ca_context_erase_right : forall A lc rc cc,
  cut_alignment_context A lc rc cc ->
  cut_alignment_context A lc (erase_context rc) (erase_context cc).
Proof.
  intros A lc rc cc H. induction H; simpl; constructor;
    auto using ca_list_erase_right.
Qed.

Theorem aligned_cut_right_imp_input : forall A lc rc cc Gamma Delta Xi o p ls rs cs B D h k j,
  cut_alignment_context A lc rc cc -> aligned_inputs A o Gamma Delta Xi ->
  cut_alignment_list A ls rs cs -> In (Imp B D) Xi ->
  full (fill cc (Node Xi p cs)) ->
  AlignedCutBelow A (h + S (Nat.max k j)) ->
  provable_height h (fill lc (Node Gamma o ls)) ->
  provable_height k (cut_left B rc Delta rs) ->
  provable_height j (fill rc (Node (D :: Delta) p rs)) ->
  provable (fill cc (Node Xi p cs)).
Proof.
  intros A lc rc cc Gamma Delta Xi o p ls rs cs B D h k j Hctx Hi Hchildren HB HF IH HL HR HS.
  apply (cut_provable_imp_member cc Xi p cs B D HB HF).
  - apply (IH h k ltac:(lia) (fill lc (Node Gamma o ls)) (cut_left B rc Delta rs));
      [exact HL |exact HR |].
    unfold cut_left. apply ca_fill with (1 := ca_context_erase_right A lc rc cc Hctx).
    constructor; [exact Hi |now apply ca_list_erase_right].
  - apply (IH h j ltac:(lia) (fill lc (Node (D :: Gamma) o ls))
      (fill rc (Node (D :: Delta) p rs))).
    + exact (cut_height_input_prefix lc Gamma o ls h [D] HL).
    + exact HS.
    + apply ca_fill with (1 := Hctx). constructor; [|exact Hchildren].
      exact (aligned_inputs_prefix A o Gamma Delta Xi [D] Hi).
Qed.

Theorem aligned_cut_right_diamond_input : forall A lc rc cc Gamma Delta Xi o p ls rs cs B h k,
  cut_alignment_context A lc rc cc -> aligned_inputs A o Gamma Delta Xi ->
  cut_alignment_list A ls rs cs -> In (Diamond B) Xi ->
  full (fill cc (Node Xi p cs)) ->
  AlignedCutBelow A (h + S k) ->
  provable_height h (fill lc (Node Gamma o ls)) ->
  provable_height k (fill rc (Node Delta p (input_leaf [B] :: rs))) ->
  provable (fill cc (Node Xi p cs)).
Proof.
  intros A lc rc cc Gamma Delta Xi o p ls rs cs B h k Hctx Hi Hchildren HB HF IH HL HR.
  apply (cut_provable_diamond_member cc Xi p cs B HB HF).
  apply (IH h k ltac:(lia) (fill lc (Node Gamma o (input_leaf [B] :: ls)))
    (fill rc (Node Delta p (input_leaf [B] :: rs)))).
  - exact (cut_height_child_prefix lc Gamma o ls h (input_leaf [B]) eq_refl HL).
  - exact HR.
  - apply ca_fill with (1 := Hctx). constructor; [exact Hi |].
    constructor; [apply ca_input_leaf |exact Hchildren].
Qed.

Theorem aligned_cut_right_prop_box : forall A lo ro co l path t c B h k,
  cut_alignment_context A lo ro co ->
  cut_alignment A l (fill path t) c -> reflexive_context path ->
  root_has (Box B) c -> full (fill co c) ->
  AlignedCutBelow A (h + S k) ->
  provable_height h (fill lo l) ->
  provable_height k (fill ro (fill path (add_input B t))) ->
  provable (fill co c).
Proof.
  intros A lo ro co l path t c B h k Houter Hfocus Hpath HB HF IH HL HR.
  destruct (ca_focus_right A path t l c Hfocus)
    as [lp [cp [ll [ct [El [Ec [Hinner Hpoint]]]]]]]. subst l c.
  destruct t as [Delta p rs].
  inversion Hpoint as [Gamma D Xi o pp ls rrs cs Hi Hchildren]; subst.
  eapply provable_unary with (r := PropBox).
  - apply r_prop_box; [eapply ca_context_strict_right; eassumption |exact HB].
  - exact HF.
  - apply (IH h k ltac:(lia)
      (fill lo (fill lp (Node (B :: Gamma) o ls)))
      (fill ro (fill path (Node (B :: Delta) p rs)))).
    + rewrite <- fill_compose in HL |- *.
      exact (cut_height_input_prefix (compose lo lp) Gamma o ls h [B] HL).
    + exact HR.
    + apply ca_fill with (1 := Houter), ca_fill with (1 := Hinner).
      constructor; [|exact Hchildren].
      exact (aligned_inputs_prefix A o Gamma Delta Xi [B] Hi).
Qed.
