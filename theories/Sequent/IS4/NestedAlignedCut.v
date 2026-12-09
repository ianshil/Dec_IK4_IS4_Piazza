From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus IS4.Nested.NestedProofInduction IS4.Nested.CutReduction IS4.Nested.NestedBottom
  IS4.Nested.NestedCutAlignment IS4.Nested.NestedRetainedCalculus.
Import ListNotations.

Definition AlignedCut A h k := forall L R C,
  provable_height h L -> provable_height k R -> cut_alignment A L R C -> provable C.

Definition AlignedCutBelow A n := forall h k, h + k < n -> AlignedCut A h k.

Lemma cut_at_aligned : forall A h k, CutAt A h k -> AlignedCut A h k.
Proof.
  intros A h k HC L R C [d] [e] H.
  destruct (cut_alignment_recover A L R C H (derivation_full _ _ d))
    as [c [Gamma [o [ts [HL [HR ->]]]]]].
  apply (HC c Gamma o ts).
  - exact (derivation_change_display _ _ d _ HL).
  - exact (derivation_change_display _ _ e _ HR).
Qed.

Lemma aligned_cut_at : forall A h k, AlignedCut A h k -> CutAt A h k.
Proof.
  intros A h k H c Gamma o ts d e.
  eapply H; [constructor; exact d |constructor; exact e |apply cut_alignment_concrete].
Qed.

Lemma aligned_cut_initial_left : forall A k, AlignedCut A 0 k.
Proof. intros. apply cut_at_aligned, cut_initial_left. Qed.

Lemma aligned_cut_initial_right : forall A h, AlignedCut A h 0.
Proof. intros. apply cut_at_aligned, cut_initial_right. Qed.

Lemma aligned_cut_bottom : forall h k, AlignedCut Bot h k.
Proof. intros. apply cut_at_aligned, cut_bottom_admissible. Qed.

Lemma aligned_cut_left_display : forall A L L', display L L' ->
  (forall k R C, provable_height k R -> cut_alignment A L R C -> provable C) ->
  forall k R C, provable_height k R -> cut_alignment A L' R C -> provable C.
Proof.
  intros A L L' HD IH k R C d H.
  destruct (cut_alignment_display_left A L' L (display_sym _ _ HD) R C H)
    as [R' [C' [H' [HR HC]]]].
  apply (proj2 (provable_change_display C C' HC)).
  apply (IH k R' C'); [exact (provable_height_display k R R' HR d) |exact H'].
Qed.

(** Bounded local cut induction assumptions. They quantify over the same
    original proof certificates as the final statement. *)
Fixpoint cut_formula_size (A : formula) : nat :=
  match A with
  | Atom _ | Bot => 1
  | And B C | Or B C | Imp B C => S (cut_formula_size B + cut_formula_size C)
  | Box B | Diamond B => S (cut_formula_size B)
  end.

Definition SmallerFormulaCuts A := forall B,
  cut_formula_size B < cut_formula_size A -> forall h k, AlignedCut B h k.

Lemma retained_height_original : forall h C,
  retained_provable_height h C -> provable_height h C.
Proof. intros h C [d]. constructor. exact (retained_to_original _ _ d). Qed.

Lemma original_height_retained : forall h C,
  provable_height h C -> retained_provable_height h C.
Proof. intros h C [d]. exact (original_to_retained _ _ d). Qed.
