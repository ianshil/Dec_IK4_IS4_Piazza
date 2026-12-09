From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus IS4.Nested.NestedIdentity IS4.Nested.NestedStructural IS4.Nested.NestedWeakening
  IS4.Nested.NestedProofInduction IS4.Nested.CutReduction IS4.Nested.NestedCutAlignment IS4.Nested.NestedAlignedCut.
Import ListNotations.

Lemma aligned_inputs_add : forall A o Gamma Delta Xi B,
  aligned_inputs A o Gamma Delta Xi ->
  aligned_inputs A o (B :: Gamma) (B :: Delta) (B :: Xi).
Proof.
  intros A o Gamma Delta Xi B [Hleft [[E Hright] |[E Hright]]]; split.
  - intro X. simpl. now rewrite (Hleft X).
  - left. split; [exact E |]. intro X. simpl. now rewrite (Hright X).
  - intro X. simpl. now rewrite (Hleft X).
  - right. split; [exact E |]. intro X. simpl. rewrite (Hright X). simpl. tauto.
Qed.

Lemma proof_deep_input_prepend : forall h c Gamma o ts A,
  provable_height h (fill c (Node Gamma o ts)) ->
  provable_height h (fill c (Node (A :: Gamma) o ts)).
Proof.
  intros h c Gamma o ts A [d]. eapply derivation_deep_input_inclusion; [exact d |].
  intros X HX. now right.
Qed.

Lemma proof_deep_child_prepend : forall h c Gamma o ts t,
  output_free t -> provable_height h (fill c (Node Gamma o ts)) ->
  provable_height h (fill c (Node Gamma o (t :: ts))).
Proof.
  intros h c Gamma o ts t Ht [d].
  pose proof (derivation_deep_external_weakening c Gamma o ts h d [t]
    (Forall_cons t Ht (Forall_nil _))) as HH.
  eapply provable_height_display; [|exact HH].
  apply display_inside, display_children, Permutation_sym.
  pose proof (Permutation_middle ts [] t) as HP. now rewrite app_nil_r in HP.
Qed.

Theorem aligned_cut_right_and_output : forall A h k l rc Gamma ts B D L C,
  AlignedCutBelow A (h + S (Nat.max k l)) ->
  provable_height h L ->
  provable_height k (fill rc (Node Gamma (Some B) ts)) ->
  provable_height l (fill rc (Node Gamma (Some D) ts)) ->
  full (fill rc (Node Gamma (Some (And B D)) ts)) ->
  cut_alignment A L (fill rc (Node Gamma (Some (And B D)) ts)) C -> provable C.
Proof.
  intros A h k l rc Gamma ts B D L C IH HL HB HD HF Ha.
  destruct (ca_focus_right A rc (Node Gamma (Some (And B D)) ts) L C Ha)
    as [lc [cc [ll [c [EL [EC [Hctx Hfocus]]]]]]].
  inversion Hfocus as [Lambda Gamma0 Xi o p ls rs cs Hi Hchildren]; subst.
  eapply provable_binary; [apply r_and_output | | |].
  - eapply ca_full; [exact Ha |exact HF].
  - apply (IH h k ltac:(lia) (fill lc (Node Lambda o ls))
      (fill rc (Node Gamma (Some B) ts))); [exact HL |exact HB |].
    apply (ca_fill A lc rc cc Hctx). now constructor.
  - apply (IH h l ltac:(lia) (fill lc (Node Lambda o ls))
      (fill rc (Node Gamma (Some D) ts))); [exact HL |exact HD |].
    apply (ca_fill A lc rc cc Hctx). now constructor.
Qed.

Theorem aligned_cut_right_or_output_left : forall A h k rc Gamma ts B D L C,
  AlignedCutBelow A (h + S k) -> provable_height h L ->
  provable_height k (fill rc (Node Gamma (Some B) ts)) ->
  full (fill rc (Node Gamma (Some (Or B D)) ts)) ->
  cut_alignment A L (fill rc (Node Gamma (Some (Or B D)) ts)) C -> provable C.
Proof.
  intros A h k rc Gamma ts B D L C IH HL HB HF Ha.
  destruct (ca_focus_right A rc (Node Gamma (Some (Or B D)) ts) L C Ha)
    as [lc [cc [ll [c [EL [EC [Hctx Hfocus]]]]]]].
  inversion Hfocus as [Lambda Gamma0 Xi o p ls rs cs Hi Hchildren]; subst.
  eapply provable_unary; [apply r_or_output_left | |].
  - eapply ca_full; [exact Ha |exact HF].
  - apply (IH h k ltac:(lia) (fill lc (Node Lambda o ls))
      (fill rc (Node Gamma (Some B) ts))); [exact HL |exact HB |].
    apply (ca_fill A lc rc cc Hctx). now constructor.
Qed.

Theorem aligned_cut_right_or_output_right : forall A h k rc Gamma ts B D L C,
  AlignedCutBelow A (h + S k) -> provable_height h L ->
  provable_height k (fill rc (Node Gamma (Some D) ts)) ->
  full (fill rc (Node Gamma (Some (Or B D)) ts)) ->
  cut_alignment A L (fill rc (Node Gamma (Some (Or B D)) ts)) C -> provable C.
Proof.
  intros A h k rc Gamma ts B D L C IH HL HD HF Ha.
  destruct (ca_focus_right A rc (Node Gamma (Some (Or B D)) ts) L C Ha)
    as [lc [cc [ll [c [EL [EC [Hctx Hfocus]]]]]]].
  inversion Hfocus as [Lambda Gamma0 Xi o p ls rs cs Hi Hchildren]; subst.
  eapply provable_unary; [apply r_or_output_right | |].
  - eapply ca_full; [exact Ha |exact HF].
  - apply (IH h k ltac:(lia) (fill lc (Node Lambda o ls))
      (fill rc (Node Gamma (Some D) ts))); [exact HL |exact HD |].
    apply (ca_fill A lc rc cc Hctx). now constructor.
Qed.

Theorem aligned_cut_right_imp_output : forall A h k rc Gamma ts B D L C,
  AlignedCutBelow A (h + S k) -> provable_height h L ->
  provable_height k (fill rc (Node (B :: Gamma) (Some D) ts)) ->
  full (fill rc (Node Gamma (Some (Imp B D)) ts)) ->
  cut_alignment A L (fill rc (Node Gamma (Some (Imp B D)) ts)) C -> provable C.
Proof.
  intros A h k rc Gamma ts B D L C IH HL HD HF Ha.
  destruct (ca_focus_right A rc (Node Gamma (Some (Imp B D)) ts) L C Ha)
    as [lc [cc [ll [c [EL [EC [Hctx Hfocus]]]]]]].
  inversion Hfocus as [Lambda Gamma0 Xi o p ls rs cs Hi Hchildren]; subst.
  eapply provable_unary; [apply r_imp_output | |].
  - eapply ca_full; [exact Ha |exact HF].
  - apply (IH h k ltac:(lia) (fill lc (Node (B :: Lambda) o ls))
      (fill rc (Node (B :: Gamma) (Some D) ts))).
    + now apply proof_deep_input_prepend.
    + exact HD.
    + apply (ca_fill A lc rc cc Hctx). constructor; [now apply aligned_inputs_add |exact Hchildren].
Qed.

Theorem aligned_cut_right_box_output : forall A h k rc Gamma ts B L C,
  AlignedCutBelow A (h + S k) -> provable_height h L ->
  provable_height k (fill rc (Node Gamma None (formula_sequent B :: ts))) ->
  full (fill rc (Node Gamma (Some (Box B)) ts)) ->
  cut_alignment A L (fill rc (Node Gamma (Some (Box B)) ts)) C -> provable C.
Proof.
  intros A h k rc Gamma ts B L C IH HL HB HF Ha.
  destruct (ca_focus_right A rc (Node Gamma (Some (Box B)) ts) L C Ha)
    as [lc [cc [ll [c [EL [EC [Hctx Hfocus]]]]]]].
  inversion Hfocus as [Lambda Gamma0 Xi o p ls rs cs Hi Hchildren]; subst.
  eapply provable_unary; [apply r_box_output | |].
  - eapply ca_full; [exact Ha |exact HF].
  - apply (IH h k ltac:(lia) (fill lc (Node Lambda o (input_leaf [] :: ls)))
      (fill rc (Node Gamma None (formula_sequent B :: ts)))).
    + now apply proof_deep_child_prepend.
    + exact HB.
    + apply (ca_fill A lc rc cc Hctx). constructor; [exact Hi |].
      constructor; [exact (ca_erase A (formula_sequent B)) |exact Hchildren].
Qed.

Lemma ca_put_right : forall A L R C B,
  cut_alignment A L R C -> cut_alignment A L (put_output B R) (put_output B C).
Proof. intros A L R C B H. inversion H; subst. cbn [put_output]. now constructor. Qed.

Lemma ca_unput_right : forall A L R C B,
  output_free R -> cut_alignment A L (put_output B R) C ->
  exists C0, C = put_output B C0 /\ cut_alignment A L R C0.
Proof.
  intros A L [Gamma o ts] C B HF H.
  unfold output_free in HF. cbn [outputs] in HF.
  destruct o; [cbn [output_weight] in HF; lia |].
  cbn [put_output] in H. inversion H as [Lambda Gamma0 Xi p o0 ls rs cs Hi Hchildren]; subst.
  exists (Node Xi None cs). split; [reflexivity |now constructor].
Qed.

Lemma ca_context_strict_right : forall A lc rc cc,
  cut_alignment_context A lc rc cc -> reflexive_context rc -> reflexive_context cc.
Proof. intros A lc rc cc H. intros; apply reflexive_context_all. Qed.

Theorem aligned_cut_right_prop_diamond : forall A h k outer path t B L C,
  AlignedCutBelow A (h + S k) -> provable_height h L ->
  provable_height k (fill outer (fill path (put_output B t))) ->
  reflexive_context path -> output_free (fill outer (fill path t)) ->
  full (fill outer (put_output (Diamond B) (fill path t))) ->
  cut_alignment A L (fill outer (put_output (Diamond B) (fill path t))) C -> provable C.
Proof.
  intros A h k outer path t B L C IH HL HB Hpath Hfree HF Ha.
  destruct (ca_focus_right A outer (put_output (Diamond B) (fill path t)) L C Ha)
    as [lo [co [l [c [EL [EC [Houter Hfocus]]]]]]]. subst L C.
  assert (Hpathfree : output_free (fill path t)).
  { unfold output_free in *. rewrite outputs_fill in Hfree. lia. }
  destruct (ca_unput_right A l (fill path t) c (Diamond B) Hpathfree Hfocus)
    as [c0 [Ec Hbase]]. subst c.
  destruct (ca_focus_right A path t l c0 Hbase)
    as [lp [cp [ll [ct [El [Ec0 [Hinner Hpoint]]]]]]]. subst l c0.
  eapply provable_unary with (r := PropDiamond).
  - apply r_prop_diamond.
    + eapply ca_context_strict_right; eassumption.
    + pose proof (ca_fill A lo outer co Houter
        (fill lp ll) (fill path t) (fill cp ct)
        (ca_fill A lp path cp Hinner ll t ct Hpoint)) as Hal.
      unfold output_free in *. now rewrite <- (ca_outputs _ _ _ _ Hal).
  - eapply ca_full; [exact Ha |exact HF].
  - apply (IH h k ltac:(lia) (fill lo (fill lp ll))
      (fill outer (fill path (put_output B t)))); [exact HL |exact HB |].
    apply (ca_fill A lo outer co Houter), (ca_fill A lp path cp Hinner).
    now apply ca_put_right.
Qed.
