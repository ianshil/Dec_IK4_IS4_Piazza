From Stdlib Require Import Lists.List Sorting.Permutation Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus
  IS4.Nested.NestedIdentity IS4.Nested.NestedStructural IS4.Nested.NestedWeakening IS4.Nested.NestedRetaining IS4.Nested.NestedProofInduction
  IS4.Nested.NestedCutAlignment IS4.Nested.NestedAlignedCut IS4.Nested.CutReduction.
Import ListNotations.

Lemma aligned_inputs_prefix : forall A o Gamma Delta Xi extra,
  aligned_inputs A o Gamma Delta Xi ->
  aligned_inputs A o (extra ++ Gamma) (extra ++ Delta) (extra ++ Xi).
Proof.
  intros A o Gamma Delta Xi extra [Hl [[Ho Hr] |[Ho Hr]]]; split.
  - intro B. rewrite !in_app_iff, (Hl B). reflexivity.
  - left. split; [exact Ho |]. intro B. rewrite !in_app_iff, (Hr B). reflexivity.
  - intro B. rewrite !in_app_iff, (Hl B). reflexivity.
  - right. split; [exact Ho |]. intro B. rewrite in_app_iff, (Hr B).
    simpl. rewrite in_app_iff. tauto.
Qed.

Lemma ca_root_has_left : forall A L R C B,
  cut_alignment A L R C -> root_has B L -> root_has B C.
Proof. intros A L R C B H. destruct H as [Gamma Delta Xi o p ls rs cs Hi Hchildren]. simpl. apply (proj1 Hi). Qed.

Lemma ca_context_strict : forall A lc rc cc,
  cut_alignment_context A lc rc cc -> reflexive_context lc ->
  reflexive_context rc /\ reflexive_context cc.
Proof. intros A lc rc cc H. intros; split; apply reflexive_context_all. Qed.

Lemma cut_height_input_prefix : forall c Gamma o ts h extra,
  provable_height h (fill c (Node Gamma o ts)) ->
  provable_height h (fill c (Node (extra ++ Gamma) o ts)).
Proof.
  intros c Gamma o ts h extra [d]. apply (derivation_deep_input_inclusion
    c Gamma (extra ++ Gamma) o ts h d). intros A HA. apply in_or_app. now right.
Qed.

Lemma cut_height_child_prefix : forall c Gamma o ts h t,
  output_free t -> provable_height h (fill c (Node Gamma o ts)) ->
  provable_height h (fill c (Node Gamma o (t :: ts))).
Proof.
  intros c Gamma o ts h t Ht [d].
  destruct (derivation_deep_external_weakening c Gamma o ts h d [t]
    ltac:(constructor; [exact Ht |constructor])) as [e].
  constructor. eapply derivation_change_display; [exact e |].
  apply display_inside, display_children. apply (Permutation_app_comm ts [t]).
Qed.

Lemma cut_provable_and_member : forall c Gamma o ts B D,
  In (And B D) Gamma -> full (fill c (Node Gamma o ts)) ->
  provable (fill c (Node (B :: D :: Gamma) o ts)) ->
  provable (fill c (Node Gamma o ts)).
Proof.
  intros c Gamma o ts B D HB HF [h [d]]. exists (S h). constructor.
  eapply d_unary; [apply (rule_and_input_member c Gamma o ts B D); assumption |exact d].
Qed.

Lemma cut_provable_or_member : forall c Gamma o ts B D,
  In (Or B D) Gamma -> full (fill c (Node Gamma o ts)) ->
  provable (fill c (Node (B :: Gamma) o ts)) ->
  provable (fill c (Node (D :: Gamma) o ts)) -> provable (fill c (Node Gamma o ts)).
Proof.
  intros c Gamma o ts B D HB HF [h [d]] [k [e]]. exists (S (Nat.max h k)). constructor.
  eapply d_binary; [apply (rule_or_input_member c Gamma o ts B D); assumption |exact d |exact e].
Qed.

Lemma cut_provable_imp_member : forall c Gamma o ts B D,
  In (Imp B D) Gamma -> full (fill c (Node Gamma o ts)) ->
  provable (cut_left B c Gamma ts) ->
  provable (fill c (Node (D :: Gamma) o ts)) -> provable (fill c (Node Gamma o ts)).
Proof.
  intros c Gamma o ts B D HB HF [h [d]] [k [e]]. exists (S (Nat.max h k)). constructor.
  eapply d_binary; [apply (rule_imp_input_member c Gamma o ts B D); assumption |exact d |exact e].
Qed.

Lemma cut_provable_diamond_member : forall c Gamma o ts B,
  In (Diamond B) Gamma -> full (fill c (Node Gamma o ts)) ->
  provable (fill c (Node Gamma o (input_leaf [B] :: ts))) ->
  provable (fill c (Node Gamma o ts)).
Proof.
  intros c Gamma o ts B HB HF [h [d]]. exists (S h). constructor.
  eapply d_unary; [apply (rule_diamond_input_member c Gamma o ts B); assumption |exact d].
Qed.

Lemma aligned_cut_left_and_input : forall A lc Gamma o ls B D h k R C,
  In (And B D) Gamma ->
  AlignedCutBelow A (S h + k) ->
  provable_height h (fill lc (Node (B :: D :: Gamma) o ls)) ->
  provable_height k R -> cut_alignment A (fill lc (Node Gamma o ls)) R C ->
  provable C.
Proof.
  intros A lc Gamma o ls B D h k R C HB IH Hp HR HA.
  pose proof (ca_full _ _ _ _ HA (provable_height_full _ _ HR)) as HF.
  destruct (ca_focus_left A lc _ R C HA)
    as [rc [cc [r [c [-> [-> [Hctx Hfocus]]]]]]].
  inversion Hfocus as [G Delta Xi oo p ts rs cs Hi Hchildren]; subst.
  apply (cut_provable_and_member cc Xi p cs B D).
  - apply (proj1 (proj1 Hi (And B D))), HB.
  - exact HF.
  - apply (IH h k ltac:(lia) _ _ _ Hp
      (cut_height_input_prefix rc Delta p rs k [B; D] HR)).
    apply ca_fill with (1 := Hctx). constructor; [|exact Hchildren].
    exact (aligned_inputs_prefix A o Gamma Delta Xi [B; D] Hi).
Qed.

Lemma aligned_cut_left_or_input : forall A lc Gamma o ls B D h j k R C,
  In (Or B D) Gamma -> AlignedCutBelow A (S (Nat.max h j) + k) ->
  provable_height h (fill lc (Node (B :: Gamma) o ls)) ->
  provable_height j (fill lc (Node (D :: Gamma) o ls)) ->
  provable_height k R -> cut_alignment A (fill lc (Node Gamma o ls)) R C ->
  provable C.
Proof.
  intros A lc Gamma o ls B D h j k R C HB IH Hp Hq HR HA.
  pose proof (ca_full _ _ _ _ HA (provable_height_full _ _ HR)) as HF.
  destruct (ca_focus_left A lc _ R C HA)
    as [rc [cc [r [c [-> [-> [Hctx Hfocus]]]]]]].
  inversion Hfocus as [G Delta Xi oo p ts rs cs Hi Hchildren]; subst.
  apply (cut_provable_or_member cc Xi p cs B D).
  - apply (proj1 (proj1 Hi (Or B D))), HB.
  - exact HF.
  - apply (IH h k ltac:(lia) _ _ _ Hp
      (cut_height_input_prefix rc Delta p rs k [B] HR)).
    apply ca_fill with (1 := Hctx). constructor; [|exact Hchildren].
    exact (aligned_inputs_prefix A o Gamma Delta Xi [B] Hi).
  - apply (IH j k ltac:(lia) _ _ _ Hq
      (cut_height_input_prefix rc Delta p rs k [D] HR)).
    apply ca_fill with (1 := Hctx). constructor; [|exact Hchildren].
    exact (aligned_inputs_prefix A o Gamma Delta Xi [D] Hi).
Qed.

Lemma ca_imp_premise_display : forall A B lc rc cc Gamma Delta Xi o ls rs cs,
  cut_alignment_context A lc rc cc -> aligned_inputs A o Gamma Delta Xi ->
  cut_alignment_list A ls rs cs ->
  display (cut_left B lc Gamma ls) (cut_left B cc Xi cs).
Proof.
  intros A B lc rc cc Gamma Delta Xi o ls rs cs Hctx Hi Hchildren.
  unfold cut_left. eapply display_trans.
  - exact (ca_context_erase_left A lc rc cc Hctx _).
  - apply display_inside. eapply display_trans; [apply display_inputs; exact (proj1 Hi) |].
    apply ca_node_childwise. exact (cut_alignment_list_forget_cut A ls rs cs Hchildren).
Qed.

Lemma aligned_cut_left_imp_input : forall A lc Gamma o ls B D h j k R C,
  In (Imp B D) Gamma -> AlignedCutBelow A (S (Nat.max h j) + k) ->
  provable_height h (cut_left B lc Gamma ls) ->
  provable_height j (fill lc (Node (D :: Gamma) o ls)) ->
  provable_height k R -> cut_alignment A (fill lc (Node Gamma o ls)) R C ->
  provable C.
Proof.
  intros A lc Gamma o ls B D h j k R C HB IH Hp Hq HR HA.
  pose proof (ca_full _ _ _ _ HA (provable_height_full _ _ HR)) as HF.
  destruct (ca_focus_left A lc _ R C HA)
    as [rc [cc [r [c [-> [-> [Hctx Hfocus]]]]]]].
  inversion Hfocus as [G Delta Xi oo p ts rs cs Hi Hchildren]; subst.
  apply (cut_provable_imp_member cc Xi p cs B D).
  - apply (proj1 (proj1 Hi (Imp B D))), HB.
  - exact HF.
  - eapply provable_height_provable, provable_height_display; [|exact Hp].
    exact (ca_imp_premise_display A B lc rc cc Gamma Delta Xi o ls rs cs Hctx Hi Hchildren).
  - apply (IH j k ltac:(lia) _ _ _ Hq
      (cut_height_input_prefix rc Delta p rs k [D] HR)).
    apply ca_fill with (1 := Hctx). constructor; [|exact Hchildren].
    exact (aligned_inputs_prefix A o Gamma Delta Xi [D] Hi).
Qed.

Lemma ca_input_leaf : forall A Gamma,
  cut_alignment A (input_leaf Gamma) (input_leaf Gamma) (input_leaf Gamma).
Proof.
  intros A Gamma. constructor; [|constructor]. split.
  - intro B. reflexivity.
  - left. split; [reflexivity |intro B; reflexivity].
Qed.

Lemma aligned_cut_left_diamond_input : forall A lc Gamma o ls B h k R C,
  In (Diamond B) Gamma -> AlignedCutBelow A (S h + k) ->
  provable_height h (fill lc (Node Gamma o (input_leaf [B] :: ls))) ->
  provable_height k R -> cut_alignment A (fill lc (Node Gamma o ls)) R C ->
  provable C.
Proof.
  intros A lc Gamma o ls B h k R C HB IH Hp HR HA.
  pose proof (ca_full _ _ _ _ HA (provable_height_full _ _ HR)) as HF.
  destruct (ca_focus_left A lc _ R C HA)
    as [rc [cc [r [c [-> [-> [Hctx Hfocus]]]]]]].
  inversion Hfocus as [G Delta Xi oo p ts rs cs Hi Hchildren]; subst.
  apply (cut_provable_diamond_member cc Xi p cs B).
  - apply (proj1 (proj1 Hi (Diamond B))), HB.
  - exact HF.
  - apply (IH h k ltac:(lia) _ _ _ Hp
      (cut_height_child_prefix rc Delta p rs k (input_leaf [B]) eq_refl HR)).
    apply ca_fill with (1 := Hctx). constructor; [exact Hi |].
    constructor; [apply ca_input_leaf |exact Hchildren].
Qed.

Lemma aligned_cut_left_prop_box : forall A outer path t B h k R C,
  reflexive_context path -> root_has (Box B) (fill path t) ->
  AlignedCutBelow A (S h + k) ->
  provable_height h (fill outer (fill path (add_input B t))) ->
  provable_height k R -> cut_alignment A (fill outer (fill path t)) R C ->
  provable C.
Proof.
  intros A outer path t B h k R C Hpath HB IH Hp HR HA.
  pose proof (ca_full _ _ _ _ HA (provable_height_full _ _ HR)) as HF.
  destruct (ca_focus_left A outer _ R C HA)
    as [ro [co [r [c [-> [-> [Houter Hfocus]]]]]]].
  pose proof (ca_root_has_left A _ _ _ (Box B) Hfocus HB) as HBtarget.
  destruct (ca_focus_left A path t r c Hfocus)
    as [rp [cp [r' [c' [-> [-> [Hinner Hleaf]]]]]]].
  destruct t as [Gamma o ls].
  inversion Hleaf as [G Delta Xi oo p ts rs cs Hi Hchildren]; subst.
  eapply provable_unary with (r := PropBox).
  - apply r_prop_box; [exact (proj2 (ca_context_strict A path rp cp Hinner Hpath)) |exact HBtarget].
  - exact HF.
  - assert (HR' : provable_height k (fill ro (fill rp (Node (B :: Delta) p rs)))).
    { rewrite <- fill_compose in HR |- *. exact
        (cut_height_input_prefix (compose ro rp) Delta p rs k [B] HR). }
    apply (IH h k ltac:(lia) _ _ _ Hp HR').
    apply ca_fill with (1 := Houter), ca_fill with (1 := Hinner).
    constructor; [|exact Hchildren].
    exact (aligned_inputs_prefix A o Gamma Delta Xi [B] Hi).
Qed.
