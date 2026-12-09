From Stdlib Require Import Lists.List Sorting.Permutation Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus IS4.Nested.NestedIdentity
  IS4.Nested.NestedStructural IS4.Nested.NestedProofInduction IS4.Nested.NestedOutputViews IS4.Nested.CutReduction IS4.Nested.NestedCutAlignment
  IS4.Nested.NestedAlignedCut IS4.Nested.NestedPrincipalCut IS4.Nested.NestedCutRightInput.
Import ListNotations.

Lemma aligned_principal_focus_displays : forall X lc rc cc Gamma Delta Xi ls rs cs,
  cut_alignment_context X lc rc cc ->
  aligned_inputs X (Some X) Gamma Delta Xi -> cut_alignment_list X ls rs cs ->
  full (fill lc (Node Gamma (Some X) ls)) ->
  display (fill lc (Node Gamma (Some X) ls)) (cut_left X cc Xi cs) /\
  (forall extra q,
    display (fill rc (Node (extra ++ Delta) q rs))
      (fill cc (Node (extra ++ X :: Xi) q cs))).
Proof.
  intros X lc rc cc Gamma Delta Xi ls rs cs Hctx Hi Hchildren HF.
  destruct (full_output_parts _ _ _ _ HF) as [Hlc Hls].
  destruct (ca_list_free X ls rs cs Hchildren Hls) as [Hleft Hright].
  destruct Hi as [Hi [[E _] |[_ Hi']]]; [discriminate |]. split.
  - unfold cut_left. eapply display_trans.
    + exact (proj1 (ca_context_free X lc rc cc Hctx Hlc _)).
    + apply display_inside. eapply display_trans; [apply display_inputs; exact Hi |].
      now apply ca_node_childwise.
  - intros extra q. eapply display_trans.
    + exact (proj2 (ca_context_free X lc rc cc Hctx Hlc _)).
    + apply display_inside. eapply display_trans with (t := Node (extra ++ X :: Xi) q rs).
      * apply display_inputs. intro Y. rewrite !in_app_iff, (Hi' Y). reflexivity.
      * now apply ca_node_childwise.
Qed.

Lemma aligned_principal_erased_right_display : forall X lc rc cc Gamma Delta Xi ls rs cs B,
  cut_alignment_context X lc rc cc ->
  aligned_inputs X (Some X) Gamma Delta Xi -> cut_alignment_list X ls rs cs ->
  full (fill lc (Node Gamma (Some X) ls)) ->
  display (cut_left B rc Delta rs) (cut_left B cc (X :: Xi) cs).
Proof.
  intros X lc rc cc Gamma Delta Xi ls rs cs B Hctx Hi Hchildren HF.
  pose proof (aligned_principal_focus_displays X lc (erase_context rc) (erase_context cc)
    Gamma Delta Xi ls (map erase rs) (map erase cs)
    (ca_context_erase_right X lc rc cc Hctx) Hi
    (ca_list_erase_right X ls rs cs Hchildren) HF) as HD.
  exact (proj2 HD [] (Some B)).
Qed.

Lemma aligned_principal_left_view_replace : forall X B c Gamma ts L h,
  display L (cut_left X c Gamma ts) -> provable_height h (output_replace B L) ->
  provable_height h (cut_left B c Gamma ts).
Proof.
  intros X B c Gamma ts L h HD Hp.
  pose proof (provable_height_display h _ _ (output_replace_display B _ _ HD) Hp) as H.
  unfold cut_left in H |- *. rewrite output_replace_focus in H; [exact H |apply cut_left_full].
Qed.

Lemma aligned_principal_left_view_imp : forall X B D c Gamma ts L h,
  display L (cut_left X c Gamma ts) -> provable_height h (output_imp B D L) ->
  provable_height h (cut_left D c (B :: Gamma) ts).
Proof.
  intros X B D c Gamma ts L h HD Hp.
  pose proof (provable_height_display h _ _ (output_imp_display B D _ _ HD) Hp) as H.
  unfold cut_left in H |- *. rewrite output_imp_focus in H; [exact H |apply cut_left_full].
Qed.

Theorem aligned_principal_and : forall B D lc rc cc Gamma Delta Xi p ls rs cs h hb hd k,
  cut_alignment_context (And B D) lc rc cc ->
  aligned_inputs (And B D) (Some (And B D)) Gamma Delta Xi ->
  cut_alignment_list (And B D) ls rs cs ->
  SmallerFormulaCuts (And B D) -> AlignedCutBelow (And B D) (h + S k) ->
  provable_height h (fill lc (Node Gamma (Some (And B D)) ls)) ->
  provable_height hb (output_replace B (fill lc (Node Gamma (Some (And B D)) ls))) ->
  provable_height hd (output_replace D (fill lc (Node Gamma (Some (And B D)) ls))) ->
  provable_height k (fill rc (Node (B :: D :: Delta) p rs)) ->
  provable (fill cc (Node Xi p cs)).
Proof.
  intros B D lc rc cc Gamma Delta Xi p ls rs cs h hb hd k Hctx Hi Hchildren HS IH HL HB HD HR.
  destruct (aligned_principal_focus_displays (And B D) lc rc cc Gamma Delta Xi ls rs cs
    Hctx Hi Hchildren (provable_height_full _ _ HL)) as [HDleft HDright].
  eapply (cut_retained_principal_and B D h hb hd k).
  - apply HS. simpl. lia.
  - apply HS. simpl. lia.
  - exact IH.
  - exact (provable_height_display h _ _ HDleft HL).
  - exact (aligned_principal_left_view_replace _ _ _ _ _ _ _ HDleft HB).
  - exact (aligned_principal_left_view_replace _ _ _ _ _ _ _ HDleft HD).
  - exact (provable_height_display k _ _ (HDright [B; D] p) HR).
Qed.

Theorem aligned_principal_or_left : forall B D lc rc cc Gamma Delta Xi p ls rs cs h hb k j,
  cut_alignment_context (Or B D) lc rc cc ->
  aligned_inputs (Or B D) (Some (Or B D)) Gamma Delta Xi ->
  cut_alignment_list (Or B D) ls rs cs ->
  SmallerFormulaCuts (Or B D) -> AlignedCutBelow (Or B D) (h + S (Nat.max k j)) ->
  provable_height h (fill lc (Node Gamma (Some (Or B D)) ls)) ->
  provable_height hb (output_replace B (fill lc (Node Gamma (Some (Or B D)) ls))) ->
  provable_height k (fill rc (Node (B :: Delta) p rs)) ->
  provable (fill cc (Node Xi p cs)).
Proof.
  intros B D lc rc cc Gamma Delta Xi p ls rs cs h hb k j Hctx Hi Hchildren HS IH HL HB HR.
  destruct (aligned_principal_focus_displays (Or B D) lc rc cc Gamma Delta Xi ls rs cs
    Hctx Hi Hchildren (provable_height_full _ _ HL)) as [HDleft HDright].
  eapply (cut_retained_principal_or_left B D h hb k).
  - apply HS. simpl. lia.
  - intros i l Hlt. apply IH. lia.
  - exact (provable_height_display h _ _ HDleft HL).
  - exact (aligned_principal_left_view_replace _ _ _ _ _ _ _ HDleft HB).
  - exact (provable_height_display k _ _ (HDright [B] p) HR).
Qed.

Theorem aligned_principal_or_right : forall B D lc rc cc Gamma Delta Xi p ls rs cs h hd k j,
  cut_alignment_context (Or B D) lc rc cc ->
  aligned_inputs (Or B D) (Some (Or B D)) Gamma Delta Xi ->
  cut_alignment_list (Or B D) ls rs cs ->
  SmallerFormulaCuts (Or B D) -> AlignedCutBelow (Or B D) (h + S (Nat.max k j)) ->
  provable_height h (fill lc (Node Gamma (Some (Or B D)) ls)) ->
  provable_height hd (output_replace D (fill lc (Node Gamma (Some (Or B D)) ls))) ->
  provable_height j (fill rc (Node (D :: Delta) p rs)) ->
  provable (fill cc (Node Xi p cs)).
Proof.
  intros B D lc rc cc Gamma Delta Xi p ls rs cs h hd k j Hctx Hi Hchildren HS IH HL HD HR.
  destruct (aligned_principal_focus_displays (Or B D) lc rc cc Gamma Delta Xi ls rs cs
    Hctx Hi Hchildren (provable_height_full _ _ HL)) as [HDleft HDright].
  eapply (cut_retained_principal_or_right B D h hd j).
  - apply HS. simpl. lia.
  - intros i l Hlt. apply IH. lia.
  - exact (provable_height_display h _ _ HDleft HL).
  - exact (aligned_principal_left_view_replace _ _ _ _ _ _ _ HDleft HD).
  - exact (provable_height_display j _ _ (HDright [D] p) HR).
Qed.

Theorem aligned_principal_imp : forall B D lc rc cc Gamma Delta Xi p ls rs cs h hbd k j,
  cut_alignment_context (Imp B D) lc rc cc ->
  aligned_inputs (Imp B D) (Some (Imp B D)) Gamma Delta Xi ->
  cut_alignment_list (Imp B D) ls rs cs ->
  SmallerFormulaCuts (Imp B D) -> AlignedCutBelow (Imp B D) (h + S (Nat.max k j)) ->
  provable_height h (fill lc (Node Gamma (Some (Imp B D)) ls)) ->
  provable_height hbd (output_imp B D (fill lc (Node Gamma (Some (Imp B D)) ls))) ->
  provable_height k (cut_left B rc Delta rs) ->
  provable_height j (fill rc (Node (D :: Delta) p rs)) ->
  provable (fill cc (Node Xi p cs)).
Proof.
  intros B D lc rc cc Gamma Delta Xi p ls rs cs h hbd k j Hctx Hi Hchildren HS IH HL HBD HR HD.
  destruct (aligned_principal_focus_displays (Imp B D) lc rc cc Gamma Delta Xi ls rs cs
    Hctx Hi Hchildren (provable_height_full _ _ HL)) as [HDleft HDright].
  eapply (cut_retained_principal_imp B D h hbd k j).
  - apply HS. simpl. lia.
  - apply HS. simpl. lia.
  - exact IH.
  - exact (provable_height_display h _ _ HDleft HL).
  - exact (aligned_principal_left_view_imp _ _ _ _ _ _ _ _ HDleft HBD).
  - eapply provable_height_display; [|exact HR].
    exact (aligned_principal_erased_right_display (Imp B D) lc rc cc Gamma Delta Xi ls rs cs B
      Hctx Hi Hchildren (provable_height_full _ _ HL)).
  - exact (provable_height_display j _ _ (HDright [D] p) HD).
Qed.
