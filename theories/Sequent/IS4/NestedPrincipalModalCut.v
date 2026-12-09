From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus IS4.Nested.NestedIdentity IS4.Nested.NestedStructural IS4.Nested.NestedWeakening
  IS4.Nested.NestedProofInduction IS4.Nested.CutReduction IS4.Nested.NestedCutAlignment IS4.Nested.NestedAlignedCut
  IS4.Nested.NestedOutputViews IS4.Nested.NestedCutRightOutput IS4.Nested.NestedCutRightInput IS4.Nested.NestedPrincipalCut
  IS4.Nested.NestedAlignedPrincipalCut IS4.Nested.NestedSimulation IS4.Nested.NestedSimulationProof IS4.Nested.NestedShiftGeometry
  IS4.Nested.NestedPrincipalView IS4.Nested.NestedOutputFocus IS4.Nested.NestedBottom.
Import ListNotations.

Lemma modal_ca_add_all : forall A B L R C,
  cut_alignment A L R C ->
  cut_alignment A (add_input B L) (add_input B R) (add_input B C).
Proof.
  intros A B L R C H. inversion H; subst. cbn [add_input].
  constructor; [now apply aligned_inputs_add |assumption].
Qed.

Lemma modal_strict_erase : forall c,
  reflexive_context c -> reflexive_context (erase_context c).
Proof. intros; apply reflexive_context_all. Qed.

Lemma aligned_principal_left_view_box : forall A c Gamma ts L h,
  display L (cut_left (Box A) c Gamma ts) -> provable_height h (output_box A L) ->
  provable_height h
    (fill (erase_context c) (Node Gamma None (formula_sequent A :: map erase ts))).
Proof.
  intros A c Gamma ts L h HD Hp.
  pose proof (provable_height_display h _ _ (output_box_display A _ _ HD) Hp) as H.
  unfold cut_left in H. rewrite output_box_focus in H; [exact H |apply cut_left_full].
Qed.

Theorem aligned_principal_box : forall B lc rc cc Gamma Delta Xi p ls rs cs
    path t h hb k,
  cut_alignment_context (Box B) lc rc cc ->
  aligned_inputs (Box B) (Some (Box B)) Gamma Delta Xi ->
  cut_alignment_list (Box B) ls rs cs ->
  reflexive_context path -> Node Delta p rs = fill path t ->
  SmallerFormulaCuts (Box B) -> AlignedCutBelow (Box B) (h + S k) ->
  provable_height h (fill lc (Node Gamma (Some (Box B)) ls)) ->
  provable_height hb (output_box B (fill lc (Node Gamma (Some (Box B)) ls))) ->
  provable_height k (fill rc (fill path (add_input B t))) ->
  provable (fill cc (Node Xi p cs)).
Proof.
  intros B lc rc cc Gamma Delta Xi p ls rs cs path t h hb k
    Hctx Hi Hchildren Hpath Epath HS IH HL HB HR.
  destruct (aligned_principal_focus_displays (Box B) lc rc cc Gamma Delta Xi ls rs cs
    Hctx Hi Hchildren (provable_height_full _ _ HL)) as [HDleft HDright].
  pose proof (aligned_principal_left_view_box B cc Xi cs _ hb HDleft HB) as HB0.
  assert (Hnode : cut_alignment (Box B) (Node Gamma (Some (Box B)) ls)
      (fill path t) (Node Xi p cs)).
  { rewrite <- Epath. now constructor. }
  destruct (ca_focus_right (Box B) path t _ _ Hnode)
    as [lp [cp [ll [ct [EL [EC [Hpctx Hpoint]]]]]]].
  assert (Hweak : provable_height h (fill lc (fill lp (add_input B ll)))).
  { rewrite <- fill_compose. destruct ll as [Theta q us]. cbn [add_input].
    apply proof_deep_input_prepend. rewrite fill_compose, <- EL. exact HL. }
  assert (PC : provable (fill cc (fill cp (add_input B ct)))).
  { eapply (IH h k ltac:(lia)); [exact Hweak |exact HR |].
    apply (ca_fill (Box B) lc rc cc Hctx), (ca_fill (Box B) lp path cp Hpctx).
    now apply modal_ca_add_all. }
  assert (Eerase : Node Xi None (map erase cs) = fill (erase_context cp) (erase ct)).
  { rewrite <- erase_fill, <- EC. reflexivity. }
  assert (Hcp : reflexive_context (erase_context cp)).
  { apply modal_strict_erase. eapply ca_context_strict_right; eassumption. }
  destruct HB0 as [db].
  pose proof (derivation_output_leaf_shift (erase_context cc) Xi (map erase cs) B
    (erase_context cp) (erase ct) hb Hcp Eerase db) as Hshift.
  rewrite EC. rewrite <- fill_compose. destruct ct as [Theta q us].
  eapply (cut_hypothesis_provable B (HS B ltac:(simpl; lia))).
  - exists hb. unfold cut_left. rewrite erase_compose, fill_compose.
    exact Hshift.
  - cbn [add_input] in PC. now rewrite fill_compose.
Qed.

(** A displayed diamond introduction has a possibly empty witness path in
    the displayed tree. Native simulations transport its premise proof
    while preserving the exact height. *)
Theorem diamond_introduced_normalize : forall B n L,
  DiamondIntroduced B n L -> exists outer path t,
  reflexive_context path /\ output_free (fill outer (fill path t)) /\
  provable_height n (fill outer (fill path (put_output B t))) /\
  L = fill outer (put_output (Diamond B) (fill path t)).
Proof.
  intros B n L [outer [path [t [Hp [Hfree [Hproof HD]]]]]].
  assert (Houterfree : free_context outer).
  { unfold free_context, output_free in *. rewrite outputs_fill in Hfree. lia. }
  assert (Hpathfree : free_context path).
  { unfold free_context, output_free in *. rewrite outputs_fill in Hfree.
    rewrite (outputs_fill path t) in Hfree. lia. }
  assert (Htfree : output_free t).
  { unfold output_free in *. rewrite outputs_fill in Hfree.
    rewrite (outputs_fill path t) in Hfree. lia. }
  assert (HFsource : full (fill outer (put_output (Diamond B) (fill path t)))).
  { apply free_context_full; [exact Houterfree |]. unfold full.
    apply outputs_put_output. now apply free_context_fill. }
  assert (HFL : full L) by (now apply (proj1 (display_full _ _ HD))).
  assert (Hsim : tree_simulation
      (fill outer (put_output (Diamond B) (fill path t))) L).
  { apply (proj2 (simulation_display_source _ _ HD L)). apply shift_simulation_refl. }
  destruct (simulation_focus_repaint outer (put_output (Diamond B) (fill path t)) L Hsim)
    as [d [[Delta q us] [EL [Hs [Hd Hupdate]]]]].
  assert (Eq : q = Some (Diamond B)).
  { destruct (fill path t) as [Gamma o ts]. cbn [put_output] in Hs.
    inversion Hs as [G D oo pp ss vs Hi Ho Hchildren]; subst. now apply Ho. }
  subst q.
  destruct (full_output_parts d Delta (Diamond B) us ltac:(now rewrite <- EL))
    as [Hdfree Hus].
  assert (Hbasefree : output_free (Node Delta None us)).
  { unfold output_free. cbn [outputs output_weight]. exact Hus. }
  assert (Hbase : tree_simulation (fill path t) (Node Delta None us)).
  { destruct (fill path t) as [Gamma o ts] eqn:Ebase.
    assert (Ho : o = None).
    { pose proof (free_context_fill path t Hpathfree Htfree) as Hf.
      rewrite Ebase in Hf. unfold output_free in Hf. cbn [outputs] in Hf.
      destruct o; cbn [output_weight] in Hf; congruence || lia. }
    subst o. cbn [put_output] in Hs.
    eapply simulation_repaint_roots; [exact Hs |discriminate |].
    eapply simulation_output_free_children. rewrite <- Ebase.
    now apply free_context_fill. }
  destruct (simulation_focus_repaint path t (Node Delta None us) Hbase)
    as [e [v [Ev [Htv [He Hinner]]]]].
  assert (Hefree : free_context e).
  { unfold free_context, output_free in *. rewrite Ev, outputs_fill in Hbasefree. lia. }
  assert (Hvfree : output_free v).
  { unfold output_free in *. rewrite Ev, outputs_fill in Hbasefree. lia. }
  assert (Hput : tree_simulation
      (fill (erase_context path) (put_output B t))
      (fill (erase_context e) (put_output B v))).
  { apply Hinner.
    - replace (erase (put_output B v)) with (erase v) by (destruct v; reflexivity).
      apply extension_refl.
    - apply simulation_put_output_roots; assumption. }
  assert (HEnew : erase (Node Delta (Some (Diamond B)) us) =
      erase (fill (erase_context e) (put_output B v))).
  { rewrite erase_fill, erase_context_twice.
    replace (erase (put_output B v)) with (erase v) by (destruct v; reflexivity).
    rewrite <- erase_fill, <- Ev. reflexivity. }
  assert (Htransport : tree_simulation
      (fill outer (fill path (put_output B t))) (fill d (fill e (put_output B v)))).
  { rewrite <- (erase_free_context outer Houterfree), <- (erase_free_context path Hpathfree).
    rewrite <- (erase_free_context d Hdfree), <- (erase_free_context e Hefree).
    apply Hupdate; [now rewrite <- HEnew; apply extension_refl |exact Hput]. }
  exists d, e, v. split; [now apply He |]. split.
  - apply free_context_fill; [exact Hdfree |now apply free_context_fill].
  - split.
    + destruct Hproof as [dp]. eapply derivation_simulation; [exact dp |exact Htransport |].
      apply free_context_full; [exact Hdfree |]. apply free_context_full; [exact Hefree |].
      unfold full. now apply outputs_put_output.
    + rewrite <- Ev. exact EL.
Qed.

Theorem aligned_principal_diamond : forall B lc rc cc Gamma Delta Xi p ls rs cs h hb k,
  cut_alignment_context (Diamond B) lc rc cc ->
  aligned_inputs (Diamond B) (Some (Diamond B)) Gamma Delta Xi ->
  cut_alignment_list (Diamond B) ls rs cs ->
  SmallerFormulaCuts (Diamond B) -> AlignedCutBelow (Diamond B) (h + S k) ->
  provable_height h (fill lc (Node Gamma (Some (Diamond B)) ls)) ->
  DiamondIntroduced B hb (fill lc (Node Gamma (Some (Diamond B)) ls)) ->
  provable_height k (fill rc (Node Delta p (input_leaf [B] :: rs))) ->
  provable (fill cc (Node Xi p cs)).
Proof.
  intros B lc rc cc Gamma Delta Xi p ls rs cs h hb k Hctx Hi Hchildren HS IH HL HB HR.
  pose proof (provable_height_full _ _ HL) as HFL.
  destruct (aligned_principal_focus_displays (Diamond B) lc rc cc Gamma Delta Xi ls rs cs
    Hctx Hi Hchildren HFL) as [HDleft HDright].
  pose proof (provable_height_display h _ _ HDleft HL) as HL0.
  destruct (diamond_introduced_normalize B hb (cut_left (Diamond B) cc Xi cs)
    (diamond_introduced_display B hb _ _ HDleft HB))
    as [outer [path [t [Hpath [Hfree [HB0 Esource]]]]]].
  assert (Hbasefree : output_free (fill path t)).
  { unfold output_free in *. rewrite outputs_fill in Hfree. lia. }
  destruct (fill path t) as [Xi0 q ts] eqn:Ebase.
  assert (Eq : q = None).
  { unfold output_free in Hbasefree. cbn [outputs] in Hbasefree.
    destruct q; cbn [output_weight] in Hbasefree; congruence || lia. }
  subst q. cbn [put_output] in Esource.
  destruct (full_output_focus_unique (erase_context cc) outer Xi Xi0
    (Diamond B) (Diamond B) (map erase cs) ts (cut_left_full (Diamond B) cc Xi cs) Esource)
    as [Eouter [EXi [_ Ets]]]. subst outer Xi0 ts.
  assert (HEbase : erase (fill path t) = erase (Node Xi p cs)).
  { rewrite Ebase. cbn [erase]. now rewrite erase_children_twice. }
  destruct (erase_fill_decompose path t (Node Xi p cs) HEbase)
    as [cp [ct [EC [Ecp Et]]]].
  assert (Hcppath : reflexive_context cp).
  { apply reflexive_context_all. }
  assert (Hpathfree : free_context path).
  { pose proof Hbasefree as Hf. rewrite <- Ebase in Hf.
    unfold free_context, output_free in *. rewrite outputs_fill in Hf. lia. }
  assert (Htfree : output_free t).
  { pose proof Hbasefree as Hf. rewrite <- Ebase in Hf.
    unfold output_free in *. rewrite outputs_fill in Hf. lia. }
  rewrite (erase_free_context path Hpathfree) in Ecp.
  assert (HBcut : provable (cut_left B (compose cc cp)
      (match ct with Node Theta _ _ => Theta end)
      (match ct with Node _ _ us => us end))).
  { exists hb. unfold cut_left. rewrite erase_compose, fill_compose.
    rewrite Ecp in HB0. rewrite <- (erase_free t Htfree), Et in HB0.
    destruct ct; exact HB0. }
  assert (HR0 : provable_height k
      (fill cc (Node (Diamond B :: Xi) p (input_leaf [B] :: cs)))).
  { eapply provable_height_display; [|exact HR].
    destruct (full_output_parts _ _ _ _ HFL) as [Hlc Hls].
    destruct (ca_list_free (Diamond B) ls rs cs Hchildren Hls) as [Hleft Hright].
    eapply display_trans.
    - exact (proj2 (ca_context_free (Diamond B) lc rc cc Hctx Hlc _)).
    - apply display_inside. eapply display_trans.
      + apply display_inputs. destruct Hi as [_ [[E _] |[_ Hi']]]; [discriminate |exact Hi'].
      + apply ca_node_childwise. constructor; [apply display_refl |exact Hright]. }
  assert (HLw : provable_height h (cut_left (Diamond B) cc Xi (input_leaf [B] :: cs))).
  { change (provable_height h
      (fill (erase_context cc) (Node Xi (Some (Diamond B)) (input_leaf [B] :: map erase cs)))).
    apply proof_deep_child_prepend; [reflexivity |exact HL0]. }
  assert (PCchild : provable (fill cc (Node Xi p (input_leaf [B] :: cs)))).
  { destruct HLw as [dw], HR0 as [dr].
    exact (cut_below_at _ _ h k IH ltac:(lia) cc Xi p (input_leaf [B] :: cs) dw dr). }
  assert (PCtarget : provable (fill cc (fill cp (add_input B ct)))).
  { destruct PCchild as [n [dp]]. exists n.
    exact (derivation_input_leaf_shift cc Xi p cs B cp ct n Hcppath EC dp). }
  rewrite EC, <- fill_compose. destruct ct as [Theta q us].
  eapply (cut_hypothesis_provable B (HS B ltac:(simpl; lia))); [exact HBcut |].
  cbn [add_input] in PCtarget. now rewrite fill_compose.
Qed.
