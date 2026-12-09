From Stdlib Require Import Lists.List Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus IS4.Nested.Subformula
  IS4.Kruskal.FiniteKruskalLabels IS4.Decidability.Enumeration.BoundedTrees.
Import ListNotations.

Fixpoint normalized_context (Phi : list formula) (c : context) : context :=
  match c with
  | Hole => Hole
  | Under Gamma o before inner after =>
      Under (normalize_inputs Phi Gamma) o
        (map (normalized_tree Phi) before) (normalized_context Phi inner)
        (map (normalized_tree Phi) after)
  end.

Lemma normalized_context_fill : forall Phi c t,
  normalized_tree Phi (fill c t) =
  fill (normalized_context Phi c) (normalized_tree Phi t).
Proof.
  intros Phi c. induction c; intro t; cbn [fill normalized_context normalized_tree].
  - reflexivity.
  - rewrite map_app. cbn. now rewrite IHc.
Qed.

Lemma normalized_children_erase : forall Phi ts,
  map (normalized_tree Phi) (map erase ts) =
  map erase (map (normalized_tree Phi) ts).
Proof. intros Phi ts. rewrite !map_map. apply map_ext. apply normalized_tree_erase. Qed.

Lemma normalized_context_erase : forall Phi c,
  normalized_context Phi (erase_context c) = erase_context (normalized_context Phi c).
Proof.
  intros Phi c. induction c; cbn [normalized_context erase_context]; [reflexivity|].
  now rewrite !normalized_children_erase, IHc.
Qed.

Lemma normalized_context_strict : forall Phi c,
  strict_context c -> strict_context (normalized_context Phi c).
Proof. intros Phi []; unfold strict_context; simpl; congruence. Qed.

Lemma normalize_inputs_display : forall Phi Gamma,
  Forall (fun A => In A Phi) Gamma ->
  same_inputs Gamma (normalize_inputs Phi Gamma).
Proof.
  intros Phi Gamma H A. rewrite normalize_inputs_member.
  split; [intro HA; split; [now apply (proj1 (Forall_forall _ _) H)|exact HA]|tauto].
Qed.

Lemma normalization_inputs_cons : forall A Gamma Delta,
  same_inputs Gamma Delta -> same_inputs (A :: Gamma) (A :: Delta).
Proof. intros A Gamma Delta H B. specialize (H B). simpl. tauto. Qed.

Lemma normalized_children_display : forall Phi ts,
  Forall (tree_within Phi) ts ->
  Forall2 display ts (map (normalized_tree Phi) ts).
Proof. intros Phi ts H. induction H; constructor; auto using normalized_tree_display. Qed.

Lemma normalization_display_node : forall Phi Gamma Delta o ts,
  same_inputs Gamma Delta -> Forall (tree_within Phi) ts ->
  display (Node Gamma o ts) (Node Delta o (map (normalized_tree Phi) ts)).
Proof.
  intros Phi Gamma Delta o ts HG HT.
  eapply display_trans; [now apply display_inputs|].
  apply display_node_children. now apply normalized_children_display.
Qed.

Lemma normalized_context_display : forall Phi c,
  context_within Phi c -> forall s t, display s t ->
  display (fill c s) (fill (normalized_context Phi c) t).
Proof.
  intros Phi c. induction c as [|Gamma o before c IH after];
    cbn [context_within normalized_context fill]; intros HC s t HD; [exact HD|].
  destruct HC as [HG [HO [HB [HC HA]]]].
  eapply display_trans with
    (t := Node (normalize_inputs Phi Gamma) o (before ++ fill c s :: after)).
  - apply display_inputs. now apply normalize_inputs_display.
  - apply display_node_children. apply Forall2_app.
    + now apply normalized_children_display.
    + constructor; [now apply IH|now apply normalized_children_display].
Qed.

Lemma normalized_tree_put_output : forall Phi A t,
  normalized_tree Phi (put_output A t) = put_output A (normalized_tree Phi t).
Proof. intros Phi A []; reflexivity. Qed.

Lemma normalized_put_output_display : forall Phi A t,
  tree_within Phi t ->
  display (put_output A t) (put_output A (normalized_tree Phi t)).
Proof.
  intros Phi A [Gamma o ts] H. apply tree_within_node in H.
  destruct H as [HG [_ HT]]. cbn [put_output normalized_tree].
  apply normalization_display_node; auto using normalize_inputs_display.
Qed.

Lemma normalized_add_input_display : forall Phi A t,
  tree_within Phi t ->
  display (add_input A t) (add_input A (normalized_tree Phi t)).
Proof.
  intros Phi A [Gamma o ts] H. apply tree_within_node in H.
  destruct H as [HG [_ HT]]. cbn [add_input normalized_tree].
  apply normalization_display_node; [|exact HT].
  apply normalization_inputs_cons. now apply normalize_inputs_display.
Qed.

Lemma normalized_tree_root_has : forall Phi A t,
  tree_within Phi t -> root_has A t -> root_has A (normalized_tree Phi t).
Proof.
  intros Phi A [Gamma o ts] HW HA. apply tree_within_node in HW.
  cbn [root_has normalized_tree] in *. apply normalize_inputs_member.
  split; [now apply (proj1 (Forall_forall _ _) (proj1 HW))|exact HA].
Qed.

Lemma within_put_output_free_source : forall Phi A t,
  output_free t -> tree_within Phi (put_output A t) -> tree_within Phi t.
Proof.
  intros Phi A [Gamma o ts] HF HW. unfold output_free in HF.
  destruct o; cbn in HF; [lia|].
  apply tree_within_node in HW. apply tree_within_node. tauto.
Qed.

Section NormalizedRawRule.
  Variable Phi : list formula.
  Let nc := normalized_context Phi.
  Let nt := normalized_tree Phi.
  Let ng := normalize_inputs Phi.

  (** The source parameters remain explicit. Distinguished principal
      occurrences are reinserted outside the normalized side context. *)
  Inductive normalized_raw_rule : rule_name -> tree -> list tree ->
      tree -> list tree -> Prop :=
  | nr_id : forall c Gamma ts p,
      normalized_raw_rule Id
        (fill c (Node (Atom p :: Gamma) (Some (Atom p)) ts)) []
        (fill (nc c) (Node (Atom p :: ng Gamma) (Some (Atom p)) (map nt ts))) []
  | nr_bot : forall c Gamma o ts,
      normalized_raw_rule BotInput
        (fill c (Node (Bot :: Gamma) o ts)) []
        (fill (nc c) (Node (Bot :: ng Gamma) o (map nt ts))) []
  | nr_and_input : forall c Gamma o ts A B,
      normalized_raw_rule AndInput
        (fill c (Node (And A B :: Gamma) o ts))
        [fill c (Node (A :: B :: Gamma) o ts)]
        (fill (nc c) (Node (And A B :: ng Gamma) o (map nt ts)))
        [fill (nc c) (Node (A :: B :: ng Gamma) o (map nt ts))]
  | nr_and_output : forall c Gamma ts A B,
      normalized_raw_rule AndOutput
        (fill c (Node Gamma (Some (And A B)) ts))
        [fill c (Node Gamma (Some A) ts); fill c (Node Gamma (Some B) ts)]
        (fill (nc c) (Node (ng Gamma) (Some (And A B)) (map nt ts)))
        [fill (nc c) (Node (ng Gamma) (Some A) (map nt ts));
         fill (nc c) (Node (ng Gamma) (Some B) (map nt ts))]
  | nr_or_input : forall c Gamma o ts A B,
      normalized_raw_rule OrInput
        (fill c (Node (Or A B :: Gamma) o ts))
        [fill c (Node (A :: Gamma) o ts); fill c (Node (B :: Gamma) o ts)]
        (fill (nc c) (Node (Or A B :: ng Gamma) o (map nt ts)))
        [fill (nc c) (Node (A :: ng Gamma) o (map nt ts));
         fill (nc c) (Node (B :: ng Gamma) o (map nt ts))]
  | nr_or_output_left : forall c Gamma ts A B,
      normalized_raw_rule OrOutputLeft
        (fill c (Node Gamma (Some (Or A B)) ts))
        [fill c (Node Gamma (Some A) ts)]
        (fill (nc c) (Node (ng Gamma) (Some (Or A B)) (map nt ts)))
        [fill (nc c) (Node (ng Gamma) (Some A) (map nt ts))]
  | nr_or_output_right : forall c Gamma ts A B,
      normalized_raw_rule OrOutputRight
        (fill c (Node Gamma (Some (Or A B)) ts))
        [fill c (Node Gamma (Some B) ts)]
        (fill (nc c) (Node (ng Gamma) (Some (Or A B)) (map nt ts)))
        [fill (nc c) (Node (ng Gamma) (Some B) (map nt ts))]
  | nr_imp_output : forall c Gamma ts A B,
      normalized_raw_rule ImpOutput
        (fill c (Node Gamma (Some (Imp A B)) ts))
        [fill c (Node (A :: Gamma) (Some B) ts)]
        (fill (nc c) (Node (ng Gamma) (Some (Imp A B)) (map nt ts)))
        [fill (nc c) (Node (A :: ng Gamma) (Some B) (map nt ts))]
  | nr_imp_input : forall c Gamma o ts A B,
      normalized_raw_rule ImpInput
        (fill c (Node (Imp A B :: Gamma) o ts))
        [fill (erase_context c) (Node (Imp A B :: Gamma) (Some A) (map erase ts));
         fill c (Node (B :: Gamma) o ts)]
        (fill (nc c) (Node (Imp A B :: ng Gamma) o (map nt ts)))
        [fill (erase_context (nc c))
           (Node (Imp A B :: ng Gamma) (Some A) (map erase (map nt ts)));
         fill (nc c) (Node (B :: ng Gamma) o (map nt ts))]
  | nr_diamond_input : forall c Gamma o ts A,
      normalized_raw_rule DiamondInput
        (fill c (Node (Diamond A :: Gamma) o ts))
        [fill c (Node Gamma o (input_leaf [A] :: ts))]
        (fill (nc c) (Node (Diamond A :: ng Gamma) o (map nt ts)))
        [fill (nc c) (Node (ng Gamma) o (input_leaf [A] :: map nt ts))]
  | nr_box_output : forall c Gamma ts A,
      normalized_raw_rule BoxOutput
        (fill c (Node Gamma (Some (Box A)) ts))
        [fill c (Node Gamma None (formula_sequent A :: ts))]
        (fill (nc c) (Node (ng Gamma) (Some (Box A)) (map nt ts)))
        [fill (nc c) (Node (ng Gamma) None (formula_sequent A :: map nt ts))]
  | nr_prop_diamond : forall outer path t A,
      reflexive_context path -> output_free (fill outer (fill path t)) ->
      normalized_raw_rule PropDiamond
        (fill outer (put_output (Diamond A) (fill path t)))
        [fill outer (fill path (put_output A t))]
        (fill (nc outer) (put_output (Diamond A) (fill (nc path) (nt t))))
        [fill (nc outer) (fill (nc path) (put_output A (nt t)))]
  | nr_prop_box : forall outer path t A,
      reflexive_context path -> root_has (Box A) (fill path t) ->
      normalized_raw_rule PropBox
        (fill outer (fill path t))
        [fill outer (fill path (add_input A t))]
        (fill (nc outer) (fill (nc path) (nt t)))
        [fill (nc outer) (fill (nc path) (add_input A (nt t)))].
End NormalizedRawRule.

Theorem normalized_raw_rule_exists : forall Phi r C Ps,
  raw_rule r C Ps -> exists D Qs, normalized_raw_rule Phi r C Ps D Qs.
Proof.
  intros Phi r C Ps H. destruct H; eexists; eexists;
    eauto using nr_id, nr_bot, nr_and_input, nr_and_output, nr_or_input,
      nr_or_output_left, nr_or_output_right, nr_imp_output, nr_imp_input,
      nr_diamond_input, nr_box_output, nr_prop_diamond, nr_prop_box.
Qed.

Theorem normalized_raw_rule_reconstructed : forall Phi r C Ps D Qs,
  normalized_raw_rule Phi r C Ps D Qs -> tree_within Phi C -> raw_rule r D Qs.
Proof.
  intros Phi r C Ps D Qs H. destruct H; intro HW.
  all: try solve [eauto using r_id, r_bot, r_and_input, r_and_output, r_or_input,
    r_or_output_left, r_or_output_right, r_imp_output, r_imp_input,
    r_diamond_input, r_box_output].
  - apply r_prop_diamond; [apply reflexive_context_all|].
    rewrite <- !normalized_context_fill. unfold output_free.
    now rewrite normalized_tree_outputs.
  - apply r_prop_box; [apply reflexive_context_all|].
    rewrite <- normalized_context_fill. apply normalized_tree_root_has; [|exact H0].
    now apply tree_within_fill in HW as [_ HW].
Qed.

Lemma normalized_erased_children_within : forall Phi ts,
  Forall (tree_within Phi) ts -> Forall (tree_within Phi) (map erase ts).
Proof. intros Phi ts H. induction H; cbn; constructor; auto using tree_within_erase. Qed.

Ltac normalization_local_display_tac :=
  apply normalized_context_display; [assumption|];
  apply normalization_display_node;
    [repeat apply normalization_inputs_cons; apply normalize_inputs_display; assumption|assumption].

Ltac normalization_local_premises_tac :=
  match goal with
  | |- Forall2 display [] [] => constructor
  | |- Forall2 display (_ :: _) (_ :: _) =>
      constructor; [normalization_local_display_tac|normalization_local_premises_tac]
  end.

Theorem normalized_raw_rule_display : forall Phi r C Ps D Qs,
  normalized_raw_rule Phi r C Ps D Qs -> tree_within Phi C ->
  display C D /\ Forall2 display Ps Qs.
Proof.
  intros Phi r C Ps D Qs H. destruct H; intro HW.
  all: try solve [
    apply tree_within_fill in HW as [HC HW];
    apply tree_within_node in HW as [HG [HO HT]];
    repeat match goal with
      | H : Forall _ (_ :: _) |- _ => inversion H; subst; clear H
    end;
    split; [normalization_local_display_tac|normalization_local_premises_tac]].
  - apply tree_within_fill in HW as [HC HW].
    apply tree_within_node in HW as [HG [HO HT]]. inversion HG; subst.
    split; [normalization_local_display_tac|].
    constructor; [|constructor; [normalization_local_display_tac|constructor]].
    rewrite <- normalized_context_erase, <- normalized_children_erase.
    apply normalized_context_display; [now apply context_within_erase|].
    apply normalization_display_node.
    + apply normalization_inputs_cons. now apply normalize_inputs_display.
    + now apply normalized_erased_children_within.
  - apply tree_within_fill in HW as [HC HW].
    apply tree_within_node in HW as [HG [HO HT]]. inversion HG; subst.
    split; [normalization_local_display_tac|].
    constructor; [|constructor]. apply normalized_context_display; [exact HC|].
    eapply display_trans with (t := Node (normalize_inputs Phi Gamma) o (input_leaf [A] :: ts)).
    + apply display_inputs. now apply normalize_inputs_display.
    + apply display_node_children. constructor; [apply display_refl|].
      now apply normalized_children_display.
  - apply tree_within_fill in HW as [HC HW].
    apply tree_within_node in HW as [HG [HO HT]].
    split; [normalization_local_display_tac|].
    constructor; [|constructor]. apply normalized_context_display; [exact HC|].
    eapply display_trans with (t := Node (normalize_inputs Phi Gamma) None (formula_sequent A :: ts)).
    + apply display_inputs. now apply normalize_inputs_display.
    + apply display_node_children. constructor; [apply display_refl|].
      now apply normalized_children_display.
  - apply tree_within_fill in HW as [Houter HW].
    assert (Hpathfree : output_free (fill path t)).
    { unfold output_free in *. rewrite outputs_fill in H0. lia. }
    apply within_put_output_free_source in HW; [|exact Hpathfree].
    pose proof HW as Hpathwhole. apply tree_within_fill in HW as [Hpath Ht].
    split.
    + apply normalized_context_display; [exact Houter|].
      rewrite <- normalized_context_fill. now apply normalized_put_output_display.
    + constructor; [|constructor].
      apply normalized_context_display; [exact Houter|].
      apply normalized_context_display; [exact Hpath|].
      now apply normalized_put_output_display.
  - apply tree_within_fill in HW as [Houter HW].
    apply tree_within_fill in HW as [Hpath Ht]. split.
    + apply normalized_context_display; [exact Houter|].
      apply normalized_context_display; [exact Hpath|]. now apply normalized_tree_display.
    + constructor; [|constructor].
      apply normalized_context_display; [exact Houter|].
      apply normalized_context_display; [exact Hpath|]. now apply normalized_add_input_display.
Qed.

Theorem raw_rule_normalization : forall Phi r C Ps,
  raw_rule r C Ps -> tree_within Phi C ->
  exists D Qs,
    normalized_raw_rule Phi r C Ps D Qs /\ raw_rule r D Qs /\
    display C D /\ Forall2 display Ps Qs.
Proof.
  intros Phi r C Ps HR HW.
  destruct (normalized_raw_rule_exists Phi r C Ps HR) as [D [Qs H]].
  exists D, Qs. split; [exact H|]. split.
  - eapply normalized_raw_rule_reconstructed; eassumption.
  - eapply normalized_raw_rule_display; eassumption.
Qed.

Print Assumptions raw_rule_normalization.
