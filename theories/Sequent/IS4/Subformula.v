From Stdlib Require Import Lists.List Sorting.Permutation Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus.
Import ListNotations.

(** All input and output occurrences, including those in modal children.
    Repetitions are harmless: membership, rather than list equality, is used. *)
Fixpoint tree_formulas (t : tree) : list formula :=
  match t with Node Gamma o ts =>
    Gamma ++ (match o with None => [] | Some A => [A] end) ++
    flat_map tree_formulas ts
  end.

Definition tree_within (Phi : list formula) (t : tree) : Prop :=
  Forall (fun A => In A Phi) (tree_formulas t).

Lemma within_flat_map : forall Phi ts,
  Forall (fun A => In A Phi) (flat_map tree_formulas ts) <->
  Forall (tree_within Phi) ts.
Proof.
  intros Phi ts. induction ts; simpl; [split; constructor|].
  rewrite Forall_app, Forall_cons_iff, <- IHts. reflexivity.
Qed.

Lemma tree_within_node : forall Phi G o ts,
  tree_within Phi (Node G o ts) <->
  Forall (fun A => In A Phi) G /\
  (match o with None => True | Some A => In A Phi end) /\
  Forall (tree_within Phi) ts.
Proof.
  intros Phi G o ts. unfold tree_within at 1. simpl.
  rewrite !Forall_app, within_flat_map. destruct o; simpl;
    rewrite ?Forall_cons_iff; intuition.
Qed.

Fixpoint context_within (Phi : list formula) (c : context) {struct c} : Prop :=
  match c with
  | Hole => True
  | Under Gamma o before c after =>
    Forall (fun A => In A Phi) Gamma /\
    (match o with None => True | Some A => In A Phi end) /\
    Forall (tree_within Phi) before /\ context_within Phi c /\
    Forall (tree_within Phi) after
  end.

Lemma tree_within_fill : forall Phi c t,
  tree_within Phi (fill c t) <-> context_within Phi c /\ tree_within Phi t.
Proof.
  intros Phi c. induction c; intro t; cbn [fill context_within]; [tauto|].
  rewrite tree_within_node, Forall_app, Forall_cons_iff, IHc. tauto.
Qed.

Lemma tree_within_display : forall s t, display s t ->
  forall Phi, tree_within Phi s <-> tree_within Phi t.
Proof.
  intros s t H. induction H; intro Phi.
  - reflexivity.
  - symmetry. apply IHdisplay.
  - transitivity (tree_within Phi t); auto.
  - rewrite !tree_within_node. assert (Forall (fun A => In A Phi) Gamma <->
      Forall (fun A => In A Phi) Delta).
    { rewrite !Forall_forall. unfold same_inputs in H. firstorder. }
    tauto.
  - rewrite !tree_within_node.
    assert (Forall (tree_within Phi) ts <-> Forall (tree_within Phi) us).
    { split; intro HF.
      - eapply Permutation_Forall; [exact H|exact HF].
      - eapply Permutation_Forall; [apply Permutation_sym; exact H|exact HF]. }
    tauto.
  - rewrite !tree_within_fill, IHdisplay. reflexivity.
Qed.

Lemma tree_within_erase : forall Phi t,
  tree_within Phi t -> tree_within Phi (erase t).
Proof.
  intros Phi. fix IH 1. intros [Gamma o ts] HW.
  apply tree_within_node in HW. destruct HW as [HG [HO HT]].
  cbn [erase]. apply tree_within_node. repeat split; auto.
  clear HG HO. induction ts as [|t ts IHts]; simpl; [constructor|].
  inversion HT; subst. constructor; [now apply IH|now apply IHts].
Qed.

Lemma context_within_erase : forall Phi c,
  context_within Phi c -> context_within Phi (erase_context c).
Proof.
  intros Phi c. induction c; cbn [context_within erase_context]; [tauto|].
  intros [HG [HO [HB [HC HA]]]]. repeat split; auto.
  - apply Forall_map. eapply Forall_impl; [|exact HB].
    intros t Ht. now apply tree_within_erase.
  - apply Forall_map. eapply Forall_impl; [|exact HA].
    intros t Ht. now apply tree_within_erase.
Qed.

Lemma tree_within_put_output : forall Phi t A,
  tree_within Phi t -> In A Phi -> tree_within Phi (put_output A t).
Proof.
  intros Phi [G o ts] A HW HA. apply tree_within_node in HW.
  cbn [put_output]. apply tree_within_node. tauto.
Qed.

Lemma tree_within_add_input : forall Phi t A,
  tree_within Phi t -> In A Phi -> tree_within Phi (add_input A t).
Proof.
  intros Phi [G o ts] A HW HA. apply tree_within_node in HW.
  cbn [add_input]. apply tree_within_node. rewrite Forall_cons_iff. tauto.
Qed.

Lemma tree_within_root_has : forall Phi t A,
  tree_within Phi t -> root_has A t -> In A Phi.
Proof.
  intros Phi [G o ts] A HW HA. apply tree_within_node in HW.
  destruct HW as [HG _]. now apply (proj1 (Forall_forall _ _) HG).
Qed.

Lemma tree_within_output_free : forall Phi t A,
  output_free t -> tree_within Phi (put_output A t) -> tree_within Phi t.
Proof.
  intros Phi [G o ts] A HF HW. apply tree_within_node in HW.
  apply tree_within_node. destruct o; simpl in *.
  - unfold output_free in HF. simpl in HF. discriminate.
  - tauto.
Qed.

Lemma tree_within_output_member : forall Phi t A,
  tree_within Phi (put_output A t) -> In A Phi.
Proof.
  intros Phi [G o ts] A HW. apply tree_within_node in HW. tauto.
Qed.

(** Immediate components of a principal formula stay in a closed vocabulary. *)
Lemma closed_and : forall Phi A B, subformula_closed Phi ->
  In (And A B) Phi -> In A Phi /\ In B Phi.
Proof.
  intros Phi A B HC H. split; eapply HC; [exact H| |exact H|];
    unfold subformula; simpl; right; apply in_app_iff;
    [left|right]; apply subformula_refl.
Qed.
Lemma closed_or : forall Phi A B, subformula_closed Phi ->
  In (Or A B) Phi -> In A Phi /\ In B Phi.
Proof.
  intros Phi A B HC H. split; eapply HC; [exact H| |exact H|];
    unfold subformula; simpl; right; apply in_app_iff;
    [left|right]; apply subformula_refl.
Qed.
Lemma closed_imp : forall Phi A B, subformula_closed Phi ->
  In (Imp A B) Phi -> In A Phi /\ In B Phi.
Proof.
  intros Phi A B HC H. split; eapply HC; [exact H| |exact H|];
    unfold subformula; simpl; right; apply in_app_iff;
    [left|right]; apply subformula_refl.
Qed.
Lemma closed_box : forall Phi A, subformula_closed Phi ->
  In (Box A) Phi -> In A Phi.
Proof.
  intros Phi A HC H. eapply HC; [exact H|].
  unfold subformula; simpl; right; apply subformula_refl.
Qed.
Lemma closed_diamond : forall Phi A, subformula_closed Phi ->
  In (Diamond A) Phi -> In A Phi.
Proof.
  intros Phi A HC H. eapply HC; [exact H|].
  unfold subformula; simpl; right; apply subformula_refl.
Qed.

Theorem raw_rule_subformula : forall r C Ps,
  raw_rule r C Ps -> forall Phi, subformula_closed Phi ->
  tree_within Phi C -> Forall (tree_within Phi) Ps.
Proof.
  intros r C Ps HR Phi HC HW. destruct HR.
  - constructor.
  - constructor.
  - apply tree_within_fill in HW. destruct HW as [Hc HW].
    apply tree_within_node in HW. destruct HW as [HG [Ho Hts]].
    inversion HG; subst. destruct (closed_and Phi A B HC H1) as [HA HB].
    constructor; [apply tree_within_fill; rewrite tree_within_node; simpl; repeat split; auto|constructor].
  - apply tree_within_fill in HW. destruct HW as [Hc HW].
    apply tree_within_node in HW. destruct HW as [HG [Ho Hts]].
    destruct (closed_and Phi A B HC Ho) as [HA HB].
    repeat constructor; apply tree_within_fill; rewrite tree_within_node; simpl; auto.
  - apply tree_within_fill in HW. destruct HW as [Hc HW].
    apply tree_within_node in HW. destruct HW as [HG [Ho Hts]].
    inversion HG; subst. destruct (closed_or Phi A B HC H1) as [HA HB].
    repeat constructor; apply tree_within_fill; rewrite tree_within_node; simpl; repeat split; auto.
  - apply tree_within_fill in HW. destruct HW as [Hc HW].
    apply tree_within_node in HW. destruct HW as [HG [Ho Hts]].
    destruct (closed_or Phi A B HC Ho) as [HA HB].
    constructor; [apply tree_within_fill; rewrite tree_within_node; simpl; auto|constructor].
  - apply tree_within_fill in HW. destruct HW as [Hc HW].
    apply tree_within_node in HW. destruct HW as [HG [Ho Hts]].
    destruct (closed_or Phi A B HC Ho) as [HA HB].
    constructor; [apply tree_within_fill; rewrite tree_within_node; simpl; auto|constructor].
  - apply tree_within_fill in HW. destruct HW as [Hc HW].
    apply tree_within_node in HW. destruct HW as [HG [Ho Hts]].
    destruct (closed_imp Phi A B HC Ho) as [HA HB].
    constructor; [apply tree_within_fill; rewrite tree_within_node; simpl; repeat split; auto|constructor].
  - apply tree_within_fill in HW. destruct HW as [Hc HW].
    apply tree_within_node in HW. destruct HW as [HG [Ho Hts]].
    inversion HG; subst. destruct (closed_imp Phi A B HC H1) as [HA HB].
    constructor.
    + apply tree_within_fill. split; [now apply context_within_erase|].
      apply tree_within_node. repeat split; auto. apply Forall_map, Forall_forall.
      intros t Ht. apply tree_within_erase. now apply (proj1 (Forall_forall _ _) Hts).
    + constructor; [apply tree_within_fill; rewrite tree_within_node; simpl; repeat split; auto|constructor].
  - apply tree_within_fill in HW. destruct HW as [Hc HW].
    apply tree_within_node in HW. destruct HW as [HG [Ho Hts]].
    inversion HG; subst. pose proof (closed_diamond Phi A HC H1) as HA.
    constructor; [apply tree_within_fill; rewrite tree_within_node; simpl; repeat split; auto|constructor].
    constructor; [unfold tree_within, input_leaf; simpl; auto|exact Hts].
  - apply tree_within_fill in HW. destruct HW as [Hc HW].
    apply tree_within_node in HW. destruct HW as [HG [Ho Hts]].
    pose proof (closed_box Phi A HC Ho) as HA.
    constructor; [apply tree_within_fill; rewrite tree_within_node; simpl; repeat split; auto|constructor].
    constructor; [unfold tree_within, formula_sequent; simpl; auto|exact Hts].
  - apply tree_within_fill in HW. destruct HW as [Houter HW].
    pose proof (tree_within_output_member _ _ _ HW) as HDA.
    assert (HF : output_free (fill path t)).
    { unfold output_free in *. rewrite outputs_fill in H0.
      lia. }
    apply (tree_within_output_free _ _ _ HF) in HW.
    apply tree_within_fill in HW. destruct HW as [Hpath Ht].
    constructor; [|constructor]. apply tree_within_fill. split; [exact Houter|].
    apply tree_within_fill. split; [exact Hpath|].
    apply tree_within_put_output; [exact Ht|]. eapply closed_diamond; eassumption.
  - apply tree_within_fill in HW. destruct HW as [Houter HW].
    pose proof (tree_within_root_has _ _ _ HW H0) as HBA.
    apply tree_within_fill in HW. destruct HW as [Hpath Ht].
    constructor; [|constructor]. apply tree_within_fill. split; [exact Houter|].
    apply tree_within_fill. split; [exact Hpath|].
    apply tree_within_add_input; [exact Ht|]. eapply closed_box; eassumption.
Qed.

(** Display equivalence may duplicate inputs, but cannot introduce a new
    formula. The result therefore covers every set-based side-context choice. *)
Theorem rule_subformula : forall r C Ps,
  rule r C Ps -> forall Phi, subformula_closed Phi ->
  tree_within Phi C -> Forall (tree_within Phi) Ps.
Proof.
  intros r C Ps HR Phi HC HW.
  destruct HR as [r C Ps C0 Ps0 Hraw HD HP HF HPF].
  apply (proj2 (tree_within_display _ _ HD Phi)) in HW.
  pose proof (raw_rule_subformula _ _ _ Hraw Phi HC HW) as HPS.
  clear Hraw HD HW HF HPF. induction HP; [constructor|].
  inversion HPS; subst. constructor.
  - apply (proj1 (tree_within_display _ _ H Phi)). assumption.
  - apply IHHP. assumption.
Qed.

(** A computable traversal of a proof certificate, including its conclusion
    and every premise occurrence. Binary branches retain their multiplicity. *)
Fixpoint derivation_sequents {C h} (d : derivation C h) : list tree :=
  match d with
  | d_initial _ C _ => [C]
  | d_unary _ C _ _ _ p => C :: derivation_sequents p
  | d_binary _ C _ _ _ _ _ p q =>
      C :: (derivation_sequents p ++ derivation_sequents q)
  end.

Theorem derivation_within : forall C h (d : derivation C h) Phi,
  subformula_closed Phi -> tree_within Phi C ->
  Forall (tree_within Phi) (derivation_sequents d).
Proof.
  intros C h d. induction d; intros Phi HC HW; simpl.
  - constructor; [exact HW|constructor].
  - constructor; [exact HW|]. apply IHd; [exact HC|].
    pose proof (rule_subformula _ _ _ r0 Phi HC HW) as HP.
    inversion HP. assumption.
  - constructor; [exact HW|]. apply Forall_app.
    pose proof (rule_subformula _ _ _ r0 Phi HC HW) as HP.
    inversion HP; subst. match goal with
    | HT : Forall _ [_] |- _ => inversion HT; subst
    end. split; [apply IHd1|apply IHd2]; assumption.
Qed.

(** Computable finite vocabulary for an arbitrary nested conclusion. *)
Definition sequent_vocabulary (C : tree) : list formula :=
  nodup formula_eq_dec (flat_map subformulas (tree_formulas C)).

Lemma sequent_vocabulary_spec : forall C B,
  In B (sequent_vocabulary C) <->
  exists A, In A (tree_formulas C) /\ subformula B A.
Proof.
  intros C B. unfold sequent_vocabulary. rewrite nodup_In, in_flat_map.
  reflexivity.
Qed.

Lemma sequent_vocabulary_nodup : forall C, NoDup (sequent_vocabulary C).
Proof. intro C. apply NoDup_nodup. Qed.

Lemma sequent_vocabulary_closed : forall C, subformula_closed (sequent_vocabulary C).
Proof.
  intros C A B HA HB. apply sequent_vocabulary_spec in HA.
  destruct HA as [D [HD HA]]. apply sequent_vocabulary_spec.
  exists D. split; [exact HD|]. eapply subformula_trans; eassumption.
Qed.

Lemma tree_within_sequent_vocabulary : forall C, tree_within (sequent_vocabulary C) C.
Proof.
  intro C. apply Forall_forall. intros A HA. apply sequent_vocabulary_spec.
  exists A. split; [exact HA|apply subformula_refl].
Qed.

Lemma tree_within_formula_sequent : forall Phi A,
  tree_within Phi (formula_sequent A) <-> In A Phi.
Proof.
  intros Phi A. unfold tree_within, formula_sequent; simpl.
  rewrite Forall_cons_iff. intuition.
Qed.

(** The subformula property for every occurrence in every original
    cut-free derivation, not merely existence of a normal proof. *)
Theorem derivation_subformula : forall C h (d : derivation C h) P B,
  In P (derivation_sequents d) -> In B (tree_formulas P) ->
  exists A, In A (tree_formulas C) /\ subformula B A.
Proof.
  intros C h d P B HP HB.
  pose proof (derivation_within C h d (sequent_vocabulary C)
    (sequent_vocabulary_closed C) (tree_within_sequent_vocabulary C)) as HW.
  apply (proj1 (Forall_forall _ _) HW) in HP.
  apply sequent_vocabulary_spec. exact (proj1 (Forall_forall _ _) HP B HB).
Qed.

Corollary formula_derivation_subformula : forall A h
    (d : derivation (formula_sequent A) h) P B,
  In P (derivation_sequents d) -> In B (tree_formulas P) -> subformula B A.
Proof.
  intros A h d P B HP HB.
  destruct (derivation_subformula _ _ d P B HP HB) as [D [HD Hsub]].
  simpl in HD. destruct HD as [<-|[]]. exact Hsub.
Qed.

Corollary formula_derivation_within : forall A h
    (d : derivation (formula_sequent A) h),
  Forall (tree_within (vocabulary A)) (derivation_sequents d).
Proof.
  intros A h d. apply derivation_within; [apply vocabulary_closed|].
  apply tree_within_formula_sequent, vocabulary_contains.
Qed.

(** Restricting search to a closed vocabulary loses no proofs and changes
    neither the calculus nor proof heights. *)
Theorem provable_within_iff : forall Phi C,
  subformula_closed Phi -> tree_within Phi C ->
  (provable C <-> exists h (d : derivation C h),
    Forall (tree_within Phi) (derivation_sequents d)).
Proof.
  intros Phi C HC HW. split.
  - intros [h [d]]. exists h, d. now apply derivation_within.
  - intros [h [d _]]. exists h. now constructor.
Qed.

Definition tree_within_dec (Phi : list formula) (C : tree) :
  {tree_within Phi C} + {~ tree_within Phi C}.
Proof.
  unfold tree_within. apply Forall_dec. intro A. apply in_dec, formula_eq_dec.
Defined.

Print Assumptions raw_rule_subformula.
Print Assumptions rule_subformula.
Print Assumptions derivation_subformula.
Print Assumptions formula_derivation_within.
Print Assumptions provable_within_iff.
