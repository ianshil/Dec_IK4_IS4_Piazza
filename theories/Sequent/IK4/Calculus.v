From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From IK4 Require Import Foundations.Syntax.
From IK4 Require Import Nested.NestedSequents.
Import ListNotations.
Export (notations) Syntax.

Inductive rule_name : Type :=
| Id | BotInput | AndInput | AndOutput | OrInput
| OrOutputLeft | OrOutputRight | ImpInput | ImpOutput
| DiamondInput | BoxOutput | PropDiamond | PropBox.

(** Raw displayed instances of Piazza's Figures 1 and 2. A side context
    [Gamma] may itself contain the principal formula. Thus both consuming
    and retaining instances exist for the SAME set-valued conclusion.

    [rule] below *restricts these templates to full sequents and makes them
    independent of the chosen list presentation. *)
Inductive raw_rule : rule_name -> tree -> list tree -> Prop :=
| r_id : forall c Gamma ts p,
    raw_rule Id (fill c (Node (# p :: Gamma) (Some (# p)) ts)) []
| r_bot : forall c Gamma o ts,
    raw_rule BotInput (fill c (Node (⊥ :: Gamma) o ts)) []
| r_and_input : forall c Gamma o ts A B,
    raw_rule AndInput
      (fill c (Node ((A ∧ B) :: Gamma) o ts))
      [fill c (Node (A :: B :: Gamma) o ts)]
| r_and_output : forall c Gamma ts A B,
    raw_rule AndOutput
      (fill c (Node Gamma (Some (A ∧ B)) ts))
      [fill c (Node Gamma (Some A) ts); fill c (Node Gamma (Some B) ts)]
| r_or_input : forall c Gamma o ts A B,
    raw_rule OrInput
      (fill c (Node ((A ∨ B) :: Gamma) o ts))
      [fill c (Node (A :: Gamma) o ts); fill c (Node (B :: Gamma) o ts)]
| r_or_output_left : forall c Gamma ts A B,
    raw_rule OrOutputLeft
      (fill c (Node Gamma (Some (A ∨ B)) ts))
      [fill c (Node Gamma (Some A) ts)]
| r_or_output_right : forall c Gamma ts A B,
    raw_rule OrOutputRight
      (fill c (Node Gamma (Some (A ∨ B)) ts))
      [fill c (Node Gamma (Some B) ts)]
| r_imp_output : forall c Gamma ts A B,
    raw_rule ImpOutput
      (fill c (Node Gamma (Some (A → B)) ts))
      [fill c (Node (A :: Gamma) (Some B) ts)]
| r_imp_input : forall c Gamma o ts A B,
    raw_rule ImpInput
      (fill c (Node ((A → B) :: Gamma) o ts))
      [fill (erase_context c)
         (Node ((A → B) :: Gamma) (Some A) (map erase ts));
       fill c (Node (B :: Gamma) o ts)]
| r_diamond_input : forall c Gamma o ts A,
    raw_rule DiamondInput
      (fill c (Node ((◊ A) :: Gamma) o ts))
      [fill c (Node Gamma o (input_leaf [A] :: ts))]
| r_box_output : forall c Gamma ts A,
    raw_rule BoxOutput
      (fill c (Node Gamma (Some (□ A)) ts))
      [fill c (Node Gamma None (formula_sequent A :: ts))]
| r_prop_diamond : forall outer path t A,
    strict_context path ->
    output_free (fill outer (fill path t)) ->
    raw_rule PropDiamond
      (fill outer (put_output (◊ A) (fill path t)))
      [fill outer (fill path (put_output A t))]
| r_prop_box : forall outer path t A,
    strict_context path ->
    root_has (□ A) (fill path t) ->
    raw_rule PropBox
      (fill outer (fill path t))
      [fill outer (fill path (add_input A t))].

Lemma full_replace : forall c s t,
  outputs s = outputs t -> full (fill c s) -> full (fill c t).
Proof.
  intros c s t H HC. unfold full in *.
  rewrite (outputs_fill c s) in HC. rewrite (outputs_fill c t). lia.
Qed.

Lemma outputs_erased_children : forall ts,
  fold_right (fun t n => outputs t + n) 0 (map erase ts) = 0.
Proof.
  induction ts; simpl; [reflexivity |].
  rewrite erase_output_free, IHts. reflexivity.
Qed.

Lemma outputs_erased_context : forall c t,
  outputs (fill (erase_context c) t) = outputs t.
Proof.
  intros c t. pose proof (erase_output_free (fill c (input_leaf []))) as H.
  unfold output_free in H. rewrite erase_fill in H. simpl in H.
  rewrite (outputs_fill (erase_context c) t). unfold input_leaf. lia.
Qed.

Theorem raw_rule_full : forall r C Ps,
  raw_rule r C Ps -> full C -> Forall full Ps.
Proof.
  intros r C Ps H HC. destruct H.
  - constructor.
  - constructor.
  - constructor; [eapply full_replace; [| exact HC]; reflexivity | constructor].
  - constructor; [eapply full_replace; [|exact HC]; reflexivity |].
    constructor; [eapply full_replace; [|exact HC]; reflexivity | constructor].
  - constructor; [eapply full_replace; [|exact HC]; reflexivity |].
    constructor; [eapply full_replace; [|exact HC]; reflexivity | constructor].
  - constructor; [eapply full_replace; [| exact HC]; reflexivity | constructor].
  - constructor; [eapply full_replace; [| exact HC]; reflexivity | constructor].
  - constructor; [eapply full_replace; [| exact HC]; reflexivity | constructor].
  - constructor.
    + unfold full. rewrite outputs_erased_context. simpl.
      rewrite outputs_erased_children. reflexivity.
    + constructor; [eapply full_replace; [| exact HC]; reflexivity | constructor].
  - constructor; [eapply full_replace; [| exact HC]; reflexivity | constructor].
  - constructor; [eapply full_replace; [| exact HC]; simpl; lia | constructor].
  - constructor; [|constructor]. unfold full.
    unfold output_free in H0.
    rewrite (outputs_fill outer (fill path t)), (outputs_fill path t) in H0.
    rewrite (outputs_fill outer (fill path (put_output A t))),
      (outputs_fill path (put_output A t)).
    rewrite outputs_put_output; [lia | unfold output_free; lia].
  - constructor; [|constructor].
    eapply full_replace; [|exact HC].
    rewrite (outputs_fill path t), (outputs_fill path (add_input A t)).
    now rewrite outputs_add_input.
Qed.

(** Changes of display are not inferences and have no proof-height cost.
    The [Forall] guards exclude malformed, multiple-output presentations.
    The theorem [raw_rule_full] below shows that the premise guard follows
    already from the conclusion guard and the displayed rule. *)
Inductive rule : rule_name -> tree -> list tree -> Prop :=
| rule_display : forall r C Ps C0 Ps0,
    raw_rule r C0 Ps0 ->
    display C0 C -> Forall2 display Ps0 Ps ->
    full C -> Forall full Ps -> rule r C Ps.

Lemma displays_refl : forall ts, Forall2 display ts ts.
Proof. induction ts; constructor; auto using display_refl. Qed.

Lemma rule_of_raw : forall r C Ps,
  raw_rule r C Ps -> full C -> rule r C Ps.
Proof.
  intros r C Ps H HC. eapply rule_display; eauto using display_refl,
    displays_refl, raw_rule_full.
Qed.

Lemma rule_id_member : forall c Gamma ts p,
  In (# p) Gamma -> full (fill c (Node Gamma (Some (# p)) ts)) ->
  rule Id (fill c (Node Gamma (Some (# p)) ts)) [].
Proof.
  intros c Gamma ts p Hp HC.
  eapply rule_display with
    (C0 := fill c (Node (# p :: Gamma) (Some (# p)) ts)) (Ps0 := []).
  - apply r_id.
  - apply display_inside, display_inputs. intro A. simpl. intuition congruence.
  - constructor.
  - exact HC.
  - constructor.
Qed.

Definition arity (r : rule_name) : nat :=
  match r with
  | Id | BotInput => 0
  | AndOutput | OrInput | ImpInput => 2
  | _ => 1
  end.

Lemma raw_rule_arity : forall r C Ps,
  raw_rule r C Ps -> length Ps = arity r.
Proof. intros r C Ps H. destruct H; reflexivity. Qed.

Lemma displays_length : forall ts us, Forall2 display ts us -> length ts = length us.
Proof. intros ts us H. induction H; simpl; congruence. Qed.

Theorem rule_arity : forall r C Ps, rule r C Ps -> length Ps = arity r.
Proof.
  intros r C Ps H. destruct H.
  pose proof (displays_length _ _ H1). pose proof (raw_rule_arity _ _ _ H). lia.
Qed.

Theorem propagation_needs_two_nodes : forall r C Ps,
  rule r C Ps -> (r = PropDiamond \/ r = PropBox) -> 2 <= nodes C.
Proof.
  intros r C Ps H Hr. destruct H as [r C Ps C0 Ps0 Hraw HC HP Hfull HPfull].
  rewrite <- (display_nodes _ _ HC).
  destruct Hraw; try (destruct Hr; discriminate).
  - pose proof (context_depth_nodes outer (put_output (◊ A) (fill path t))).
    rewrite nodes_put_output in H1.
    pose proof (strict_context_nodes path t H). lia.
  - pose proof (context_depth_nodes outer (fill path t)).
    pose proof (strict_context_nodes path t H). lia.
Qed.

Lemma rule_full : forall r C Ps, rule r C Ps -> full C.
Proof. intros r C Ps H. inversion H; assumption. Qed.

Lemma rule_premises_full : forall r C Ps,
  rule r C Ps -> Forall full Ps.
Proof. intros r C Ps H. inversion H; assumption. Qed.

Lemma rule_change_conclusion : forall r C D Ps,
  rule r C Ps -> display C D -> rule r D Ps.
Proof.
  intros r C D Ps H HD. destruct H.
  eapply rule_display; eauto using display_trans.
  apply (proj1 (display_full _ _ HD)). assumption.
Qed.

(** Proof certificates carry an exact height: axioms have height zero;
    non-nullary rules add one to the maximum premise height. *)
Inductive derivation : tree -> nat -> Type :=
| d_initial : forall r C, rule r C [] -> derivation C 0
| d_unary : forall r C P h,
    rule r C [P] -> derivation P h -> derivation C (S h)
| d_binary : forall r C P Q h k,
    rule r C [P; Q] -> derivation P h -> derivation Q k ->
    derivation C (S (Nat.max h k)).

Definition provable (C : tree) : Prop := exists h, inhabited (derivation C h).
Definition theorem (A : formula) : Prop := provable (formula_sequent A).

Theorem derivation_full : forall C h, derivation C h -> full C.
Proof. intros C h d. destruct d; eapply rule_full; eauto. Qed.

Theorem derivation_change_display : forall C h,
  derivation C h -> forall D, display C D -> derivation D h.
Proof.
  intros C h d D HD. destruct d.
  - eapply d_initial. eapply rule_change_conclusion; eauto.
  - eapply d_unary; [eapply rule_change_conclusion; eauto | eassumption].
  - eapply d_binary; [eapply rule_change_conclusion; eauto | eassumption | eassumption].
Defined.

Corollary provable_change_display : forall C D,
  display C D -> (provable C <-> provable D).
Proof.
  intros C D H. split; intros [h [d]]; exists h; constructor.
  - exact (derivation_change_display C h d D H).
  - exact (derivation_change_display D h d C (display_sym C D H)).
Qed.
