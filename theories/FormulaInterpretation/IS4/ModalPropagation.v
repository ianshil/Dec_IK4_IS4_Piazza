From Stdlib Require Import Lists.List Lia.
From PiazzaIS4 Require Import IS4.FormulaTranslation.InterpretationProperties
  IS4.FormulaTranslation.Propositional IS4.Nested.NestedSequents IS4.Nested.Calculus.
Import ListNotations.

(** Box guards are propagated using 4 before the endpoint input is inserted.
    All implications used by modal lifting are discharged Hilbert theorems. *)
Definition guarded_implication G A B := himpl G (Imp A B).

Lemma guarded_and_left : forall G A B C,
  guarded_implication G A B ->
  guarded_implication G (And C A) (And C B).
Proof.
  intros G A B C H. unfold guarded_implication in *.
  eapply himpl_trans; [exact H|]. hpropositional.
Qed.

Lemma guarded_and_right : forall G A B C,
  guarded_implication G A B ->
  guarded_implication G (And A C) (And B C).
Proof.
  intros G A B C H. unfold guarded_implication in *.
  eapply himpl_trans; [exact H|]. hpropositional.
Qed.

Lemma guarded_conj_middle : forall G before after A B,
  guarded_implication G A B ->
  guarded_implication G (conj (before ++ A :: after))
                         (conj (before ++ B :: after)).
Proof.
  intros G before after A B H. induction before; simpl.
  - now apply guarded_and_right.
  - now apply guarded_and_left.
Qed.

Lemma guarded_imp : forall G E0 E1 Q0 Q1,
  guarded_implication G E0 E1 -> guarded_implication G Q1 Q0 ->
  guarded_implication G (Imp E1 Q1) (Imp E0 Q0).
Proof.
  intros G E0 E1 Q0 Q1 HE HQ. unfold guarded_implication in *.
  eapply himpl_trans; [apply himpl_and_intro; [exact HE|exact HQ]|].
  hpropositional.
Qed.

Lemma guarded_box : forall G A B,
  guarded_implication G A B ->
  guarded_implication (Box G) (Box A) (Box B).
Proof.
  intros G A B H. unfold guarded_implication in *.
  eapply himpl_trans; [apply himpl_box; exact H|].
  apply h_axiom, ax_box_k.
Qed.

Lemma guarded_diamond : forall G A B,
  guarded_implication G A B ->
  guarded_implication (Box G) (Diamond A) (Diamond B).
Proof.
  intros G A B H. unfold guarded_implication in *.
  eapply himpl_trans; [apply himpl_box; exact H|].
  apply h_axiom, ax_diamond_k.
Qed.

Definition propagation_guard (c : context) (A : formula) : formula :=
  match c with Hole => And A (Box A) | _ => Box A end.

Lemma box_propagation_guard : forall c A,
  himpl (Box A) (Box (propagation_guard c A)).
Proof.
  intros [|Gamma o before c after] A; simpl.
  - eapply himpl_trans; [apply himpl_and_intro;
      [apply himpl_refl|apply himpl_box_four]|].
    apply (proj2 (hequiv_box_and A (Box A))).
  - apply himpl_box_four.
Qed.

Lemma guarded_input_propagation : forall c t A,
  guarded_implication (propagation_guard c A)
    (input_reading (fill c t)) (input_reading (fill c (add_input A t))) /\
  guarded_implication (propagation_guard c A)
    (formula_reading (fill c (add_input A t))) (formula_reading (fill c t)).
Proof.
  induction c as [|Gamma o before c IH after]; intros t A.
  - destruct t as [Delta p ts]. split; unfold guarded_implication; simpl;
      hpropositional.
  - destruct (IH t A) as [HE HF].
    assert (HE' : guarded_implication (Box A)
      (input_reading (fill (Under Gamma o before c after) t))
      (input_reading (fill (Under Gamma o before c after) (add_input A t)))).
    { simpl. rewrite !map_app. simpl.
      apply guarded_and_left, guarded_conj_middle.
      unfold guarded_implication.
      eapply himpl_trans; [exact (box_propagation_guard c A)|].
      exact (guarded_diamond _ _ _ HE). }
    split; [exact HE'|].
    cbn [propagation_guard fill formula_reading].
    apply guarded_imp; [exact HE'|].
    rewrite !map_app. simpl.
    apply guarded_and_left, guarded_conj_middle.
    unfold guarded_implication.
    eapply himpl_trans; [exact (box_propagation_guard c A)|].
    exact (guarded_box _ _ _ HF).
Qed.

Lemma root_input_reading : forall A t,
  root_has A t -> himpl (input_reading t) A.
Proof.
  intros A [Gamma o ts] H. simpl in *.
  eapply himpl_trans; [apply himpl_and_left|now apply himpl_conj_member].
Qed.

Lemma box_propagation_reading : forall path t A,
  reflexive_context path -> root_has (Box A) (fill path t) ->
  himpl (input_reading (fill path t))
        (input_reading (fill path (add_input A t))) /\
  himpl (formula_reading (fill path (add_input A t)))
        (formula_reading (fill path t)).
Proof.
  intros path t A HS HR.
  destruct (guarded_input_propagation path t A) as [HE HF].
  assert (HG : himpl (input_reading (fill path t)) (propagation_guard path A)).
  { destruct path; cbn [propagation_guard fill] in *.
    - apply himpl_and_intro.
      + eapply himpl_trans; [exact (root_input_reading (Box A) t HR)|apply h_axiom, ax_box_t].
      + now apply root_input_reading.
    - now apply root_input_reading. }
  unfold guarded_implication in *.
  split.
  - eapply himpl_trans; [apply himpl_and_intro; [exact HG|apply himpl_refl]|].
    eapply himpl_trans; [apply himpl_and; [exact HE|apply himpl_refl]|].
    hpropositional.
  - destruct (fill path t) as [Gamma o ts] eqn:ET.
    apply himpl_intro. cbn [formula_reading].
    c_introduce.
    c_add_fact (propagation_guard path A) ltac:(eapply himpl_use; [exact HG|c_search 4]).
    c_add_fact (Imp (formula_reading (fill path (add_input A t)))
      (formula_reading (Node Gamma o ts))) ltac:(eapply himpl_use; [exact HF|c_search 4]).
    eapply c_mp with (A := input_reading (Node Gamma o ts)).
    + eapply c_mp; [exact fact1|apply c_assume; now left].
    + exact fact.
Qed.

Theorem formula_reading_prop_box : forall outer path t A,
  reflexive_context path -> root_has (Box A) (fill path t) ->
  himpl (formula_reading (fill outer (fill path (add_input A t))))
        (formula_reading (fill outer (fill path t))).
Proof.
  intros outer path t A HS HR.
  destruct (box_propagation_reading path t A HS HR) as [HE HF].
  now apply reading_context_implication.
Qed.

Theorem prop_box_formula_sound : forall outer path t A,
  reflexive_context path -> root_has (Box A) (fill path t) ->
  hilbert (formula_reading (fill outer (fill path (add_input A t)))) ->
  hilbert (formula_reading (fill outer (fill path t))).
Proof.
  intros outer path t A HS HR HP.
  eapply h_mp; [exact (formula_reading_prop_box outer path t A HS HR)|exact HP].
Qed.

Print Assumptions prop_box_formula_sound.

