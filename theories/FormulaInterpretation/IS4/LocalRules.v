From Stdlib Require Import Lists.List Lia.
From PiazzaIS4 Require Import IS4.FormulaTranslation.InterpretationProperties
  IS4.FormulaTranslation.Propositional IS4.Nested.NestedSequents.
Import ListNotations.

Lemma reading_and_input : forall Gamma o ts A B,
  hequiv (input_reading (Node (And A B :: Gamma) o ts))
         (input_reading (Node (A :: B :: Gamma) o ts)) /\
  hequiv (formula_reading (Node (And A B :: Gamma) o ts))
         (formula_reading (Node (A :: B :: Gamma) o ts)).
Proof.
  intros. assert (H : hequiv (input_reading (Node (And A B :: Gamma) o ts))
                   (input_reading (Node (A :: B :: Gamma) o ts))).
  { split; simpl; hpropositional. }
  split; [exact H|]. apply hequiv_imp; [exact H|apply hequiv_refl].
Qed.

Lemma input_reading_context_bot : forall c t,
  himpl (input_reading t) Bot -> himpl (input_reading (fill c t)) Bot.
Proof.
  induction c as [|Gamma o before c IH after]; intros t H; [exact H|].
  eapply himpl_trans.
  - simpl. eapply himpl_trans; [apply himpl_and_right|].
    apply himpl_conj_member. apply in_map, in_or_app. right. now left.
  - eapply himpl_trans; [apply himpl_diamond, IH, H|].
    apply h_axiom, ax_diamond_bot.
Qed.

Lemma reading_impossible_input : forall t,
  himpl (input_reading t) Bot -> hilbert (formula_reading t).
Proof.
  intros [Gamma o ts] H. eapply himpl_trans; [exact H|apply himpl_bot].
Qed.

Lemma reading_context_bot : forall c Gamma o ts,
  hilbert (formula_reading (fill c (Node (Bot :: Gamma) o ts))).
Proof.
  intros. apply reading_impossible_input, input_reading_context_bot.
  simpl. hpropositional.
Qed.

Lemma full_output_context : forall c Gamma A ts,
  full (fill c (Node Gamma (Some A) ts)) ->
  output_free (fill c (input_leaf [])) /\ Forall output_free ts.
Proof.
  intros c Gamma A ts H. unfold full in H. rewrite outputs_fill in H.
  simpl in H. split; [unfold output_free; lia|].
  assert (HF : output_free (Node Gamma None ts)) by
    (unfold output_free; simpl; lia).
  exact (proj2 (output_free_node Gamma None ts HF)).
Qed.

Lemma reading_and_output : forall Gamma ts A B,
  himpl (And (formula_reading (Node Gamma (Some A) ts))
             (formula_reading (Node Gamma (Some B) ts)))
        (formula_reading (Node Gamma (Some (And A B)) ts)).
Proof. intros. simpl. hpropositional. Qed.

Lemma reading_or_output_left : forall Gamma ts A B,
  himpl (formula_reading (Node Gamma (Some A) ts))
        (formula_reading (Node Gamma (Some (Or A B)) ts)).
Proof. intros. simpl. hpropositional. Qed.

Lemma reading_or_output_right : forall Gamma ts A B,
  himpl (formula_reading (Node Gamma (Some B) ts))
        (formula_reading (Node Gamma (Some (Or A B)) ts)).
Proof. intros. simpl. hpropositional. Qed.

Lemma child_readings_output_free : forall ts,
  Forall output_free ts ->
  hilbert (conj (map (fun s => Box (formula_reading s)) ts)).
Proof.
  intros ts H. apply consequence_empty, c_conj_intro.
  induction H; simpl; constructor; [|assumption].
  now apply c_theorem, h_nec, formula_reading_output_free.
Qed.

Lemma reading_imp_output : forall Gamma ts A B,
  Forall output_free ts ->
  himpl (formula_reading (Node (A :: Gamma) (Some B) ts))
        (formula_reading (Node Gamma (Some (Imp A B)) ts)).
Proof.
  intros Gamma ts A B HF.
  pose proof (child_readings_output_free ts HF) as HC.
  simpl. apply himpl_intro.
  c_add_fact (Imp (And (And A (conj Gamma))
    (conj (map (fun s => Diamond (input_reading s)) ts)))
    (And B (conj (map (fun s => Box (formula_reading s)) ts))))
    ltac:(apply c_assume; reflexivity).
  c_add_fact (conj (map (fun s => Box (formula_reading s)) ts))
    ltac:(now apply c_theorem).
  c_search 12.
Qed.

Lemma reading_id : forall Gamma ts p,
  Forall output_free ts ->
  hilbert (formula_reading (Node (p :: Gamma) (Some p) ts)).
Proof.
  intros Gamma ts p HF. pose proof (child_readings_output_free ts HF) as HC.
  simpl. apply himpl_intro.
  c_add_fact (conj (map (fun s => Box (formula_reading s)) ts))
    ltac:(now apply c_theorem).
  c_add_fact (And (And p (conj Gamma))
    (conj (map (fun s => Diamond (input_reading s)) ts)))
    ltac:(apply c_assume; reflexivity).
  c_search 12.
Qed.

Lemma reading_bot : forall Gamma o ts,
  himpl (input_reading (Node (Bot :: Gamma) o ts)) Bot /\
  hilbert (formula_reading (Node (Bot :: Gamma) o ts)).
Proof. intros. split; simpl; hpropositional. Qed.

Lemma reading_or_input : forall Gamma o ts A B,
  himpl (input_reading (Node (Or A B :: Gamma) o ts))
        (Or (input_reading (Node (A :: Gamma) o ts))
            (input_reading (Node (B :: Gamma) o ts))) /\
  himpl (And (formula_reading (Node (A :: Gamma) o ts))
             (formula_reading (Node (B :: Gamma) o ts)))
        (formula_reading (Node (Or A B :: Gamma) o ts)).
Proof. intros. split; simpl; hpropositional. Qed.

Lemma input_reading_leaf : forall A,
  hequiv (input_reading (input_leaf [A])) A.
Proof. intro A. split; simpl; hpropositional. Qed.

Lemma reading_diamond_input : forall Gamma o ts A,
  hequiv (input_reading (Node (Diamond A :: Gamma) o ts))
         (input_reading (Node Gamma o (input_leaf [A] :: ts))) /\
  hequiv (formula_reading (Node (Diamond A :: Gamma) o ts))
         (formula_reading (Node Gamma o (input_leaf [A] :: ts))).
Proof.
  intros. assert (HE : hequiv
    (input_reading (Node (Diamond A :: Gamma) o ts))
    (input_reading (Node Gamma o (input_leaf [A] :: ts)))).
  { simpl input_reading. simpl map. simpl conj.
    eapply hequiv_trans with (B := And (conj Gamma)
        (And (Diamond A) (conj (map (fun s => Diamond (input_reading s)) ts)))).
    - split; hpropositional.
    - apply hequiv_and; [apply hequiv_refl|].
      apply hequiv_and; [apply hequiv_diamond, hequiv_sym, input_reading_leaf|apply hequiv_refl]. }
  split; [exact HE|]. apply hequiv_imp; [exact HE|].
  simpl. apply hequiv_and; [apply hequiv_refl|]. split.
  - apply himpl_and_intro; [|apply himpl_refl].
    apply himpl_theorem, h_nec, (formula_reading_output_free (input_leaf [A])). reflexivity.
  - apply himpl_and_right.
Qed.

Lemma reading_box_output : forall Gamma ts A,
  Forall output_free ts ->
  himpl (formula_reading (Node Gamma None (formula_sequent A :: ts)))
        (formula_reading (Node Gamma (Some (Box A)) ts)).
Proof.
  intros Gamma ts A HF. apply himpl_intro.
  unfold formula_reading at 2. apply consequence_deduction, c_and_intro.
  - eapply c_box_monotone; [exact (proj1 (formula_reading_formula_sequent A))|].
    eapply (c_reading_child_without _ Gamma None [] ts (formula_sequent A)).
    + apply c_assume. left. reflexivity.
    + apply c_assume. now right.
  - apply c_theorem, child_readings_output_free, HF.
Qed.
