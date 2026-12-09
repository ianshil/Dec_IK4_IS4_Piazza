From Stdlib Require Import Lists.List.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus IS4.Axiomatic.Axiomatic
  IS4.Nested.NestedIdentity IS4.Nested.NestedStructural IS4.Nested.NestedWeakening IS4.Nested.NestedRetaining IS4.Nested.CutReduction
  IS4.Nested.NestedCutAdmissibility.
Import ListNotations.

Lemma nested_root_cut : forall Gamma A B,
  provable (Node Gamma (Some A) []) ->
  provable (Node (A :: Gamma) (Some B) []) ->
  provable (Node Gamma (Some B) []).
Proof.
  intros Gamma A B [h [d]] [k [e]].
  exact (nested_cut_admissible A h k Hole Gamma (Some B) [] d e).
Qed.

Lemma nested_root_assumption : forall Gamma A,
  In A Gamma -> provable (Node Gamma (Some A) []).
Proof. intros. apply (nested_identity A Hole Gamma []); [assumption |reflexivity]. Qed.

Lemma nested_root_imp_intro : forall Gamma A B,
  provable (Node (A :: Gamma) (Some B) []) ->
  provable (Node Gamma (Some (Imp A B)) []).
Proof.
  intros. eapply provable_unary; [exact (r_imp_output Hole Gamma [] A B)
    |reflexivity |assumption].
Qed.

Lemma nested_root_mp : forall Gamma A B,
  provable (Node Gamma (Some (Imp A B)) []) ->
  provable (Node Gamma (Some A) []) -> provable (Node Gamma (Some B) []).
Proof.
  intros Gamma A B HI HA. eapply nested_root_cut; [exact HI |].
  eapply provable_binary; [exact (r_imp_input Hole Gamma (Some B) [] A B)
    |reflexivity | |].
  - apply (provable_deep_input_inclusion Hole Gamma (Imp A B :: Gamma) (Some A) []);
      [intros C HC; now right |exact HA].
  - apply nested_root_assumption. now left.
Qed.

Lemma nested_modus_ponens : forall A B,
  theorem (Imp A B) -> theorem A -> theorem B.
Proof. exact (nested_root_mp []). Qed.

Lemma nested_necessitation : forall A, theorem A -> theorem (Box A).
Proof.
  intros A [h [d]]. eapply provable_unary; [exact (r_box_output Hole [] [] A)
    |reflexivity |].
  exists h. constructor. exact (derivation_in_context _ h d (Under [] None [] Hole []) eq_refl).
Qed.

Ltac n_assumption := apply nested_root_assumption; simpl; tauto.
Ltac n_intro := apply nested_root_imp_intro.

Lemma nested_ax_k : forall A B, theorem (Imp A (Imp B A)).
Proof. intros. n_intro. n_intro. n_assumption. Qed.

Lemma nested_ax_s : forall A B C,
  theorem (Imp (Imp A (Imp B C)) (Imp (Imp A B) (Imp A C))).
Proof.
  intros. n_intro. n_intro. n_intro.
  eapply nested_root_mp with (A := B).
  - eapply nested_root_mp with (A := A); n_assumption.
  - eapply nested_root_mp with (A := A); n_assumption.
Qed.

Lemma nested_ax_and_intro : forall A B, theorem (Imp A (Imp B (And A B))).
Proof.
  intros. n_intro. n_intro. eapply provable_binary;
    [exact (r_and_output Hole [B; A] [] A B) |reflexivity |n_assumption |n_assumption].
Qed.

Lemma nested_ax_and_left : forall A B, theorem (Imp (And A B) A).
Proof.
  intros. n_intro. eapply provable_unary; [exact (r_and_input Hole [] (Some A) [] A B)
    |reflexivity |n_assumption].
Qed.

Lemma nested_ax_and_right : forall A B, theorem (Imp (And A B) B).
Proof.
  intros. n_intro. eapply provable_unary; [exact (r_and_input Hole [] (Some B) [] A B)
    |reflexivity |n_assumption].
Qed.

Lemma nested_ax_or_left : forall A B, theorem (Imp A (Or A B)).
Proof.
  intros. n_intro. eapply provable_unary; [exact (r_or_output_left Hole [A] [] A B)
    |reflexivity |n_assumption].
Qed.

Lemma nested_ax_or_right : forall A B, theorem (Imp B (Or A B)).
Proof.
  intros. n_intro. eapply provable_unary; [exact (r_or_output_right Hole [B] [] A B)
    |reflexivity |n_assumption].
Qed.

Lemma nested_ax_or_elim : forall A B C,
  theorem (Imp (Imp A C) (Imp (Imp B C) (Imp (Or A B) C))).
Proof.
  intros. n_intro. n_intro. n_intro.
  eapply provable_binary; [exact (r_or_input Hole [Imp B C; Imp A C] (Some C) [] A B)
    |reflexivity | |].
  - eapply nested_root_mp with (A := A); n_assumption.
  - eapply nested_root_mp with (A := B); n_assumption.
Qed.

Lemma nested_ax_bot : forall A, theorem (Imp Bot A).
Proof.
  intros. n_intro. eapply provable_initial; [exact (r_bot Hole [] (Some A) []) |reflexivity].
Qed.

(** An implication can be used at any node. The antecedent premise has
    exactly the erased surroundings required by Piazza's implication rule. *)
Lemma nested_imp_member : forall c Gamma ts A B,
  In (Imp A B) Gamma -> full (fill c (Node Gamma (Some B) ts)) ->
  provable (cut_left A c Gamma ts) -> provable (fill c (Node Gamma (Some B) ts)).
Proof.
  intros c Gamma ts A B HI HF [h [d]].
  destruct (nested_identity B c (B :: Gamma) ts (or_introl eq_refl)
    (full_output_change c Gamma (B :: Gamma) ts B B HF)) as [k [e]].
  exists (S (Nat.max h k)). constructor. eapply d_binary;
    [exact (rule_imp_input_member c Gamma (Some B) ts A B HI HF) |exact d |exact e].
Qed.

Lemma nested_ax_box_k : forall A B,
  theorem (Imp (Box (Imp A B)) (Imp (Box A) (Box B))).
Proof.
  intros. n_intro. n_intro.
  eapply provable_unary; [exact (r_box_output Hole [Box A; Box (Imp A B)] [] B)
    |reflexivity |].
  eapply provable_unary; [exact (r_prop_box Hole
    (Under [Box A; Box (Imp A B)] None [] Hole []) (formula_sequent B)
    (Imp A B) (reflexive_context_all _) ltac:(now right; left)) |reflexivity |].
  eapply provable_unary; [exact (r_prop_box Hole
    (Under [Box A; Box (Imp A B)] None [] Hole []) (Node [Imp A B] (Some B) [])
    A (reflexive_context_all _) ltac:(now left)) |reflexivity |].
  apply (nested_imp_member (Under [Box A; Box (Imp A B)] None [] Hole [])
    [A; Imp A B] [] A B); [now right; left |reflexivity |].
  apply (nested_identity A (Under [Box A; Box (Imp A B)] None [] Hole [])
    [A; Imp A B] []); [now left |reflexivity].
Qed.

Lemma nested_ax_diamond_k : forall A B,
  theorem (Imp (Box (Imp A B)) (Imp (Diamond A) (Diamond B))).
Proof.
  intros. n_intro. n_intro.
  eapply provable_unary; [exact (r_diamond_input Hole [Box (Imp A B)] (Some (Diamond B)) [] A)
    |reflexivity |].
  eapply provable_unary; [exact (r_prop_diamond Hole
    (Under [Box (Imp A B)] None [] Hole []) (input_leaf [A]) B
    (reflexive_context_all _) eq_refl) |reflexivity |].
  eapply provable_unary; [exact (r_prop_box Hole
    (Under [Box (Imp A B)] None [] Hole []) (Node [A] (Some B) [])
    (Imp A B) (reflexive_context_all _) ltac:(now left)) |reflexivity |].
  apply (nested_imp_member (Under [Box (Imp A B)] None [] Hole [])
    [Imp A B; A] [] A B); [now left |reflexivity |].
  apply (nested_identity A (Under [Box (Imp A B)] None [] Hole [])
    [Imp A B; A] []); [now right; left |reflexivity].
Qed.

Lemma nested_ax_diamond_or : forall A B,
  theorem (Imp (Diamond (Or A B)) (Or (Diamond A) (Diamond B))).
Proof.
  intros. n_intro.
  eapply provable_unary; [exact (r_diamond_input Hole []
    (Some (Or (Diamond A) (Diamond B))) [] (Or A B)) |reflexivity |].
  eapply provable_binary; [exact (r_or_input
    (Under [] (Some (Or (Diamond A) (Diamond B))) [] Hole []) [] None [] A B)
    |reflexivity | |].
  - eapply provable_unary; [exact (r_or_output_left Hole [] [input_leaf [A]]
      (Diamond A) (Diamond B)) |reflexivity |].
    eapply provable_unary; [exact (r_prop_diamond Hole (Under [] None [] Hole [])
      (input_leaf [A]) A (reflexive_context_all _) eq_refl) |reflexivity |].
    apply (nested_identity A (Under [] None [] Hole []) [A] []); [now left |reflexivity].
  - eapply provable_unary; [exact (r_or_output_right Hole [] [input_leaf [B]]
      (Diamond A) (Diamond B)) |reflexivity |].
    eapply provable_unary; [exact (r_prop_diamond Hole (Under [] None [] Hole [])
      (input_leaf [B]) B (reflexive_context_all _) eq_refl) |reflexivity |].
    apply (nested_identity B (Under [] None [] Hole []) [B] []); [now left |reflexivity].
Qed.

Lemma nested_ax_diamond_bot : theorem (Imp (Diamond Bot) Bot).
Proof.
  n_intro. eapply provable_unary; [exact (r_diamond_input Hole [] (Some Bot) [] Bot)
    |reflexivity |].
  eapply provable_initial; [exact (r_bot (Under [] (Some Bot) [] Hole []) [] None [])
    |reflexivity].
Qed.

Lemma nested_ax_fischer_servi : forall A B,
  theorem (Imp (Imp (Diamond A) (Box B)) (Box (Imp A B))).
Proof.
  intros. n_intro.
  eapply provable_unary; [exact (r_box_output Hole [Imp (Diamond A) (Box B)] [] (Imp A B))
    |reflexivity |].
  eapply provable_unary; [exact (r_imp_output
    (Under [Imp (Diamond A) (Box B)] None [] Hole []) [] [] A B) |reflexivity |].
  eapply provable_binary; [exact (r_imp_input Hole [] None [Node [A] (Some B) []]
    (Diamond A) (Box B)) |reflexivity | |].
  - eapply provable_unary; [exact (r_prop_diamond Hole
      (Under [Imp (Diamond A) (Box B)] None [] Hole []) (input_leaf [A]) A
      (reflexive_context_all _) eq_refl) |reflexivity |].
    apply (nested_identity A (Under [Imp (Diamond A) (Box B)] None [] Hole [])
      [A] []); [now left |reflexivity].
  - eapply provable_unary; [exact (r_prop_box Hole (Under [Box B] None [] Hole [])
      (Node [A] (Some B) []) B (reflexive_context_all _) ltac:(now left)) |reflexivity |].
    apply (nested_identity B (Under [Box B] None [] Hole []) [B; A] []);
      [now left |reflexivity].
Qed.

Lemma nested_ax_box_four : forall A, theorem (Imp (Box A) (Box (Box A))).
Proof.
  intros. n_intro.
  eapply provable_unary; [exact (r_box_output Hole [Box A] [] (Box A)) |reflexivity |].
  eapply provable_unary; [exact (r_box_output (Under [Box A] None [] Hole []) [] [] A)
    |reflexivity |].
  eapply provable_unary; [exact (r_prop_box Hole
    (Under [Box A] None [] (Under [] None [] Hole []) []) (formula_sequent A) A
    (reflexive_context_all _) ltac:(now left)) |reflexivity |].
  apply (nested_identity A (Under [Box A] None [] (Under [] None [] Hole []) [])
    [A] []); [now left |reflexivity].
Qed.

Lemma nested_ax_diamond_four : forall A,
  theorem (Imp (Diamond (Diamond A)) (Diamond A)).
Proof.
  intros. n_intro.
  eapply provable_unary; [exact (r_diamond_input Hole [] (Some (Diamond A)) [] (Diamond A))
    |reflexivity |].
  eapply provable_unary; [exact (r_diamond_input (Under [] (Some (Diamond A)) [] Hole [])
    [] None [] A) |reflexivity |].
  eapply provable_unary; [exact (r_prop_diamond Hole
    (Under [] None [] (Under [] None [] Hole []) []) (input_leaf [A]) A
    (reflexive_context_all _) eq_refl) |reflexivity |].
  apply (nested_identity A (Under [] None [] (Under [] None [] Hole []) [])
    [A] []); [now left |reflexivity].
Qed.

(** The new reflexive propagation cases prove T directly at one node. *)
Lemma nested_ax_box_t : forall A, theorem (Imp (Box A) A).
Proof.
  intros A. n_intro.
  eapply provable_unary;
    [exact (r_prop_box Hole Hole (Node [Box A] (Some A) []) A
      (reflexive_context_all Hole) ltac:(now left)) |reflexivity |].
  apply (nested_identity A Hole [A; Box A] []); [now left|reflexivity].
Qed.

Lemma nested_ax_diamond_t : forall A, theorem (Imp A (Diamond A)).
Proof.
  intros A. n_intro.
  eapply provable_unary;
    [exact (r_prop_diamond Hole Hole (input_leaf [A]) A
      (reflexive_context_all Hole) eq_refl) |reflexivity |].
  apply (nested_identity A Hole [A] []); [now left|reflexivity].
Qed.

Theorem is4_axiom_nested : forall A, is4_axiom A -> theorem A.
Proof.
  intros A H. destruct H;
    auto using nested_ax_k, nested_ax_s, nested_ax_and_intro, nested_ax_and_left,
      nested_ax_and_right, nested_ax_or_left, nested_ax_or_right, nested_ax_or_elim,
      nested_ax_bot, nested_ax_box_k, nested_ax_diamond_k, nested_ax_diamond_or,
      nested_ax_diamond_bot, nested_ax_fischer_servi, nested_ax_box_four,
      nested_ax_diamond_four, nested_ax_box_t, nested_ax_diamond_t.
Qed.

Theorem hilbert_nested : forall A, hilbert A -> theorem A.
Proof.
  intros A H. induction H; eauto using is4_axiom_nested, nested_modus_ponens,
    nested_necessitation.
Qed.

Print Assumptions hilbert_nested.
