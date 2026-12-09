From Stdlib Require Import Lists.List.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus IS4.Nested.NestedIdentity IS4.Nested.NestedProofInduction IS4.Nested.CutReduction.
Import ListNotations.

(** Retaining a principal input is an instance of the existing set-based
    rules. These lemmas add no rule and use no admissibility hypothesis. *)
Lemma rule_and_input_member : forall c Gamma o ts A B,
  In (And A B) Gamma -> full (fill c (Node Gamma o ts)) ->
  rule AndInput (fill c (Node Gamma o ts))
    [fill c (Node (A :: B :: Gamma) o ts)].
Proof.
  intros c Gamma o ts A B HA HF.
  apply rule_change_conclusion with (C := fill c (Node (And A B :: Gamma) o ts)).
  - apply rule_of_raw; [apply r_and_input |].
    eapply full_replace with (s := Node Gamma o ts); [reflexivity |exact HF].
  - now apply display_input_member.
Qed.

Lemma rule_or_input_member : forall c Gamma o ts A B,
  In (Or A B) Gamma -> full (fill c (Node Gamma o ts)) ->
  rule OrInput (fill c (Node Gamma o ts))
    [fill c (Node (A :: Gamma) o ts); fill c (Node (B :: Gamma) o ts)].
Proof.
  intros c Gamma o ts A B HA HF.
  apply rule_change_conclusion with (C := fill c (Node (Or A B :: Gamma) o ts)).
  - apply rule_of_raw; [apply r_or_input |].
    eapply full_replace with (s := Node Gamma o ts); [reflexivity |exact HF].
  - now apply display_input_member.
Qed.

Lemma rule_imp_input_member : forall c Gamma o ts A B,
  In (Imp A B) Gamma -> full (fill c (Node Gamma o ts)) ->
  rule ImpInput (fill c (Node Gamma o ts))
    [cut_left A c Gamma ts; fill c (Node (B :: Gamma) o ts)].
Proof.
  intros c Gamma o ts A B HA HF.
  eapply rule_display with
    (C0 := fill c (Node (Imp A B :: Gamma) o ts))
    (Ps0 := [cut_left A c (Imp A B :: Gamma) ts;
      fill c (Node (B :: Gamma) o ts)]).
  - apply r_imp_input.
  - now apply display_input_member.
  - constructor; [unfold cut_left; now apply display_input_member |].
    constructor; [apply display_refl |constructor].
  - exact HF.
  - constructor; [apply cut_left_full |]. constructor; [|constructor].
    eapply full_replace with (s := Node Gamma o ts); [reflexivity |exact HF].
Qed.

Lemma rule_diamond_input_member : forall c Gamma o ts A,
  In (Diamond A) Gamma -> full (fill c (Node Gamma o ts)) ->
  rule DiamondInput (fill c (Node Gamma o ts))
    [fill c (Node Gamma o (input_leaf [A] :: ts))].
Proof.
  intros c Gamma o ts A HA HF.
  apply rule_change_conclusion with (C := fill c (Node (Diamond A :: Gamma) o ts)).
  - apply rule_of_raw; [apply r_diamond_input |].
    eapply full_replace with (s := Node Gamma o ts); [reflexivity |exact HF].
  - now apply display_input_member.
Qed.

Lemma proof_and_input_member : forall c Gamma o ts A B h,
  In (And A B) Gamma -> full (fill c (Node Gamma o ts)) ->
  provable_height h (fill c (Node (A :: B :: Gamma) o ts)) ->
  provable_height (S h) (fill c (Node Gamma o ts)).
Proof.
  intros c Gamma o ts A B h HA HF [d]. constructor.
  eapply d_unary; [now apply (rule_and_input_member c Gamma o ts A B) |exact d].
Qed.

Lemma proof_or_input_member : forall c Gamma o ts A B h k,
  In (Or A B) Gamma -> full (fill c (Node Gamma o ts)) ->
  provable_height h (fill c (Node (A :: Gamma) o ts)) ->
  provable_height k (fill c (Node (B :: Gamma) o ts)) ->
  provable_height (S (Nat.max h k)) (fill c (Node Gamma o ts)).
Proof.
  intros c Gamma o ts A B h k HA HF [d] [e]. constructor.
  eapply d_binary; [now apply (rule_or_input_member c Gamma o ts A B) |exact d |exact e].
Qed.

Lemma proof_imp_input_member : forall c Gamma o ts A B h k,
  In (Imp A B) Gamma -> full (fill c (Node Gamma o ts)) ->
  provable_height h (cut_left A c Gamma ts) ->
  provable_height k (fill c (Node (B :: Gamma) o ts)) ->
  provable_height (S (Nat.max h k)) (fill c (Node Gamma o ts)).
Proof.
  intros c Gamma o ts A B h k HA HF [d] [e]. constructor.
  eapply d_binary; [now apply (rule_imp_input_member c Gamma o ts A B) |exact d |exact e].
Qed.

Lemma proof_diamond_input_member : forall c Gamma o ts A h,
  In (Diamond A) Gamma -> full (fill c (Node Gamma o ts)) ->
  provable_height h (fill c (Node Gamma o (input_leaf [A] :: ts))) ->
  provable_height (S h) (fill c (Node Gamma o ts)).
Proof.
  intros c Gamma o ts A h HA HF [d]. constructor.
  eapply d_unary; [now apply (rule_diamond_input_member c Gamma o ts A) |exact d].
Qed.
