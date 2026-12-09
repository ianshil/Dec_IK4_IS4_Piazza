From Stdlib Require Import Lists.List Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus
  IS4.Nested.NestedIdentity IS4.Nested.NestedProofInduction IS4.Nested.NestedRetainedCalculus IS4.Nested.NestedOutputViews.
Import ListNotations.

Definition DiamondIntroduced B n L := exists outer path t,
  reflexive_context path /\ output_free (fill outer (fill path t)) /\
  provable_height n (fill outer (fill path (put_output B t))) /\
  display (fill outer (put_output (Diamond B) (fill path t))) L.

Lemma diamond_introduced_display : forall B n L L',
  display L L' -> DiamondIntroduced B n L -> DiamondIntroduced B n L'.
Proof.
  intros B n L L' HD [outer [path [t [Hp [Hf [Hd HL]]]]]].
  exists outer, path, t. split; [exact Hp |]. split; [exact Hf |].
  split; [exact Hd |]. eapply display_trans; eassumption.
Qed.

(** Display-stable data supplied by a final output introduction. Heights
    of its premises remain explicit, for use in the principal reductions. *)
Inductive LeftIntroduced : formula -> nat -> tree -> Prop :=
| li_and : forall A B h ha hb L,
    provable_height h L -> provable_height ha (output_replace A L) ->
    provable_height hb (output_replace B L) -> LeftIntroduced (And A B) h L
| li_or_left : forall A B h ha L,
    provable_height h L -> provable_height ha (output_replace A L) ->
    LeftIntroduced (Or A B) h L
| li_or_right : forall A B h hb L,
    provable_height h L -> provable_height hb (output_replace B L) ->
    LeftIntroduced (Or A B) h L
| li_imp : forall A B h hab L,
    provable_height h L -> provable_height hab (output_imp A B L) ->
    LeftIntroduced (Imp A B) h L
| li_box : forall A h ha L,
    provable_height h L -> provable_height ha (output_box A L) ->
    LeftIntroduced (Box A) h L
| li_diamond : forall A h ha L,
    provable_height h L -> DiamondIntroduced A ha L ->
    LeftIntroduced (Diamond A) h L.

Lemma left_introduced_height : forall A h L,
  LeftIntroduced A h L -> provable_height h L.
Proof. intros A h L H. destruct H; assumption. Qed.

Lemma left_introduced_display : forall A h L L',
  display L L' -> LeftIntroduced A h L -> LeftIntroduced A h L'.
Proof.
  intros A h L L' HD H. destruct H.
  - eapply li_and.
    + eapply provable_height_display; eassumption.
    + eapply provable_height_display; [apply output_replace_display; exact HD |eassumption].
    + eapply provable_height_display; [apply output_replace_display; exact HD |eassumption].
  - eapply li_or_left.
    + eapply provable_height_display; eassumption.
    + eapply provable_height_display; [apply output_replace_display; exact HD |eassumption].
  - eapply li_or_right.
    + eapply provable_height_display; eassumption.
    + eapply provable_height_display; [apply output_replace_display; exact HD |eassumption].
  - eapply li_imp.
    + eapply provable_height_display; eassumption.
    + eapply provable_height_display; [apply output_imp_display; exact HD |eassumption].
  - eapply li_box.
    + eapply provable_height_display; eassumption.
    + eapply provable_height_display; [apply output_box_display; exact HD |eassumption].
  - eapply li_diamond.
    + eapply provable_height_display; eassumption.
    + eapply diamond_introduced_display; eassumption.
Qed.

Lemma left_introduced_and : forall c Gamma ts A B h k,
  full (fill c (Node Gamma (Some (And A B)) ts)) ->
  provable_height h (fill c (Node Gamma (Some A) ts)) ->
  provable_height k (fill c (Node Gamma (Some B) ts)) ->
  LeftIntroduced (And A B) (S (Nat.max h k)) (fill c (Node Gamma (Some (And A B)) ts)).
Proof.
  intros c Gamma ts A B h k HF HA HB. eapply li_and.
  - eapply provable_height_binary; [apply r_and_output |exact HF |exact HA |exact HB].
  - rewrite output_replace_focus by exact HF. exact HA.
  - rewrite output_replace_focus by exact HF. exact HB.
Qed.

Lemma left_introduced_or_left : forall c Gamma ts A B h,
  full (fill c (Node Gamma (Some (Or A B)) ts)) ->
  provable_height h (fill c (Node Gamma (Some A) ts)) ->
  LeftIntroduced (Or A B) (S h) (fill c (Node Gamma (Some (Or A B)) ts)).
Proof.
  intros c Gamma ts A B h HF HA. eapply li_or_left.
  - eapply provable_height_unary; [apply r_or_output_left |exact HF |exact HA].
  - rewrite output_replace_focus by exact HF. exact HA.
Qed.

Lemma left_introduced_or_right : forall c Gamma ts A B h,
  full (fill c (Node Gamma (Some (Or A B)) ts)) ->
  provable_height h (fill c (Node Gamma (Some B) ts)) ->
  LeftIntroduced (Or A B) (S h) (fill c (Node Gamma (Some (Or A B)) ts)).
Proof.
  intros c Gamma ts A B h HF HB. eapply li_or_right.
  - eapply provable_height_unary; [apply r_or_output_right |exact HF |exact HB].
  - rewrite output_replace_focus by exact HF. exact HB.
Qed.

Lemma left_introduced_imp : forall c Gamma ts A B h,
  full (fill c (Node Gamma (Some (Imp A B)) ts)) ->
  provable_height h (fill c (Node (A :: Gamma) (Some B) ts)) ->
  LeftIntroduced (Imp A B) (S h) (fill c (Node Gamma (Some (Imp A B)) ts)).
Proof.
  intros c Gamma ts A B h HF HAB. eapply li_imp.
  - eapply provable_height_unary; [apply r_imp_output |exact HF |exact HAB].
  - rewrite output_imp_focus by exact HF. exact HAB.
Qed.

Lemma left_introduced_box : forall c Gamma ts A h,
  full (fill c (Node Gamma (Some (Box A)) ts)) ->
  provable_height h (fill c (Node Gamma None (formula_sequent A :: ts))) ->
  LeftIntroduced (Box A) (S h) (fill c (Node Gamma (Some (Box A)) ts)).
Proof.
  intros c Gamma ts A h HF HA. eapply li_box.
  - eapply provable_height_unary; [apply r_box_output |exact HF |exact HA].
  - rewrite output_box_focus by exact HF. exact HA.
Qed.

Lemma left_introduced_diamond : forall outer path t A h,
  reflexive_context path -> output_free (fill outer (fill path t)) ->
  full (fill outer (put_output (Diamond A) (fill path t))) ->
  provable_height h (fill outer (fill path (put_output A t))) ->
  LeftIntroduced (Diamond A) (S h)
    (fill outer (put_output (Diamond A) (fill path t))).
Proof.
  intros outer path t A h Hp Hf HF HA. eapply li_diamond.
  - eapply provable_height_unary; [now apply r_prop_diamond |exact HF |exact HA].
  - exists outer, path, t. split; [exact Hp |]. split; [exact Hf |].
    split; [exact HA |apply display_refl].
Qed.

(** A last-step elimination principle. Premises are returned as original
    proof certificates; no recursive cut hypothesis is hidden here. *)
Theorem retained_derivation_cases_raw : forall (P : nat -> tree -> Prop),
  (forall h C D, display C D -> P h C -> P h D) ->
  (forall r C, retained_raw_rule r C [] -> full C -> P 0 C) ->
  (forall r C D h, retained_raw_rule r C [D] -> full C ->
     provable_height h D -> P (S h) C) ->
  (forall r C D E h k, retained_raw_rule r C [D; E] -> full C ->
     provable_height h D -> provable_height k E -> P (S (Nat.max h k)) C) ->
  forall C h, retained_derivation C h -> P h C.
Proof.
  intros P HD H0 H1 H2 C h d. destruct d.
  - inversion r0 as [r' C' Ps C0 Ps0 Hr HC HP HF HFs]; subst.
    inversion HP; subst. eapply HD; [exact HC |]. apply (H0 r); [exact Hr |].
    now apply (proj2 (display_full _ _ HC)).
  - inversion r0 as [r' C' Ps C0 Ps0 Hr HC HP HF HFs]; subst.
    inversion HP; subst. match goal with H : Forall2 _ _ [] |- _ => inversion H; subst end.
    eapply HD; [exact HC |]. eapply H1; [exact Hr | |].
    + now apply (proj2 (display_full _ _ HC)).
    + eapply provable_height_display; [apply display_sym; eassumption |].
      constructor. now apply retained_to_original.
  - inversion r0 as [r' C' Ps C0 Ps0 Hr HC HP HF HFs]; subst.
    inversion HP; subst.
    match goal with H : Forall2 _ _ [_] |- _ => inversion H; subst end.
    match goal with H : Forall2 _ _ [] |- _ => inversion H; subst end.
    eapply HD; [exact HC |]. eapply H2; [exact Hr | | |].
    + now apply (proj2 (display_full _ _ HC)).
    + eapply provable_height_display; [apply display_sym; eassumption |].
      constructor. now apply retained_to_original.
    + eapply provable_height_display; [apply display_sym; eassumption |].
      constructor. now apply retained_to_original.
Qed.
