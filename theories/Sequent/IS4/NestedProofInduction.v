From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus.
Import ListNotations.

(** Work directly with raw rule instances while treating changes of display
    as a separate, height-preserving obligation of the induction predicate. *)
Theorem derivation_ind_raw : forall (P : nat -> tree -> Prop),
  (forall h C D, display C D -> P h C -> P h D) ->
  (forall r C, raw_rule r C [] -> full C -> P 0 C) ->
  (forall r C D h, raw_rule r C [D] -> full C -> P h D -> P (S h) C) ->
  (forall r C D E h k, raw_rule r C [D; E] -> full C ->
     P h D -> P k E -> P (S (Nat.max h k)) C) ->
  forall C h, derivation C h -> P h C.
Proof.
  intros P HD H0 H1 H2 C h d. induction d.
  - inversion r0 as [r' C' Ps C0 Ps0 Hr HC HP HF HFs]; subst.
    inversion HP; subst. eapply HD; [exact HC |].
    apply (H0 r); [exact Hr |]. now apply (proj2 (display_full _ _ HC)).
  - inversion r0 as [r' C' Ps C0 Ps0 Hr HC HP HF HFs]; subst.
    inversion HP; subst. match goal with H : Forall2 _ _ [] |- _ => inversion H; subst end.
    eapply HD; [exact HC |]. eapply H1; [exact Hr | |].
    + now apply (proj2 (display_full _ _ HC)).
    + eapply HD; [apply display_sym; eassumption |exact IHd].
  - inversion r0 as [r' C' Ps C0 Ps0 Hr HC HP HF HFs]; subst.
    inversion HP; subst.
    match goal with H : Forall2 _ _ [_] |- _ => inversion H; subst end.
    match goal with H : Forall2 _ _ [] |- _ => inversion H; subst end.
    eapply HD; [exact HC |]. eapply H2; [exact Hr | | |].
    + now apply (proj2 (display_full _ _ HC)).
    + eapply HD; [apply display_sym; eassumption |exact IHd1].
    + eapply HD; [apply display_sym; eassumption |exact IHd2].
Qed.

Definition provable_height (h : nat) (C : tree) : Prop := inhabited (derivation C h).

Lemma provable_height_display : forall h C D,
  display C D -> provable_height h C -> provable_height h D.
Proof.
  intros h C D HD [d]. constructor. exact (derivation_change_display C h d D HD).
Qed.

Lemma provable_height_full : forall h C, provable_height h C -> full C.
Proof. intros h C [d]. exact (derivation_full C h d). Qed.

Lemma provable_height_provable : forall h C, provable_height h C -> provable C.
Proof. intros h C H. exists h. exact H. Qed.

Lemma provable_height_initial : forall r C,
  raw_rule r C [] -> full C -> provable_height 0 C.
Proof.
  intros r C Hr HF. constructor. eapply d_initial, rule_of_raw; eassumption.
Qed.

Lemma provable_height_unary : forall r C D h,
  raw_rule r C [D] -> full C -> provable_height h D -> provable_height (S h) C.
Proof.
  intros r C D h Hr HF [d]. constructor. eapply d_unary;
    [eapply rule_of_raw; eassumption |exact d].
Qed.

Lemma provable_height_binary : forall r C D E h k,
  raw_rule r C [D; E] -> full C ->
  provable_height h D -> provable_height k E -> provable_height (S (Nat.max h k)) C.
Proof.
  intros r C D E h k Hr HF [d] [e]. constructor. eapply d_binary;
    [eapply rule_of_raw; eassumption |exact d |exact e].
Qed.

Theorem provable_height_ind_raw : forall (P : nat -> tree -> Prop),
  (forall h C D, display C D -> P h C -> P h D) ->
  (forall r C, raw_rule r C [] -> full C -> P 0 C) ->
  (forall r C D h, raw_rule r C [D] -> full C -> P h D -> P (S h) C) ->
  (forall r C D E h k, raw_rule r C [D; E] -> full C ->
     P h D -> P k E -> P (S (Nat.max h k)) C) ->
  forall h C, provable_height h C -> P h C.
Proof.
  intros P HD H0 H1 H2 h C [d]. exact (derivation_ind_raw P HD H0 H1 H2 C h d).
Qed.
