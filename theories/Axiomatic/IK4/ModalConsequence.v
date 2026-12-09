From Stdlib Require Import Lists.List.
From IK4V2 Require Import Foundations.Syntax.
From IK4V2 Require Import IK4.Axiomatic.Consequence IK4.Axiomatic.AxiomaticLists.
Import ListNotations.

(** Modal lifting only boxes discharged proofs or already boxed assumptions. *)
Lemma consequence_box_lift : forall Gamma Delta A,
  (forall B, Gamma B -> consequence Delta (□ B)) ->
  consequence Gamma A -> consequence Delta (□ A).
Proof.
  intros Gamma Delta A HG H. induction H.
  - now apply HG.
  - apply c_theorem, h_nec. exact H.
  - eapply c_mp; [|exact IHconsequence2].
    eapply c_mp; [apply c_theorem, h_axiom, ax_box_k |exact IHconsequence1].
Qed.

Lemma c_box_monotone : forall Gamma A B,
  hilbert (A → B) -> consequence Gamma (□ A) -> consequence Gamma (□ B).
Proof.
  intros Gamma A B HAB HA. eapply c_mp; [|exact HA].
  eapply c_mp; [apply c_theorem, h_axiom, ax_box_k |].
  now apply c_theorem, h_nec.
Qed.

Lemma c_diamond_monotone : forall Gamma A B,
  hilbert (A → B) -> consequence Gamma (◊ A) -> consequence Gamma (◊ B).
Proof.
  intros Gamma A B HAB HA. eapply c_mp; [|exact HA].
  eapply c_mp; [apply c_theorem, h_axiom, ax_diamond_k |].
  now apply c_theorem, h_nec.
Qed.

Lemma c_fischer_servi : forall Gamma A B,
  consequence Gamma (◊ A → □ B) -> consequence Gamma (□ (A → B)).
Proof. intros. eapply c_mp; [apply c_theorem, h_axiom, ax_fischer_servi|eassumption]. Qed.

Lemma c_diamond_mp : forall Gamma A B,
  consequence Gamma (□ (A → B)) -> consequence Gamma (◊ A) ->
  consequence Gamma (◊ B).
Proof.
  intros Gamma A B HAB HA. eapply c_mp; [|exact HA].
  eapply c_mp; [apply c_theorem, h_axiom, ax_diamond_k|exact HAB].
Qed.

Lemma c_diamond_conj : forall Gamma xs,
  consequence Gamma (◊ (conj xs)) -> consequence Gamma (conj (map Diamond xs)).
Proof.
  intros Gamma xs H. apply c_conj_intro, Forall_forall. intros B HB.
  apply in_map_iff in HB. destruct HB as [A [<- HA]].
  eapply c_diamond_monotone; [exact (hilbert_conj_member xs A HA)|exact H].
Qed.
