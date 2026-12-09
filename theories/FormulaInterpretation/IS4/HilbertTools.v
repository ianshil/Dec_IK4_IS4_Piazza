From Stdlib Require Import Lists.List Sorting.Permutation.
From PiazzaIS4 Require Export Foundations.Syntax.
From PiazzaIS4 Require Export IS4.Axiomatic.Consequence
  IS4.Axiomatic.AxiomaticLists IS4.Axiomatic.ModalConsequence.
Import ListNotations.

(** A syntactic implication calculus.  Every modal lifting below applies
    necessitation only to a theorem whose assumptions have been discharged. *)
Definition himpl (A B : formula) : Prop := hilbert (Imp A B).
Definition hequiv (A B : formula) : Prop := himpl A B /\ himpl B A.

Lemma himpl_intro : forall A B,
  consequence (fun X => X = A) B -> himpl A B.
Proof.
  intros A B H. apply consequence_empty, consequence_deduction.
  eapply consequence_monotone; [|exact H]. intros X HX. now right.
Qed.

Lemma himpl_use : forall Gamma A B,
  himpl A B -> consequence Gamma A -> consequence Gamma B.
Proof. intros Gamma A B HAB HA. exact (c_mp Gamma A B (c_theorem Gamma _ HAB) HA). Qed.

Lemma himpl_refl : forall A, himpl A A.
Proof. exact h_identity. Qed.

Lemma himpl_trans : forall A B C, himpl A B -> himpl B C -> himpl A C.
Proof.
  intros A B C HAB HBC. apply himpl_intro.
  eapply himpl_use; [exact HBC|]. eapply himpl_use; [exact HAB|].
  apply c_assume. reflexivity.
Qed.

Lemma hequiv_refl : forall A, hequiv A A.
Proof. intro A. split; apply himpl_refl. Qed.

Lemma hequiv_sym : forall A B, hequiv A B -> hequiv B A.
Proof. intros A B [H1 H2]. now split. Qed.

Lemma hequiv_trans : forall A B C, hequiv A B -> hequiv B C -> hequiv A C.
Proof. intros A B C [HAB HBA] [HBC HCB]. split; eauto using himpl_trans. Qed.

Lemma himpl_theorem : forall A B, hilbert B -> himpl A B.
Proof. intros A B H. apply himpl_intro. now apply c_theorem. Qed.

Lemma himpl_top : forall A, himpl A Top.
Proof. intro A. apply himpl_theorem, h_identity. Qed.

Lemma himpl_bot : forall A, himpl Bot A.
Proof. intro A. apply h_axiom, ax_bot. Qed.

Lemma himpl_and_left : forall A B, himpl (And A B) A.
Proof. intros. apply h_axiom, ax_and_left. Qed.

Lemma himpl_and_right : forall A B, himpl (And A B) B.
Proof. intros. apply h_axiom, ax_and_right. Qed.

Lemma himpl_and_intro : forall A B C,
  himpl A B -> himpl A C -> himpl A (And B C).
Proof.
  intros A B C HB HC. apply himpl_intro, c_and_intro.
  - eapply himpl_use; [exact HB|apply c_assume; reflexivity].
  - eapply himpl_use; [exact HC|apply c_assume; reflexivity].
Qed.

Lemma himpl_and : forall A A' B B',
  himpl A A' -> himpl B B' -> himpl (And A B) (And A' B').
Proof.
  intros A A' B B' HA HB. apply himpl_and_intro.
  - eapply himpl_trans; [apply himpl_and_left|exact HA].
  - eapply himpl_trans; [apply himpl_and_right|exact HB].
Qed.

Lemma hequiv_and : forall A A' B B',
  hequiv A A' -> hequiv B B' -> hequiv (And A B) (And A' B').
Proof. intros A A' B B' [HA HA'] [HB HB']. split; now apply himpl_and. Qed.

Lemma himpl_or_left : forall A B, himpl A (Or A B).
Proof. intros. apply h_axiom, ax_or_left. Qed.

Lemma himpl_or_right : forall A B, himpl B (Or A B).
Proof. intros. apply h_axiom, ax_or_right. Qed.

Lemma himpl_or_elim : forall A B C,
  himpl A C -> himpl B C -> himpl (Or A B) C.
Proof.
  intros A B C HA HB. apply himpl_intro.
  eapply c_or_elim; [apply c_assume; reflexivity| |].
  - eapply himpl_use; [exact HA|apply c_assume; now right].
  - eapply himpl_use; [exact HB|apply c_assume; now right].
Qed.

Lemma himpl_or : forall A A' B B',
  himpl A A' -> himpl B B' -> himpl (Or A B) (Or A' B').
Proof.
  intros A A' B B' HA HB. apply himpl_or_elim.
  - eapply himpl_trans; [exact HA|apply himpl_or_left].
  - eapply himpl_trans; [exact HB|apply himpl_or_right].
Qed.

Lemma hequiv_or : forall A A' B B',
  hequiv A A' -> hequiv B B' -> hequiv (Or A B) (Or A' B').
Proof. intros A A' B B' [HA HA'] [HB HB']. split; now apply himpl_or. Qed.

Lemma himpl_imp : forall A A' B B',
  himpl A' A -> himpl B B' -> himpl (Imp A B) (Imp A' B').
Proof.
  intros A A' B B' HA HB. apply himpl_intro, consequence_deduction.
  eapply himpl_use; [exact HB|]. eapply c_mp.
  - apply c_assume. left. reflexivity.
  - eapply himpl_use; [exact HA|apply c_assume; now right].
Qed.

Lemma hequiv_imp : forall A A' B B',
  hequiv A A' -> hequiv B B' -> hequiv (Imp A B) (Imp A' B').
Proof. intros A A' B B' [HA HA'] [HB HB']. split; now apply himpl_imp. Qed.

Lemma himpl_box : forall A B, himpl A B -> himpl (Box A) (Box B).
Proof.
  intros A B H. apply himpl_intro. eapply c_box_monotone; [exact H|].
  apply c_assume. reflexivity.
Qed.

Lemma himpl_diamond : forall A B, himpl A B -> himpl (Diamond A) (Diamond B).
Proof.
  intros A B H. apply himpl_intro. eapply c_diamond_monotone; [exact H|].
  apply c_assume. reflexivity.
Qed.

Lemma hequiv_box : forall A B, hequiv A B -> hequiv (Box A) (Box B).
Proof. intros A B [H1 H2]. split; now apply himpl_box. Qed.

Lemma hequiv_diamond : forall A B, hequiv A B -> hequiv (Diamond A) (Diamond B).
Proof. intros A B [H1 H2]. split; now apply himpl_diamond. Qed.

Lemma hequiv_and_comm : forall A B, hequiv (And A B) (And B A).
Proof. intros. split; apply himpl_and_intro; [apply himpl_and_right|apply himpl_and_left|apply himpl_and_right|apply himpl_and_left]. Qed.

Lemma hequiv_and_assoc : forall A B C,
  hequiv (And (And A B) C) (And A (And B C)).
Proof.
  intros A B C. split; apply himpl_intro; apply c_and_intro.
  - eapply c_and_left. eapply c_and_left. apply c_assume. reflexivity.
  - apply c_and_intro.
    + eapply c_and_right. eapply c_and_left. apply c_assume. reflexivity.
    + eapply c_and_right. apply c_assume. reflexivity.
  - apply c_and_intro.
    + eapply c_and_left. apply c_assume. reflexivity.
    + eapply c_and_left. eapply c_and_right. apply c_assume. reflexivity.
  - eapply c_and_right. eapply c_and_right. apply c_assume. reflexivity.
Qed.

Lemma hequiv_and_top : forall A, hequiv (And A Top) A.
Proof. intro A. split; [apply himpl_and_left|apply himpl_and_intro; [apply himpl_refl|apply himpl_top]]. Qed.

Lemma himpl_conj_member : forall xs A, In A xs -> himpl (conj xs) A.
Proof. exact hilbert_conj_member. Qed.

Lemma himpl_conj_intro : forall A xs,
  Forall (himpl A) xs -> himpl A (conj xs).
Proof.
  intros A xs H. apply himpl_intro, c_conj_intro. eapply Forall_impl; [|exact H].
  intros B HB. eapply himpl_use; [exact HB|apply c_assume; reflexivity].
Qed.

Lemma himpl_conj_incl : forall xs ys,
  (forall A, In A ys -> In A xs) -> himpl (conj xs) (conj ys).
Proof.
  intros xs ys H. apply himpl_conj_intro, Forall_forall. intros A HA.
  apply himpl_conj_member, H, HA.
Qed.

Lemma hequiv_conj_set : forall xs ys,
  (forall A, In A xs <-> In A ys) -> hequiv (conj xs) (conj ys).
Proof. intros xs ys H. split; apply himpl_conj_incl; intros A HA; now apply H. Qed.

Lemma hequiv_conj_permutation : forall xs ys,
  Permutation xs ys -> hequiv (conj xs) (conj ys).
Proof.
  intros xs ys H. apply hequiv_conj_set. intro A. split; intro HA.
  - eapply Permutation_in; eauto.
  - exact (Permutation_in A (Permutation_sym H) HA).
Qed.

Lemma himpl_conj : forall xs ys,
  Forall2 himpl xs ys -> himpl (conj xs) (conj ys).
Proof.
  intros xs ys H. induction H; simpl; [apply himpl_refl|now apply himpl_and].
Qed.

Lemma hequiv_conj : forall xs ys,
  Forall2 hequiv xs ys -> hequiv (conj xs) (conj ys).
Proof.
  intros xs ys H. induction H; simpl; [apply hequiv_refl|now apply hequiv_and].
Qed.

Lemma himpl_conj_map : forall (X : Type) (f g : X -> formula) xs,
  Forall (fun x => himpl (f x) (g x)) xs ->
  himpl (conj (map f xs)) (conj (map g xs)).
Proof.
  intros X f g xs H. induction H; simpl; [apply himpl_refl|now apply himpl_and].
Qed.

Lemma hequiv_conj_map : forall (X : Type) (f g : X -> formula) xs,
  Forall (fun x => hequiv (f x) (g x)) xs ->
  hequiv (conj (map f xs)) (conj (map g xs)).
Proof.
  intros X f g xs H. induction H; simpl; [apply hequiv_refl|now apply hequiv_and].
Qed.

Lemma hequiv_conj_app : forall xs ys,
  hequiv (conj (xs ++ ys)) (And (conj xs) (conj ys)).
Proof.
  intros xs ys. split.
  - apply himpl_and_intro; apply himpl_conj_incl; intros A HA;
      apply in_or_app; auto.
  - apply himpl_conj_intro, Forall_forall. intros A HA. apply in_app_or in HA.
    destruct HA as [HA|HA]; eapply himpl_trans;
      [apply himpl_and_left|now apply himpl_conj_member|apply himpl_and_right|now apply himpl_conj_member].
Qed.

Lemma himpl_diamond_and : forall A B,
  himpl (Diamond (And A B)) (And (Diamond A) (Diamond B)).
Proof.
  intros A B. apply himpl_and_intro; apply himpl_diamond;
    [apply himpl_and_left|apply himpl_and_right].
Qed.

Lemma hequiv_diamond_or : forall A B,
  hequiv (Diamond (Or A B)) (Or (Diamond A) (Diamond B)).
Proof.
  intros A B. split.
  - apply h_axiom, ax_diamond_or.
  - apply himpl_or_elim; apply himpl_diamond;
      [apply himpl_or_left|apply himpl_or_right].
Qed.

Lemma hequiv_box_and : forall A B,
  hequiv (Box (And A B)) (And (Box A) (Box B)).
Proof.
  intros A B. split.
  - apply himpl_and_intro; apply himpl_box;
      [apply himpl_and_left|apply himpl_and_right].
  - apply himpl_intro. eapply consequence_box_lift with
      (Gamma := fun X => X = A \/ X = B).
    + intros X [HX|HX]; subst X; [eapply c_and_left|eapply c_and_right];
        apply c_assume; reflexivity.
    + apply c_and_intro; apply c_assume; auto.
Qed.

Lemma hequiv_box_conj : forall xs,
  hequiv (Box (conj xs)) (conj (map Box xs)).
Proof.
  induction xs as [|A xs IH]; simpl.
  - split; [apply himpl_top|apply himpl_theorem, h_nec, h_identity].
  - eapply hequiv_trans; [apply hequiv_box_and|].
    apply hequiv_and; [apply hequiv_refl|exact IH].
Qed.

Lemma himpl_diamond_conj : forall xs,
  himpl (Diamond (conj xs)) (conj (map Diamond xs)).
Proof. intro xs. apply himpl_intro, c_diamond_conj, c_assume. reflexivity. Qed.

Lemma himpl_box_four : forall A, himpl (Box A) (Box (Box A)).
Proof. intro A. apply h_axiom, ax_box_four. Qed.

Lemma himpl_diamond_four : forall A, himpl (Diamond (Diamond A)) (Diamond A).
Proof. intro A. apply h_axiom, ax_diamond_four. Qed.

Lemma himpl_contract : forall A B, himpl (Imp A (Imp A B)) (Imp A B).
Proof.
  intros A B. apply himpl_intro, consequence_deduction.
  eapply c_mp; [|apply c_assume; now right]. eapply c_mp.
  - apply c_assume. left. reflexivity.
  - apply c_assume. now right.
Qed.

(** Fischer--Servi discharges a diamond guard.  Repeated intuitionistic
    assumptions contract before modal monotonicity is applied. *)
Lemma himpl_guarded_box_imp : forall E F,
  himpl (Imp (Diamond E) (Box (Imp E F))) (Box (Imp E F)).
Proof.
  intros E F. eapply himpl_trans.
  - apply h_axiom, ax_fischer_servi.
  - apply himpl_box, himpl_contract.
Qed.
