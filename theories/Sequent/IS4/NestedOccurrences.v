From Stdlib Require Import Lists.List Sorting.Permutation Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus IS4.Nested.NestedIdentity IS4.Nested.NestedStructural.
Import ListNotations.

(** Occurrences at individual nodes, invariant under the existing display
    equivalence. Sibling occurrences are not identified or contracted. *)
Fixpoint some_node (P : list formula -> option formula -> Prop) (t : tree) {struct t} : Prop :=
  match t with
  | Node Gamma o ts => P Gamma o \/ fold_right (fun t R => some_node P t \/ R) False ts
  end.

Lemma fold_exists : forall (P : tree -> Prop) ts,
  fold_right (fun t R => P t \/ R) False ts <-> Exists P ts.
Proof. intros P ts. induction ts; simpl; [split; [tauto |intro H; inversion H] |].
  rewrite Exists_cons, IHts. reflexivity. Qed.

Lemma some_node_node : forall P Gamma o ts,
  some_node P (Node Gamma o ts) <-> P Gamma o \/ Exists (some_node P) ts.
Proof. intros. simpl. now rewrite fold_exists. Qed.

Fixpoint some_context (P : list formula -> option formula -> Prop) c : Prop :=
  match c with
  | Hole => False
  | Under Gamma o before inner after =>
      P Gamma o \/ Exists (some_node P) before \/ some_context P inner \/
        Exists (some_node P) after
  end.

Lemma some_node_fill : forall P c t,
  some_node P (fill c t) <-> some_context P c \/ some_node P t.
Proof.
  intros P c. induction c; intro t; cbn [fill some_context]; [tauto |].
  rewrite some_node_node.
  rewrite Exists_app, Exists_cons, IHc. tauto.
Qed.

Lemma some_node_display : forall P,
  (forall Gamma Delta o, same_inputs Gamma Delta -> (P Gamma o <-> P Delta o)) ->
  forall s t, display s t -> (some_node P s <-> some_node P t).
Proof.
  intros P HP s t H. induction H; try tauto.
  - rewrite !some_node_node, (HP Gamma Delta o H). tauto.
  - rewrite !some_node_node, !Exists_exists. split; intros [H0 |[x [Hx H0]]]; auto;
      right; exists x; split; auto.
    + eapply Permutation_in; eauto.
    + eapply Permutation_in; [apply Permutation_sym; exact H |exact Hx].
  - rewrite !some_node_fill, IHdisplay. reflexivity.
Qed.

Lemma nested_induction_member : forall (P : tree -> Prop) ts,
  list_all@{Prop; _ _} tree P ts -> forall t, In t ts -> P t.
Proof.
  intros P ts H. induction H; intros t Ht; simpl in Ht; [contradiction |].
  destruct Ht; subst; auto.
Qed.

Lemma some_node_focus : forall P t,
  some_node P t -> exists c Gamma o ts,
    t = fill c (Node Gamma o ts) /\ P Gamma o.
Proof.
  intros P. induction t as [Gamma o ts IH]. rewrite some_node_node. intros [H |H].
  - exists Hole, Gamma, o, ts. auto.
  - apply Exists_exists in H. destruct H as [t [Ht H]].
    destruct (nested_induction_member _ _ IH t Ht H) as [c [Delta [o' [us [E HP]]]]].
    apply in_split in Ht. destruct Ht as [before [after Et]]. subst ts.
    exists (Under Gamma o before c after), Delta, o', us. simpl. now rewrite <- E.
Qed.

Definition has_bottom := some_node (fun Gamma _ => In Bot Gamma).
Definition has_identity := some_node
  (fun Gamma o => match o with None => False | Some A => In A Gamma end).

Lemma has_bottom_display : forall s t, display s t -> (has_bottom s <-> has_bottom t).
Proof. apply some_node_display. intros Gamma Delta o H. apply H. Qed.

Lemma has_identity_display : forall s t, display s t -> (has_identity s <-> has_identity t).
Proof. apply some_node_display. intros Gamma Delta [A|] H; [apply H |tauto]. Qed.

Lemma bottom_occurrence_provable : forall t, has_bottom t -> full t -> provable t.
Proof.
  intros t H HF. destruct (some_node_focus _ _ H) as [c [Gamma [o [ts [E HB]]]]].
  subst t. eapply provable_display; [apply display_input_member; exact HB |].
  eapply provable_initial; [apply r_bot |].
  eapply full_replace with (s := Node Gamma o ts); [reflexivity |exact HF].
Qed.

Lemma identity_occurrence_provable : forall t, has_identity t -> full t -> provable t.
Proof.
  intros t H HF. destruct (some_node_focus _ _ H) as [c [Gamma [o [ts [E HA]]]]].
  destruct o as [A|]; [|contradiction]. subst t. now apply nested_identity.
Qed.

Lemma has_bottom_erase : forall t, has_bottom (erase t) <-> has_bottom t.
Proof.
  induction t as [Gamma o ts IH]. unfold has_bottom in *.
  cbn [erase]. rewrite !some_node_node.
  assert (E : Exists (some_node (fun Gamma _ => In Bot Gamma)) (map erase ts) <->
    Exists (some_node (fun Gamma _ => In Bot Gamma)) ts).
  { induction ts; simpl; [split; intro H; inversion H |]. inversion IH; subst.
    rewrite !Exists_cons. tauto. }
  rewrite E. reflexivity.
Qed.

Lemma has_identity_positive : forall t, has_identity t -> 0 < outputs t.
Proof.
  induction t as [Gamma o ts IH]. unfold has_identity. rewrite some_node_node.
  simpl outputs. intros [H |H].
  - destruct o; [simpl; lia |contradiction].
  - assert (0 < fold_right (fun t n => outputs t + n) 0 ts); [|lia].
    apply Exists_exists in H. destruct H as [t [Ht H]].
    pose proof (nested_induction_member _ _ IH t Ht H) as Hpos.
    apply in_split in Ht. destruct Ht as [before [after E]]. subst ts.
    rewrite fold_right_app. simpl. rewrite fold_plus. lia.
Qed.

Lemma initial_occurrence : forall r C, rule r C [] -> has_bottom C \/ has_identity C.
Proof.
  intros r C H. inversion H as [r' C' Ps C0 Ps0 Hr HC HP HF HFs]; subst.
  inversion HP; subst. inversion Hr; subst.
  - right. apply (proj1 (has_identity_display _ _ HC)).
    unfold has_identity. rewrite some_node_fill. right. simpl. auto.
  - left. apply (proj1 (has_bottom_display _ _ HC)).
    unfold has_bottom. rewrite some_node_fill. right. simpl. auto.
Qed.
