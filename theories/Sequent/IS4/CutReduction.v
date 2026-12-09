From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus IS4.Nested.NestedIdentity IS4.Nested.NestedStructural IS4.Nested.NestedOccurrences.
Import ListNotations.

(** The cut schema of Lyon, Theorem 4.6, specialised to Piazza's calculus.
    These definitions state obligations; they do not postulate proofs. *)
Definition cut_left A c Gamma ts :=
  fill (erase_context c) (Node Gamma (Some A) (map erase ts)).

Definition CutAt A h k : Prop := forall c Gamma o ts,
  derivation (cut_left A c Gamma ts) h ->
  derivation (fill c (Node (A :: Gamma) o ts)) k ->
  provable (fill c (Node Gamma o ts)).

Definition CutAdmissible A : Prop := forall h k, CutAt A h k.
Definition NestedCutAdmissibility : Prop := forall A, CutAdmissible A.

Lemma cut_left_full : forall A c Gamma ts, full (cut_left A c Gamma ts).
Proof.
  intros. unfold cut_left, full. rewrite outputs_erased_context. simpl.
  now rewrite outputs_erased_children.
Qed.

Lemma erase_twice : forall t, erase (erase t) = erase t.
Proof. intro t. apply erase_free, erase_output_free. Qed.

Lemma erase_children_twice : forall ts, map erase (map erase ts) = map erase ts.
Proof. intro ts. rewrite map_map. apply map_ext. exact erase_twice. Qed.

Lemma erase_context_twice : forall c,
  erase_context (erase_context c) = erase_context c.
Proof.
  intro c. apply erase_free_context. unfold free_context, output_free.
  rewrite outputs_erased_context. reflexivity.
Qed.

Lemma cut_left_erased : forall A c Gamma o ts,
  erase (cut_left A c Gamma ts) = erase (fill c (Node Gamma o ts)).
Proof.
  intros. unfold cut_left. rewrite !erase_fill. simpl.
  now rewrite erase_context_twice, erase_children_twice.
Qed.

Lemma cut_left_twice : forall A c Gamma ts,
  cut_left A (erase_context c) Gamma (map erase ts) = cut_left A c Gamma ts.
Proof. intros. unfold cut_left. now rewrite erase_context_twice, erase_children_twice. Qed.

Lemma cut_conclusion_full : forall A c Gamma o ts,
  full (fill c (Node (A :: Gamma) o ts)) -> full (fill c (Node Gamma o ts)).
Proof.
  intros. eapply full_replace with (s := Node (A :: Gamma) o ts); eauto.
Qed.

(** An input already in the side set requires only a display change. *)
Theorem cut_member : forall A h k c Gamma o ts,
  In A Gamma -> derivation (cut_left A c Gamma ts) h ->
  derivation (fill c (Node (A :: Gamma) o ts)) k ->
  derivation (fill c (Node Gamma o ts)) k.
Proof.
  intros A h k c Gamma o ts HA d e. eapply derivation_change_display;
    [exact e |now apply display_input_member].
Defined.

Lemma cut_left_identity : forall A c Gamma ts,
  has_identity (cut_left A c Gamma ts) -> In A Gamma.
Proof.
  intros A c Gamma ts H. unfold cut_left, has_identity in H.
  rewrite some_node_fill in H. destruct H as [H |H].
  - exfalso. assert (has_identity (fill (erase_context c) (input_leaf []))) as HH.
    { unfold has_identity. rewrite some_node_fill. now left. }
    apply has_identity_positive in HH. rewrite outputs_erased_context in HH.
    simpl in HH. lia.
  - rewrite some_node_node in H. destruct H as [H |H]; [exact H |].
    apply Exists_exists in H. destruct H as [t [Ht HtId]].
    apply in_map_iff in Ht. destruct Ht as [s [E Hs]]. subst t.
    apply has_identity_positive in HtId.
    pose proof (erase_output_free s). unfold output_free in H. lia.
Qed.

(** All left-initial cut cases, including initial rules hidden by arbitrary
    display changes. No cut induction hypothesis is needed. *)
Theorem cut_initial_left : forall A k, CutAt A 0 k.
Proof.
  intros A k c Gamma o ts d e. inversion d; subst.
  match goal with Hr : rule _ _ [] |- _ =>
    destruct (initial_occurrence _ _ Hr) as [HB |HI]
  end.
  - apply bottom_occurrence_provable.
    + apply (proj1 (has_bottom_erase _)). rewrite <- (cut_left_erased A c Gamma o ts).
      now apply (proj2 (has_bottom_erase _)).
    + eapply cut_conclusion_full, derivation_full. exact e.
  - exists k. constructor. exact (cut_member A 0 k c Gamma o ts
      (cut_left_identity A c Gamma ts HI) d e).
Qed.

Lemma cut_left_at_output : forall A c Gamma ts,
  full (fill c (Node Gamma (Some A) ts)) ->
  cut_left A c Gamma ts = fill c (Node Gamma (Some A) ts).
Proof.
  intros A c Gamma ts HF. unfold full in HF.
  rewrite outputs_fill in HF. simpl outputs in HF.
  unfold cut_left. rewrite erase_free_context by
    (unfold free_context, output_free; lia).
  rewrite erased_children_free by lia. reflexivity.
Qed.

(** All right-initial cases except a principal bottom input. That remaining
    case requires replacing a bottom output at an arbitrary other node. *)
Theorem cut_initial_right_nonbottom : forall A h, A <> Bot -> CutAt A h 0.
Proof.
  intros A h HA c Gamma o ts d e.
  assert (HF : full (fill c (Node Gamma o ts))).
  { eapply cut_conclusion_full, derivation_full. exact e. }
  inversion e; subst.
  match goal with Hr : rule _ _ [] |- _ =>
    destruct (initial_occurrence _ _ Hr) as [HB |HI]
  end.
  - apply bottom_occurrence_provable; [|exact HF].
    unfold has_bottom in *. rewrite some_node_fill in *.
    destruct HB as [HB |HB]; [now left |right].
    rewrite some_node_node in *. simpl in HB. intuition congruence.
  - unfold has_identity in HI. rewrite some_node_fill in HI.
    destruct HI as [HI |HI].
    + apply identity_occurrence_provable; [|exact HF].
      unfold has_identity. rewrite some_node_fill. now left.
    + rewrite some_node_node in HI. destruct HI as [HI |HI].
      * destruct o as [B|]; [|contradiction]. simpl in HI.
        destruct HI as [E |HI].
        -- subst B. rewrite <- (cut_left_at_output A c Gamma ts HF).
           exists h. now constructor.
        -- now apply nested_identity.
      * apply identity_occurrence_provable; [|exact HF].
        unfold has_identity. rewrite some_node_fill. right.
        rewrite some_node_node. now right.
Qed.

Lemma cut_from_provable : forall A, CutAdmissible A -> forall c Gamma o ts,
  provable (cut_left A c Gamma ts) ->
  provable (fill c (Node (A :: Gamma) o ts)) ->
  provable (fill c (Node Gamma o ts)).
Proof. intros A H c Gamma o ts [h [d]] [k [e]]. exact (H h k c Gamma o ts d e). Qed.

(** Principal disjunction reductions. The hypotheses are the recursive
    calls on proper subformulas, not assumptions of the global theorem. *)
Theorem cut_principal_or_left : forall A B h k l,
  CutAdmissible A -> forall c Gamma o ts,
  derivation (cut_left A c Gamma ts) h ->
  derivation (fill c (Node (A :: Gamma) o ts)) k ->
  derivation (fill c (Node (B :: Gamma) o ts)) l ->
  provable (fill c (Node Gamma o ts)).
Proof. intros A B h k l HA c Gamma o ts d e f. exact (HA h k c Gamma o ts d e). Qed.

Theorem cut_principal_or_right : forall A B h k l,
  CutAdmissible B -> forall c Gamma o ts,
  derivation (cut_left B c Gamma ts) h ->
  derivation (fill c (Node (A :: Gamma) o ts)) k ->
  derivation (fill c (Node (B :: Gamma) o ts)) l ->
  provable (fill c (Node Gamma o ts)).
Proof. intros A B h k l HB c Gamma o ts d e f. exact (HB h l c Gamma o ts d f). Qed.

(** Principal implication reduction. The first recursive call retains the
    cut formula but strictly decreases the sum of proof heights. The two
    subsequent calls cut on A and B and may have arbitrary heights. *)
Theorem cut_principal_imp : forall A B h k l,
  CutAdmissible A -> CutAdmissible B ->
  (forall i j, i + j < S h + S (Nat.max k l) -> CutAt (Imp A B) i j) ->
  forall c Gamma o ts,
  derivation (cut_left B c (A :: Gamma) ts) h ->
  derivation (cut_left A c (Imp A B :: Gamma) ts) k ->
  derivation (fill c (Node (B :: Gamma) o ts)) l ->
  provable (fill c (Node Gamma o ts)).
Proof.
  intros A B h k l HA HB HI c Gamma o ts d e f.
  assert (dimp : derivation (cut_left (Imp A B) c Gamma ts) (S h)).
  { eapply d_unary; [|exact d]. apply rule_of_raw; [apply r_imp_output |apply cut_left_full]. }
  assert (PA : provable (cut_left A c Gamma ts)).
  { apply (HI (S h) k ltac:(lia) (erase_context c) Gamma (Some A) (map erase ts)).
    - rewrite cut_left_twice. exact dimp.
    - exact e. }
  assert (PB : provable (cut_left B c Gamma ts)).
  { apply (cut_from_provable A HA (erase_context c) Gamma (Some B) (map erase ts)).
    - rewrite cut_left_twice. exact PA.
    - exists h. now constructor. }
  apply (cut_from_provable B HB c Gamma o ts PB). exists l. now constructor.
Qed.

(** Principal conjunction reduction at the root. Root weakening suffices
    for this instance; arbitrary-depth conjunction needs deep weakening. *)
Theorem cut_principal_and_root : forall A B h k l,
  CutAdmissible A -> CutAdmissible B -> forall Gamma o ts,
  derivation (cut_left A Hole Gamma ts) h ->
  derivation (cut_left B Hole Gamma ts) k ->
  derivation (Node (A :: B :: Gamma) o ts) l ->
  provable (Node Gamma o ts).
Proof.
  intros A B h k l HA HB Gamma o ts d e f.
  assert (dA : derivation (cut_left A Hole (B :: Gamma) ts) h).
  { pose proof (derivation_extend_root _ _ d [B] [] eq_refl) as dw.
    eapply derivation_change_display; [exact dw |].
    unfold cut_left, extend_root. simpl. rewrite app_nil_r.
    apply display_inputs. intro X. rewrite in_app_iff. simpl. intuition congruence. }
  pose proof (HA h l Hole (B :: Gamma) o ts dA f) as PB.
  apply (cut_from_provable B HB Hole Gamma o ts); [exists k; now constructor |exact PB].
Qed.

(** The principal box reduction AFTER its two structural preparations.
    [dw] must be produced by height-preserving deep input weakening;
    [ds] must be produced by shifting the fresh box-output child to the
    propagation target. Neither preparation is asserted admissible here.
    [path] starts below a child edge, so the full propagation path is
    nonempty even when [path = Hole]. *)
Theorem cut_principal_box_prepared : forall A h k,
  CutAdmissible A ->
  (forall i j, i + j < S h + S k -> CutAt (Box A) i j) ->
  forall c Gamma o before path after Delta ot ts,
  derivation (cut_left (Box A) c Gamma
    (before ++ fill path (Node (A :: Delta) ot ts) :: after)) (S h) ->
  derivation (fill c (Node (Box A :: Gamma) o
    (before ++ fill path (Node (A :: Delta) ot ts) :: after))) k ->
  derivation (cut_left A (compose c (Under Gamma o before path after)) Delta ts) h ->
  provable (fill c (Node Gamma o
    (before ++ fill path (Node Delta ot ts) :: after))).
Proof.
  intros A h k HA HI c Gamma o before path after Delta ot ts dw dp ds.
  pose proof (HI (S h) k ltac:(lia) c Gamma o
    (before ++ fill path (Node (A :: Delta) ot ts) :: after) dw dp) as P.
  change (provable (fill c (fill (Under Gamma o before path after) (Node Delta ot ts)))).
  rewrite <- fill_compose.
  apply (cut_from_provable A HA (compose c (Under Gamma o before path after)) Delta ot ts).
  - exists h. now constructor.
  - rewrite fill_compose. exact P.
Qed.
