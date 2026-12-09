From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus IS4.Nested.NestedIdentity IS4.Nested.NestedStructural IS4.Nested.NestedWeakening
  IS4.Nested.NestedProofInduction IS4.Nested.CutReduction IS4.Nested.NestedAlignedCut.
Import ListNotations.

Lemma proof_cut_left_inclusion : forall A c Gamma Delta ts h,
  incl Gamma Delta -> provable_height h (cut_left A c Gamma ts) ->
  provable_height h (cut_left A c Delta ts).
Proof.
  intros A c Gamma Delta ts h H [d].
  exact (derivation_deep_input_inclusion (erase_context c) Gamma Delta (Some A)
    (map erase ts) h d H).
Qed.

Lemma cut_hypothesis_provable : forall A,
  (forall h k, AlignedCut A h k) -> forall c Gamma o ts,
  provable (cut_left A c Gamma ts) -> provable (fill c (Node (A :: Gamma) o ts)) ->
  provable (fill c (Node Gamma o ts)).
Proof.
  intros A H c Gamma o ts [h [d]] [k [e]].
  exact (aligned_cut_at A h k (H h k) c Gamma o ts d e).
Qed.

Lemma cut_below_at : forall A n h k,
  AlignedCutBelow A n -> h + k < n -> CutAt A h k.
Proof. intros A n h k H Hlt. apply aligned_cut_at. now apply H. Qed.

Lemma proof_cut_right_prefix : forall A Delta c Gamma o ts h,
  provable_height h (fill c (Node (Delta ++ A :: Gamma) o ts)) ->
  provable_height h (fill c (Node (A :: Delta ++ Gamma) o ts)).
Proof.
  intros A Delta c Gamma o ts h H.
  eapply provable_height_display; [|exact H].
  apply display_inside, display_inputs. intro B. rewrite in_app_iff. simpl.
  rewrite in_app_iff. tauto.
Qed.

(** The principal formula is retained in the right premise. The first
    recursive call removes this retained occurrence at smaller height. *)
Theorem cut_retained_principal_and : forall A B h ha hb k,
  (forall i j, AlignedCut A i j) -> (forall i j, AlignedCut B i j) ->
  AlignedCutBelow (And A B) (h + S k) -> forall c Gamma o ts,
  provable_height h (cut_left (And A B) c Gamma ts) ->
  provable_height ha (cut_left A c Gamma ts) ->
  provable_height hb (cut_left B c Gamma ts) ->
  provable_height k (fill c (Node (A :: B :: And A B :: Gamma) o ts)) ->
  provable (fill c (Node Gamma o ts)).
Proof.
  intros A B h ha hb k HA HB HI c Gamma o ts d da db e.
  assert (dw : provable_height h (cut_left (And A B) c (A :: B :: Gamma) ts)).
  { eapply proof_cut_left_inclusion; [|exact d]. intros X HX. right. now right. }
  pose proof (proof_cut_right_prefix (And A B) [A; B] c Gamma o ts k e) as ew.
  assert (PAB : provable (fill c (Node (A :: B :: Gamma) o ts))).
  { destruct dw as [dw], ew as [ew].
    exact (cut_below_at _ _ h k HI ltac:(lia) c (A :: B :: Gamma) o ts dw ew). }
  assert (daw : provable_height ha (cut_left A c (B :: Gamma) ts)).
  { eapply proof_cut_left_inclusion; [|exact da]. intros X HX. now right. }
  assert (PB : provable (fill c (Node (B :: Gamma) o ts))).
  { eapply (cut_hypothesis_provable A HA); [exists ha; exact daw |exact PAB]. }
  eapply (cut_hypothesis_provable B HB); [exists hb; exact db |exact PB].
Qed.

Theorem cut_retained_principal_or_left : forall A B h ha k,
  (forall i j, AlignedCut A i j) ->
  AlignedCutBelow (Or A B) (h + S k) -> forall c Gamma o ts,
  provable_height h (cut_left (Or A B) c Gamma ts) ->
  provable_height ha (cut_left A c Gamma ts) ->
  provable_height k (fill c (Node (A :: Or A B :: Gamma) o ts)) ->
  provable (fill c (Node Gamma o ts)).
Proof.
  intros A B h ha k HA HI c Gamma o ts d da e.
  assert (dw : provable_height h (cut_left (Or A B) c (A :: Gamma) ts)).
  { eapply proof_cut_left_inclusion; [|exact d]. intros X HX. now right. }
  pose proof (proof_cut_right_prefix (Or A B) [A] c Gamma o ts k e) as ew.
  assert (PA : provable (fill c (Node (A :: Gamma) o ts))).
  { destruct dw as [dw], ew as [ew].
    exact (cut_below_at _ _ h k HI ltac:(lia) c (A :: Gamma) o ts dw ew). }
  eapply (cut_hypothesis_provable A HA); [exists ha; exact da |exact PA].
Qed.

Theorem cut_retained_principal_or_right : forall A B h hb k,
  (forall i j, AlignedCut B i j) ->
  AlignedCutBelow (Or A B) (h + S k) -> forall c Gamma o ts,
  provable_height h (cut_left (Or A B) c Gamma ts) ->
  provable_height hb (cut_left B c Gamma ts) ->
  provable_height k (fill c (Node (B :: Or A B :: Gamma) o ts)) ->
  provable (fill c (Node Gamma o ts)).
Proof.
  intros A B h hb k HB HI c Gamma o ts d db e.
  assert (dw : provable_height h (cut_left (Or A B) c (B :: Gamma) ts)).
  { eapply proof_cut_left_inclusion; [|exact d]. intros X HX. now right. }
  pose proof (proof_cut_right_prefix (Or A B) [B] c Gamma o ts k e) as ew.
  assert (PB : provable (fill c (Node (B :: Gamma) o ts))).
  { destruct dw as [dw], ew as [ew].
    exact (cut_below_at _ _ h k HI ltac:(lia) c (B :: Gamma) o ts dw ew). }
  eapply (cut_hypothesis_provable B HB); [exists hb; exact db |exact PB].
Qed.

Theorem cut_retained_principal_imp : forall A B h hab k l,
  (forall i j, AlignedCut A i j) -> (forall i j, AlignedCut B i j) ->
  AlignedCutBelow (Imp A B) (h + S (Nat.max k l)) -> forall c Gamma o ts,
  provable_height h (cut_left (Imp A B) c Gamma ts) ->
  provable_height hab (cut_left B c (A :: Gamma) ts) ->
  provable_height k (cut_left A c (Imp A B :: Gamma) ts) ->
  provable_height l (fill c (Node (B :: Imp A B :: Gamma) o ts)) ->
  provable (fill c (Node Gamma o ts)).
Proof.
  intros A B h hab k l HA HB HI c Gamma o ts d dab e f.
  assert (PA : provable (cut_left A c Gamma ts)).
  { destruct d as [d], e as [e].
    apply (cut_below_at _ _ h k HI ltac:(lia)
      (erase_context c) Gamma (Some A) (map erase ts)); [|exact e].
    rewrite cut_left_twice. exact d. }
  assert (PB : provable (cut_left B c Gamma ts)).
  { apply (cut_hypothesis_provable A HA (erase_context c) Gamma (Some B) (map erase ts)).
    - rewrite cut_left_twice. exact PA.
    - exists hab. exact dab. }
  assert (dw : provable_height h (cut_left (Imp A B) c (B :: Gamma) ts)).
  { eapply proof_cut_left_inclusion; [|exact d]. intros X HX. now right. }
  pose proof (proof_cut_right_prefix (Imp A B) [B] c Gamma o ts l f) as fw.
  assert (PC : provable (fill c (Node (B :: Gamma) o ts))).
  { destruct dw as [dw], fw as [fw].
    exact (cut_below_at _ _ h l HI ltac:(lia) c (B :: Gamma) o ts dw fw). }
  exact (cut_hypothesis_provable B HB c Gamma o ts PB PC).
Qed.
