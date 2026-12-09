From Stdlib Require Import Lists.List Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus IS4.Nested.NestedSimulation IS4.Nested.NestedSimulationProof.
Import ListNotations.

Lemma shift_forall2_member : forall ts us,
  Forall2 tree_simulation ts us -> forall s, In s ts ->
  exists t, In t us /\ tree_simulation s t.
Proof.
  intros ts us H. induction H; intros s Hs; simpl in Hs; [contradiction |].
  destruct Hs as [<- |Hs].
  - exists y. split; [now left |exact H].
  - destruct (IHForall2 s Hs) as [t [Ht Hst]]. exists t. split; [now right |exact Hst].
Qed.

Lemma shift_simulation_childwise : forall Gamma Delta o p ts us,
  incl Gamma Delta -> (forall A, o = Some A -> p = Some A) ->
  Forall2 tree_simulation ts us ->
  tree_simulation (Node Gamma o ts) (Node Delta p us).
Proof.
  intros Gamma Delta o p ts us Hi Ho Hts. constructor; auto.
  apply Forall_forall. intros s Hs.
  destruct (shift_forall2_member ts us Hts s Hs) as [t [Ht Hst]].
  apply in_split in Ht. destruct Ht as [before [after ->]].
  exists (Under Delta p before Hole after), t. repeat split; auto using reflexive_context_all.
Qed.

Lemma shift_simulation_refl : forall t, tree_simulation t t.
Proof.
  fix IH 1. intros [Gamma o ts]. apply shift_simulation_childwise;
    [apply incl_refl |congruence |].
  induction ts; constructor; auto.
Qed.

Lemma shift_simulation_children_refl : forall ts, Forall2 tree_simulation ts ts.
Proof. induction ts; constructor; auto using shift_simulation_refl. Qed.

Lemma shift_simulation_inside : forall c s t,
  tree_simulation s t -> tree_simulation (fill c s) (fill c t).
Proof.
  induction c as [|Gamma o before c IH after]; intros s t H; simpl; [exact H |].
  apply shift_simulation_childwise; [apply incl_refl |congruence |].
  apply Forall2_app; [apply shift_simulation_children_refl |].
  constructor; [now apply IH |apply shift_simulation_children_refl].
Qed.

(** Root merge is the operation used in the admissible subtree-shift rule.
    The unique-output condition below ensures that its two arguments cannot
    both carry an output at their roots. *)
Definition merge_roots (s t : tree) : tree :=
  match s, t with
  | Node Gamma o ts, Node Delta p us =>
      Node (Gamma ++ Delta) (match o with Some A => Some A |None => p end) (ts ++ us)
  end.

Lemma shift_simulation_merge_source : forall s t, tree_simulation s (merge_roots s t).
Proof.
  intros [Gamma o ts] [Delta p us]. simpl. constructor.
  - intros A HA. apply in_or_app. now left.
  - intros A ->. reflexivity.
  - apply Forall_forall. intros s Hs. apply in_split in Hs.
    destruct Hs as [before [after ->]].
    exists (Under (Gamma ++ Delta) (match o with Some A => Some A |None => p end)
      before Hole (after ++ us)), s. split; [apply reflexive_context_all |].
    split; [simpl; now rewrite <- app_assoc |apply shift_simulation_refl].
Qed.

Lemma shift_simulation_merge_target : forall s t,
  outputs s + outputs t <= 1 -> tree_simulation t (merge_roots s t).
Proof.
  intros [Gamma o ts] [Delta p us] HF. simpl. constructor.
  - intros A HA. apply in_or_app. now right.
  - intros A Hp. subst p. destruct o; [simpl in HF; lia |reflexivity].
  - apply Forall_forall. intros s Hs. apply in_split in Hs.
    destruct Hs as [before [after ->]].
    exists (Under (Gamma ++ Delta) (match o with Some A => Some A |None => p end)
      (ts ++ before) Hole after), s. split; [apply reflexive_context_all |].
    split; [simpl; now rewrite <- app_assoc |apply shift_simulation_refl].
Qed.

Lemma shift_merge_outputs : forall s t,
  outputs s + outputs t <= 1 -> outputs (merge_roots s t) = outputs s + outputs t.
Proof.
  intros [Gamma o ts] [Delta p us] HF. simpl in *.
  rewrite fold_right_app, (fold_plus outputs ts
    (fold_right (fun t n => outputs t + n) 0 us)).
  destruct o, p; simpl in *; lia.
Qed.

Lemma shift_add_source_child : forall Gamma o ts t s path u,
  tree_simulation (Node Gamma o ts) t -> reflexive_context path ->
  t = fill path u -> tree_simulation s u ->
  tree_simulation (Node Gamma o (s :: ts)) t.
Proof.
  intros Gamma o ts t s path u Hsim Hpath Heq Hsu.
  inversion Hsim; subst. constructor; auto. constructor; [|assumption].
  exists path, u. auto.
Qed.

Theorem nested_shift_simulation : forall outer Gamma o ts s path t,
  reflexive_context path -> Node Gamma o ts = fill path t ->
  full (fill outer (Node Gamma o (s :: ts))) ->
  tree_simulation (fill outer (Node Gamma o (s :: ts)))
    (fill outer (fill path (merge_roots s t))).
Proof.
  intros outer Gamma o ts s path t Hpath E HF.
  assert (Hsum : outputs s + outputs t <= 1).
  { unfold full in HF. rewrite outputs_fill in HF.
    assert (Hbase : outputs (Node Gamma o ts) = outputs (fill path t)) by now rewrite E.
    rewrite outputs_fill in Hbase. simpl in HF, Hbase. lia. }
  apply shift_simulation_inside. eapply shift_add_source_child.
  - rewrite E. apply shift_simulation_inside, shift_simulation_merge_target, Hsum.
  - exact Hpath.
  - reflexivity.
  - apply shift_simulation_merge_source.
Qed.

Theorem nested_shift_full : forall outer Gamma o ts s path t,
  Node Gamma o ts = fill path t ->
  full (fill outer (Node Gamma o (s :: ts))) ->
  full (fill outer (fill path (merge_roots s t))).
Proof.
  intros outer Gamma o ts s path t E HF.
  unfold full in *. rewrite outputs_fill in HF |- *.
  assert (Hbase : outputs (Node Gamma o ts) = outputs (fill path t)) by now rewrite E.
  rewrite (outputs_fill path t) in Hbase.
  rewrite (outputs_fill path (merge_roots s t)).
  assert (Hsum : outputs s + outputs t <= 1) by (simpl in HF, Hbase; lia).
  rewrite shift_merge_outputs by exact Hsum. simpl in HF, Hbase. lia.
Qed.

Theorem derivation_subtree_shift : forall outer Gamma o ts s path t h,
  reflexive_context path -> Node Gamma o ts = fill path t ->
  derivation (fill outer (Node Gamma o (s :: ts))) h ->
  inhabited (derivation (fill outer (fill path (merge_roots s t))) h).
Proof.
  intros outer Gamma o ts s path t h Hpath E d.
  eapply derivation_simulation; [exact d | |].
  - eapply nested_shift_simulation; [exact Hpath |exact E |].
    exact (derivation_full _ _ d).
  - eapply nested_shift_full; [exact E |]. exact (derivation_full _ _ d).
Qed.

Corollary provable_subtree_shift : forall outer Gamma o ts s path t,
  reflexive_context path -> Node Gamma o ts = fill path t ->
  provable (fill outer (Node Gamma o (s :: ts))) ->
  provable (fill outer (fill path (merge_roots s t))).
Proof.
  intros outer Gamma o ts s path t Hpath E [h [d]]. exists h.
  exact (derivation_subtree_shift outer Gamma o ts s path t h Hpath E d).
Qed.

Corollary derivation_output_leaf_shift : forall outer Gamma ts A path t h,
  reflexive_context path -> Node Gamma None ts = fill path t ->
  derivation (fill outer (Node Gamma None (formula_sequent A :: ts))) h ->
  inhabited (derivation (fill outer (fill path (put_output A t))) h).
Proof.
  intros outer Gamma ts A path t h Hpath E d.
  replace (put_output A t) with (merge_roots (formula_sequent A) t)
    by (destruct t; reflexivity).
  exact (derivation_subtree_shift outer Gamma None ts (formula_sequent A) path t h Hpath E d).
Qed.

Corollary derivation_input_leaf_shift : forall outer Gamma o ts A path t h,
  reflexive_context path -> Node Gamma o ts = fill path t ->
  derivation (fill outer (Node Gamma o (input_leaf [A] :: ts))) h ->
  inhabited (derivation (fill outer (fill path (add_input A t))) h).
Proof.
  intros outer Gamma o ts A path t h Hpath E d.
  replace (add_input A t) with (merge_roots (input_leaf [A]) t)
    by (destruct t; reflexivity).
  exact (derivation_subtree_shift outer Gamma o ts (input_leaf [A]) path t h Hpath E d).
Qed.

Lemma sibling_contraction_simulation : forall c Gamma o ts t,
  tree_simulation (fill c (Node Gamma o (t :: t :: ts)))
    (fill c (Node Gamma o (t :: ts))).
Proof.
  intros c Gamma o ts t. apply shift_simulation_inside.
  eapply shift_add_source_child with (path := Under Gamma o [] Hole ts) (u := t).
  - apply shift_simulation_refl.
  - apply reflexive_context_all.
  - reflexivity.
  - apply shift_simulation_refl.
Qed.

Theorem derivation_sibling_contraction : forall c Gamma o ts t h,
  derivation (fill c (Node Gamma o (t :: t :: ts))) h ->
  inhabited (derivation (fill c (Node Gamma o (t :: ts))) h).
Proof.
  intros c Gamma o ts t h d.
  eapply derivation_simulation; [exact d |apply sibling_contraction_simulation |].
  pose proof (derivation_full _ _ d) as HF. unfold full in *.
  rewrite (outputs_fill c (Node Gamma o (t :: t :: ts))) in HF.
  rewrite (outputs_fill c (Node Gamma o (t :: ts))). simpl in *. lia.
Qed.
