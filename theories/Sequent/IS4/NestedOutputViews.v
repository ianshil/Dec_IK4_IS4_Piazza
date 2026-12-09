From Stdlib Require Import Lists.List Sorting.Permutation Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus IS4.Nested.NestedStructural IS4.Nested.NestedOccurrences.
Import ListNotations.

(** These operations act at every output marker. On the full sequents of
    the calculus there is exactly one such marker. *)
Fixpoint output_replace B t :=
  match t with Node Gamma o ts =>
    Node Gamma (match o with None => None |Some _ => Some B end)
      (map (output_replace B) ts)
  end.

Fixpoint output_imp A B t :=
  match t with Node Gamma o ts =>
    Node (match o with None => Gamma |Some _ => A :: Gamma end)
      (match o with None => None |Some _ => Some B end)
      (map (output_imp A B) ts)
  end.

Fixpoint output_box A t :=
  match t with Node Gamma o ts =>
    Node Gamma None
      (match o with None => map (output_box A) ts
       |Some _ => formula_sequent A :: map (output_box A) ts end)
  end.

Fixpoint output_replace_context B c :=
  match c with
  | Hole => Hole
  | Under Gamma o before inner after =>
      Under Gamma (match o with None => None |Some _ => Some B end)
        (map (output_replace B) before) (output_replace_context B inner)
        (map (output_replace B) after)
  end.

Fixpoint output_imp_context A B c :=
  match c with
  | Hole => Hole
  | Under Gamma o before inner after =>
      Under (match o with None => Gamma |Some _ => A :: Gamma end)
        (match o with None => None |Some _ => Some B end)
        (map (output_imp A B) before) (output_imp_context A B inner)
        (map (output_imp A B) after)
  end.

Fixpoint output_box_context A c :=
  match c with
  | Hole => Hole
  | Under Gamma o before inner after =>
      Under Gamma None
        (match o with None => map (output_box A) before
         |Some _ => formula_sequent A :: map (output_box A) before end)
        (output_box_context A inner) (map (output_box A) after)
  end.

Lemma output_replace_fill : forall B c t,
  output_replace B (fill c t) = fill (output_replace_context B c) (output_replace B t).
Proof. intros B c. induction c; intro t; simpl; [reflexivity |].
  now rewrite map_app; simpl; rewrite IHc. Qed.

Lemma output_imp_fill : forall A B c t,
  output_imp A B (fill c t) = fill (output_imp_context A B c) (output_imp A B t).
Proof. intros A B c. induction c; intro t; simpl; [reflexivity |].
  now rewrite map_app; simpl; rewrite IHc. Qed.

Lemma output_box_fill : forall A c t,
  output_box A (fill c t) = fill (output_box_context A c) (output_box A t).
Proof. intros A c. induction c; intro t; simpl; [reflexivity |].
  destruct o; simpl; rewrite map_app; simpl; now rewrite IHc. Qed.

Theorem output_replace_display : forall B s t, display s t ->
  display (output_replace B s) (output_replace B t).
Proof.
  intros B s t H. induction H; cbn [output_replace];
    eauto using display_refl, display_sym, display_trans, display_inputs.
  - apply display_children. now apply Permutation_map.
  - rewrite !output_replace_fill. now apply display_inside.
Qed.

Theorem output_imp_display : forall A B s t, display s t ->
  display (output_imp A B s) (output_imp A B t).
Proof.
  intros A B s t H. induction H; cbn [output_imp];
    eauto using display_refl, display_sym, display_trans.
  - apply display_inputs. destruct o; [|exact H]. intro F. simpl. now rewrite (H F).
  - apply display_children. now apply Permutation_map.
  - rewrite !output_imp_fill. now apply display_inside.
Qed.

Theorem output_box_display : forall A s t, display s t ->
  display (output_box A s) (output_box A t).
Proof.
  intros A s t H. induction H; cbn [output_box];
    eauto using display_refl, display_sym, display_trans, display_inputs.
  - apply display_children. destruct o; [apply perm_skip |]; now apply Permutation_map.
  - rewrite !output_box_fill. now apply display_inside.
Qed.

Lemma output_replace_free : forall B t, output_free t -> output_replace B t = t.
Proof.
  intros B. induction t as [Gamma o ts IH]; intro HF.
  unfold output_free in HF. cbn [outputs] in HF.
  destruct o; [cbn [output_weight] in HF; lia |]. cbn [output_replace]. f_equal.
  induction ts as [|t ts IHts]; [reflexivity |]. inversion IH; subst.
  cbn [map fold_right] in *. f_equal; [apply H1; unfold output_free; lia |apply IHts; auto; lia].
Qed.

Lemma output_imp_free : forall A B t, output_free t -> output_imp A B t = t.
Proof.
  intros A B. induction t as [Gamma o ts IH]; intro HF.
  unfold output_free in HF. cbn [outputs] in HF.
  destruct o; [cbn [output_weight] in HF; lia |]. cbn [output_imp]. f_equal.
  induction ts as [|t ts IHts]; [reflexivity |]. inversion IH; subst.
  cbn [map fold_right] in *. f_equal; [apply H1; unfold output_free; lia |apply IHts; auto; lia].
Qed.

Lemma output_box_free : forall A t, output_free t -> output_box A t = t.
Proof.
  intros A. induction t as [Gamma o ts IH]; intro HF.
  unfold output_free in HF. cbn [outputs] in HF.
  destruct o; [cbn [output_weight] in HF; lia |]. cbn [output_box]. f_equal.
  induction ts as [|t ts IHts]; [reflexivity |]. inversion IH; subst.
  cbn [map fold_right] in *. f_equal; [apply H1; unfold output_free; lia |apply IHts; auto; lia].
Qed.

Lemma output_map_free : forall f : tree -> tree,
  (forall t, output_free t -> f t = t) -> forall ts,
  fold_right (fun t n => outputs t + n) 0 ts = 0 -> map f ts = ts.
Proof.
  intros f Hf ts. induction ts; intro HF; [reflexivity |].
  cbn [fold_right map] in *. rewrite Hf by (unfold output_free; lia).
  now rewrite IHts by lia.
Qed.

Lemma free_context_under_parts : forall Gamma o before c after,
  free_context (Under Gamma o before c after) ->
  o = None /\ fold_right (fun t n => outputs t + n) 0 before = 0 /\
  free_context c /\ fold_right (fun t n => outputs t + n) 0 after = 0.
Proof.
  intros Gamma o before c after HF. unfold free_context, output_free in *.
  cbn [fill outputs] in HF. rewrite fold_right_app in HF.
  cbn [fold_right] in HF. rewrite fold_plus in HF.
  destruct o; cbn [output_weight] in HF; [lia |]. repeat split; auto; lia.
Qed.

Lemma output_replace_context_free : forall B c,
  free_context c -> output_replace_context B c = c.
Proof.
  intros B c. induction c; intro HF; [reflexivity |].
  destruct (free_context_under_parts l o l0 c l1 HF) as [E [Hb [Hc Ha]]]. subst o.
  cbn [output_replace_context]. rewrite IHc by exact Hc.
  rewrite (output_map_free _ (output_replace_free B) _ Hb).
  now rewrite (output_map_free _ (output_replace_free B) _ Ha).
Qed.

Lemma output_imp_context_free : forall A B c,
  free_context c -> output_imp_context A B c = c.
Proof.
  intros A B c. induction c; intro HF; [reflexivity |].
  destruct (free_context_under_parts l o l0 c l1 HF) as [E [Hb [Hc Ha]]]. subst o.
  cbn [output_imp_context]. rewrite IHc by exact Hc.
  rewrite (output_map_free _ (output_imp_free A B) _ Hb).
  now rewrite (output_map_free _ (output_imp_free A B) _ Ha).
Qed.

Lemma output_box_context_free : forall A c,
  free_context c -> output_box_context A c = c.
Proof.
  intros A c. induction c; intro HF; [reflexivity |].
  destruct (free_context_under_parts l o l0 c l1 HF) as [E [Hb [Hc Ha]]]. subst o.
  cbn [output_box_context]. rewrite IHc by exact Hc.
  rewrite (output_map_free _ (output_box_free A) _ Hb).
  now rewrite (output_map_free _ (output_box_free A) _ Ha).
Qed.

Lemma output_map_outputs : forall f ts,
  (forall t, In t ts -> outputs (f t) = outputs t) ->
  fold_right (fun t n => outputs t + n) 0 (map f ts) =
  fold_right (fun t n => outputs t + n) 0 ts.
Proof.
  intros f ts. induction ts; intro H; cbn [map fold_right]; [reflexivity |].
  rewrite H by now left. rewrite IHts; [reflexivity |]. intros t Ht. apply H. now right.
Qed.

Lemma output_replace_outputs : forall B t, outputs (output_replace B t) = outputs t.
Proof.
  intros B. induction t as [Gamma o ts IH]. cbn [output_replace outputs].
  rewrite output_map_outputs by (intros t Ht; exact (nested_induction_member _ _ IH t Ht)).
  destruct o; reflexivity.
Qed.

Lemma output_imp_outputs : forall A B t, outputs (output_imp A B t) = outputs t.
Proof.
  intros A B. induction t as [Gamma o ts IH]. cbn [output_imp outputs].
  rewrite output_map_outputs by (intros t Ht; exact (nested_induction_member _ _ IH t Ht)).
  destruct o; reflexivity.
Qed.

Lemma output_box_outputs : forall A t, outputs (output_box A t) = outputs t.
Proof.
  intros A. induction t as [Gamma o ts IH]. cbn [output_box outputs].
  destruct o; cbn [output_weight fold_right outputs formula_sequent];
    rewrite output_map_outputs by (intros t Ht; exact (nested_induction_member _ _ IH t Ht));
    reflexivity.
Qed.

Lemma output_replace_erase : forall B t, erase (output_replace B t) = erase t.
Proof.
  intros B. induction t as [Gamma o ts IH]. cbn [output_replace erase].
  f_equal. rewrite map_map. apply map_ext_in. intros t Ht.
  exact (nested_induction_member _ _ IH t Ht).
Qed.

Lemma full_output_parts : forall c Gamma F ts,
  full (fill c (Node Gamma (Some F) ts)) ->
  free_context c /\ fold_right (fun t n => outputs t + n) 0 ts = 0.
Proof.
  intros c Gamma F ts HF. unfold full in HF. rewrite outputs_fill in HF.
  cbn [outputs output_weight] in HF. unfold free_context, output_free. split; lia.
Qed.

Theorem output_replace_focus : forall B c Gamma F ts,
  full (fill c (Node Gamma (Some F) ts)) ->
  output_replace B (fill c (Node Gamma (Some F) ts)) =
  fill c (Node Gamma (Some B) ts).
Proof.
  intros B c Gamma F ts HF. destruct (full_output_parts c Gamma F ts HF) as [Hc Hts].
  rewrite output_replace_fill, output_replace_context_free by exact Hc.
  cbn [output_replace]. now rewrite (output_map_free _ (output_replace_free B) _ Hts).
Qed.

Theorem output_imp_focus : forall A B c Gamma F ts,
  full (fill c (Node Gamma (Some F) ts)) ->
  output_imp A B (fill c (Node Gamma (Some F) ts)) =
  fill c (Node (A :: Gamma) (Some B) ts).
Proof.
  intros A B c Gamma F ts HF. destruct (full_output_parts c Gamma F ts HF) as [Hc Hts].
  rewrite output_imp_fill, output_imp_context_free by exact Hc.
  cbn [output_imp]. now rewrite (output_map_free _ (output_imp_free A B) _ Hts).
Qed.

Theorem output_box_focus : forall A c Gamma F ts,
  full (fill c (Node Gamma (Some F) ts)) ->
  output_box A (fill c (Node Gamma (Some F) ts)) =
  fill c (Node Gamma None (formula_sequent A :: ts)).
Proof.
  intros A c Gamma F ts HF. destruct (full_output_parts c Gamma F ts HF) as [Hc Hts].
  rewrite output_box_fill, output_box_context_free by exact Hc.
  cbn [output_box]. now rewrite (output_map_free _ (output_box_free A) _ Hts).
Qed.
