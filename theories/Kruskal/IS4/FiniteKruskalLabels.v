From Stdlib Require Import Lists.List Bool.Bool.
From KruskalTrees Require Import ltree.
From KruskalAfProp Require Import almost_full.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Subformula IS4.Kruskal.KruskalEncoding.
Import ListNotations.

(** A canonical set presentation relative to a finite vocabulary.  Neither
    the vocabulary nor the original input lists need be duplicate free. *)
Definition normalize_inputs (Phi Gamma : list formula) : list formula :=
  filter (fun A => if in_dec formula_eq_dec A Gamma then true else false) Phi.

Lemma normalize_inputs_member : forall Phi Gamma A,
  In A (normalize_inputs Phi Gamma) <-> In A Phi /\ In A Gamma.
Proof.
  intros Phi Gamma A. unfold normalize_inputs. rewrite filter_In.
  destruct (in_dec formula_eq_dec A Gamma); simpl; intuition discriminate.
Qed.

Lemma normalize_inputs_sound : forall Phi Gamma Delta,
  Forall (fun A => In A Phi) Gamma ->
  normalize_inputs Phi Gamma = normalize_inputs Phi Delta -> incl Gamma Delta.
Proof.
  intros Phi Gamma Delta HG E A HA.
  assert (HN : In A (normalize_inputs Phi Gamma)).
  { apply normalize_inputs_member. split; auto.
    now apply (proj1 (Forall_forall _ _) HG). }
  rewrite E in HN. now apply normalize_inputs_member in HN as [_ HN].
Qed.

Fixpoint input_sublists (Phi : list formula) : list (list formula) :=
  match Phi with
  | [] => [[]]
  | A :: rest => input_sublists rest ++ map (cons A) (input_sublists rest)
  end.

Lemma filter_in_input_sublists : forall Phi test,
  In (filter test Phi) (input_sublists Phi).
Proof.
  induction Phi as [|A Phi IH]; intro test; simpl; [auto|].
  destruct (test A); apply in_app_iff.
  - right. apply in_map. apply IH.
  - left. apply IH.
Qed.

Definition kruskal_alphabet (Phi : list formula) : list kruskal_label :=
  flat_map (fun b =>
    flat_map (fun Gamma =>
      map (fun o => (b, (Gamma, o))) (None :: map (@Some formula) Phi))
      (input_sublists Phi)) [false; true].

Lemma kruskal_alphabet_node : forall Phi b Gamma o,
  (match o with None => True | Some A => In A Phi end) ->
  In (b, (normalize_inputs Phi Gamma, o)) (kruskal_alphabet Phi).
Proof.
  intros Phi b Gamma o Ho. unfold kruskal_alphabet.
  apply in_flat_map. exists b. split; [destruct b; simpl; auto|].
  apply in_flat_map. exists (normalize_inputs Phi Gamma). split.
  - apply filter_in_input_sublists.
  - apply in_map_iff. exists o. split; [reflexivity|].
    destruct o; simpl; auto. right. now apply in_map.
Qed.

Lemma kruskal_encode_within : forall Phi t b,
  tree_within Phi t ->
  ltree_fall (fun label _ => In label (kruskal_alphabet Phi))
    (kruskal_encode (normalize_inputs Phi) b t).
Proof.
  intro Phi. fix IH 1. intros [Gamma o ts] b HW.
  apply tree_within_node in HW. destruct HW as [_ [HO HT]].
  cbn [kruskal_encode]. apply ltree_fall_fix. split.
  - now apply kruskal_alphabet_node.
  - intros u HU. apply in_map_iff in HU. destruct HU as [t [<- Ht]].
    assert (Hall : Forall
      (fun t => ltree_fall (fun label _ => In label (kruskal_alphabet Phi))
        (kruskal_encode (normalize_inputs Phi) false t)) ts).
    { clear t Ht. induction ts as [|s ts IHts]; [constructor|].
      inversion HT; subst. constructor; [now apply IH|now apply IHts]. }
    now apply (proj1 (Forall_forall _ _) Hall).
Qed.

Theorem kruskal_alphabet_almost_full : forall Phi,
  afs (fun label => In label (kruskal_alphabet Phi)) eq.
Proof.
  intro Phi. apply afs_eq_fin. exists (kruskal_alphabet Phi). auto.
Qed.
