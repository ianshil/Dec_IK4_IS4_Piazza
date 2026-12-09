From Stdlib Require Import Lists.List Bool.Bool.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Embedding.TreeAddresses IS4.Decidability.Pruning.MarkedPruning IS4.Decidability.Pruning.PruningContexts IS4.Decidability.Pruning.RulePruning.
Import ListNotations.

(** None identifies a newly generated modal node. Every inherited node
    is protected precisely when its origin in the conclusion is protected. *)
Definition origin_map := address -> option address.
Definition origin_mark (origin : origin_map) (mark : address -> bool)
    (a : address) : bool :=
  match origin a with Some b => mark b | None => true end.

Definition inherited_origin : origin_map := fun a => Some a.

(** The support bound counts vertices, so retaining all inputs at protected
    vertices is sufficient. Their vocabulary remains that of the original
    inference. Unmarked branching vertices still receive empty labels. *)
Definition keep_all_formulas (_ : address) (_ : formula) : bool := true.
Definition keep_all_inputs := select_inputs keep_all_formulas.

Lemma keep_all_inputs_eq : forall a Gamma, keep_all_inputs a Gamma = Gamma.
Proof. intros a Gamma. induction Gamma; simpl; congruence. Qed.

Lemma keep_all_inputs_incl : forall a Gamma, incl (keep_all_inputs a Gamma) Gamma.
Proof. intros. rewrite keep_all_inputs_eq. apply incl_refl. Qed.

Lemma shift_select_all : forall i, shift_select keep_all_inputs i = keep_all_inputs.
Proof. reflexivity. Qed.

Lemma context_select_all : forall c,
  context_select c keep_all_inputs = keep_all_inputs.
Proof. induction c; cbn [context_select]; [reflexivity|]. now rewrite shift_select_all. Qed.

Lemma origin_mark_inherited : forall mark,
  origin_mark inherited_origin mark = mark.
Proof. reflexivity. Qed.

Inductive premises_pruned : list origin_map -> (address -> bool) ->
    list tree -> list tree -> Prop :=
| pp_nil : forall mark, premises_pruned [] mark [] []
| pp_cons : forall origin origins mark P Ps Q Qs,
    prune_marked (origin_mark origin mark) keep_all_inputs P = Some Q ->
    premises_pruned origins mark Ps Qs ->
    premises_pruned (origin :: origins) mark (P :: Ps) (Q :: Qs).

Lemma premises_pruned_lengths : forall origins mark Ps Qs,
  premises_pruned origins mark Ps Qs ->
  length origins = length Ps /\ length Qs = length Ps.
Proof. intros origins mark Ps Qs H. induction H; simpl; intuition congruence. Qed.
