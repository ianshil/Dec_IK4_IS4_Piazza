From Stdlib Require Import Lists.List Lia.
From PiazzaIS4 Require Import Foundations.Syntax IS4.Axiomatic.AxiomaticLists.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents.
Import ListNotations.

(** Every node contributes its input requirements.  The output is deliberately
    ignored here, so erasing outputs preserves this formula. *)
Fixpoint input_reading (t : tree) : formula :=
  match t with Node Gamma _ ts =>
    And (conj Gamma)
        (conj (map (fun s => Diamond (input_reading s)) ts))
  end.

Definition output_formula (o : option formula) : formula :=
  match o with None => Top | Some A => A end.

(** A uniform reading, defined even for trees with no output.  In a full
    sequent exactly one output clause is nontrivial.  Keeping the other
    clauses makes the definition independent of a choice of output path. *)
Fixpoint formula_reading (t : tree) : formula :=
  match t with Node Gamma o ts =>
    Imp (input_reading (Node Gamma o ts))
        (And (output_formula o)
             (conj (map (fun s => Box (formula_reading s)) ts)))
  end.

Lemma input_reading_erase : forall t,
  input_reading (erase t) = input_reading t.
Proof.
  fix IH 1. intros [Gamma o ts]. simpl. f_equal.
  f_equal. induction ts as [|s ts IHts]; simpl; [reflexivity|].
  now rewrite IH, IHts.
Qed.

Lemma input_reading_put_output : forall A t,
  input_reading (put_output A t) = input_reading t.
Proof. intros A [Gamma o ts]. reflexivity. Qed.

Lemma input_reading_output : forall Gamma o p ts,
  input_reading (Node Gamma o ts) = input_reading (Node Gamma p ts).
Proof. reflexivity. Qed.

Lemma output_free_node : forall Gamma o ts,
  output_free (Node Gamma o ts) -> o = None /\ Forall output_free ts.
Proof.
  intros Gamma o ts H. unfold output_free in H. simpl in H.
  assert (Ho : o = None) by (destruct o; simpl in H; [lia|reflexivity]).
  subst o. simpl in H. split; [reflexivity|].
  induction ts as [|t ts IH]; simpl in H; constructor.
  - unfold output_free. lia.
  - apply IH. lia.
Qed.
