From Stdlib Require Import Lists.List Bool.Bool.
From KruskalTrees Require Import ltree.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents.
Import ListNotations.

(** The Boolean marks the root of a complete encoding. Every child is
    unmarked, so equality of labels prevents that root from being mapped
    strictly below the target root. Inputs may be normalized over a fixed
    finite vocabulary; the output label is retained exactly. *)
Definition kruskal_label : Type :=
  (bool * (list formula * option formula))%type.

Fixpoint kruskal_encode (normalize : list formula -> list formula)
    (marked : bool) (t : tree) : ltree kruskal_label :=
  match t with
  | Node Gamma o ts =>
      ltree_cons (marked, (normalize Gamma, o))
        (map (kruskal_encode normalize false) ts)
  end.
