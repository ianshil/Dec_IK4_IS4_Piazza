From IK4V2 Require Import Foundations.Syntax.

Definition reflexive_box (A : formula) : formula := A ∧ □ A.
Definition reflexive_diamond (A : formula) : formula := A ∨ ◊ A.

(** Both modal operands are recursively translated. Diamond is independent
    of box in this language, so it needs its own reflexivity clause. *)
Fixpoint reflexive_translation (A : formula) : formula :=
  match A with
  | # p => # p
  | ⊥ => ⊥
  | B ∧ C => reflexive_translation B ∧ reflexive_translation C
  | B ∨ C => reflexive_translation B ∨ reflexive_translation C
  | B → C => reflexive_translation B → reflexive_translation C
  | □ B => reflexive_box (reflexive_translation B)
  | ◊ B => reflexive_diamond (reflexive_translation B)
  end.

(** The box-only fragment needs only the user's proposed modal clause. *)
Fixpoint diamond_free (A : formula) : Prop :=
  match A with
  | # _ | ⊥ => True
  | B ∧ C | B ∨ C | B → C => diamond_free B /\ diamond_free C
  | □ B => diamond_free B
  | ◊ _ => False
  end.
