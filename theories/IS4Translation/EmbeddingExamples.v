From IK4V2 Require Import Foundations.Syntax IK4.Axiomatic.Axiomatic.
From IK4V2 Require Import IS4.Axiomatic IS4.Translation
  IS4.Embedding IS4.Decidability.

(** This small computation checks recursive translation under implications
    and mixed modalities. The decision examples below use the proved
    specification, rather than running the exhaustive saturation procedure. *)
Example translation_nested_modal_implication :
  reflexive_translation
    (□ ◊ # 0 → ◊ □ # 1) =
  (
    (# 0 ∨ ◊ # 0) ∧
      □ (# 0 ∨ ◊ # 0) →
    # 1 ∧ □ # 1 ∨
      ◊ (# 1 ∧ □ # 1)).
Proof. vm_compute. reflexivity. Qed.

Example is4_decision_accepts_T_box : forall A,
  is4_hilbertb (□ A → A) = true.
Proof. intro A. apply is4_hilbertb_spec, s4_axiom, is4_ax_t_box. Qed.

Example is4_decision_accepts_T_diamond : forall A,
  is4_hilbertb (A → ◊ A) = true.
Proof. intro A. apply is4_hilbertb_spec, s4_axiom, is4_ax_t_diamond. Qed.

Example is4_decision_accepts_4_box : forall A,
  is4_hilbertb (□ A → □ □ A) = true.
Proof. intro A. apply is4_hilbertb_spec, ik4_is4, h_axiom, ax_box_four. Qed.

Example is4_decision_accepts_4_diamond : forall A,
  is4_hilbertb (◊ ◊ A → ◊ A) = true.
Proof. intro A. apply is4_hilbertb_spec, ik4_is4, h_axiom, ax_diamond_four. Qed.

Example is4_decision_accepts_mixed_fischer_servi :
  is4_hilbertb
    ((◊ □ # 0 → □ ◊ # 1) →
      □ (□ # 0 → ◊ # 1)) = true.
Proof. apply is4_hilbertb_spec, ik4_is4, h_axiom, ax_fischer_servi. Qed.

Example is4_decision_accepts_necessitated_T : forall A,
  is4_hilbertb (□ (□ A → A)) = true.
Proof. intro A. apply is4_hilbertb_spec, s4_nec, s4_axiom, is4_ax_t_box. Qed.

Example reflection_nested_modal_identity :
  is4_hilbert
    (□ ◊ # 0 → □ ◊ # 0).
Proof. apply is4_derivation_reflection. simpl. apply h_identity. Qed.
