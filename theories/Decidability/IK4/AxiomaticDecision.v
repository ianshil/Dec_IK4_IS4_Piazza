From Stdlib Require Import Bool.Bool.
From IK4 Require Import Foundations.Syntax Axiomatic.Axiomatic
  Completeness.SyntacticEquivalence Decidability.SaturationDecision.
Export (notations) Syntax.

(** The decision problem is theoremhood in the axiomatic system IK4.
    The executable procedure is the nested-calculus saturation procedure;
    its correctness is transferred by the syntactic equivalence. *)
Definition ik4_hilbertb (A : formula) : bool := ik4_theoremb A.

Theorem ik4_hilbertb_spec : forall A,
  ik4_hilbertb A = true <-> hilbert A.
Proof.
  intro A. unfold ik4_hilbertb. rewrite ik4_theoremb_spec.
  symmetry. apply hilbert_iff_nested.
Qed.

Theorem ik4_hilbertb_false_spec : forall A,
  ik4_hilbertb A = false <-> ~ hilbert A.
Proof.
  intro A. rewrite <- ik4_hilbertb_spec.
  destruct (ik4_hilbertb A); intuition discriminate.
Qed.

Theorem ik4_hilbertb_reflect : forall A, reflect (hilbert A) (ik4_hilbertb A).
Proof.
  intro A. destruct (ik4_hilbertb A) eqn:H; constructor.
  - now apply ik4_hilbertb_spec.
  - now apply ik4_hilbertb_false_spec.
Qed.

Definition ik4_hilbert_dec (A : formula) : {hilbert A} + {~ hilbert A}.
Proof.
  destruct (ik4_theorem_dec A) as [HP|HN].
  - left. now apply (proj2 (hilbert_iff_nested A)).
  - right. intro HH. apply HN. now apply (proj1 (hilbert_iff_nested A)).
Defined.

Print Assumptions ik4_hilbertb_spec.
Print Assumptions ik4_hilbertb_false_spec.
Print Assumptions ik4_hilbertb_reflect.
Print Assumptions ik4_hilbert_dec.
