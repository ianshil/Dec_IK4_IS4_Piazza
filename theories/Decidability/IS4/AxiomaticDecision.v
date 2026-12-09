From Stdlib Require Import Bool.Bool.
From IS4 Require Import Foundations.Syntax Axiomatic.Axiomatic
  Completeness.SyntacticEquivalence Decidability.SaturationDecision.
Export (notations) Syntax.

(** The decision problem is theoremhood in the axiomatic system IS4.
    The executable procedure is the nested-calculus saturation procedure;
    its correctness is transferred by the syntactic equivalence. *)
Definition is4_hilbertb (A : formula) : bool := is4_theoremb A.

Theorem is4_hilbertb_spec : forall A,
  is4_hilbertb A = true <-> hilbert A.
Proof.
  intro A. unfold is4_hilbertb. rewrite is4_theoremb_spec.
  symmetry. apply hilbert_iff_nested.
Qed.

Theorem is4_hilbertb_false_spec : forall A,
  is4_hilbertb A = false <-> ~ hilbert A.
Proof.
  intro A. rewrite <- is4_hilbertb_spec.
  destruct (is4_hilbertb A); intuition discriminate.
Qed.

Theorem is4_hilbertb_reflect : forall A, reflect (hilbert A) (is4_hilbertb A).
Proof.
  intro A. destruct (is4_hilbertb A) eqn:H; constructor.
  - now apply is4_hilbertb_spec.
  - now apply is4_hilbertb_false_spec.
Qed.

Definition is4_hilbert_dec (A : formula) : {hilbert A} + {~ hilbert A}.
Proof.
  destruct (is4_theorem_dec A) as [HP|HN].
  - left. now apply (proj2 (hilbert_iff_nested A)).
  - right. intro HH. apply HN. now apply (proj1 (hilbert_iff_nested A)).
Defined.

Print Assumptions is4_hilbertb_spec.
Print Assumptions is4_hilbertb_false_spec.
Print Assumptions is4_hilbertb_reflect.
Print Assumptions is4_hilbert_dec.
