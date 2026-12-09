From IK4 Require Import Foundations.Syntax.
From IK4 Require Import Axiomatic.Axiomatic Nested.Calculus
  Completeness.AxiomaticNested FormulaTranslation.Rules.

(** Equivalence of theoremhood is entirely proof-theoretic.  The forward
    direction represents the Hilbert axioms and inference rules in the
    nested calculus, using cut admissibility for modus ponens.  The reverse
    direction interprets every nested inference as a Hilbert derivation. *)
Theorem hilbert_iff_nested : forall A, hilbert A <-> theorem A.
Proof.
  intro A. split; [apply hilbert_nested|apply nested_hilbert].
Qed.

Print Assumptions hilbert_iff_nested.
