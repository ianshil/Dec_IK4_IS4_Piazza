From Stdlib Require Import Bool.Bool.
From IK4 Require Import Foundations.Syntax Axiomatic.Axiomatic
  Decidability.AxiomaticDecision.
From IS4Translation Require Import Translation Axiomatic Embedding.
Export (notations) Syntax.

(** The embedding transfers any decision procedure for axiomatic IK4 to
    axiomatic IS4. Both the positive and the negative answers are certified. *)
Definition is4_dec_from_ik4
    (dec : forall A, {hilbert A} + {~ hilbert A})
    (A : formula) : {is4_hilbert A} + {~ is4_hilbert A}.
Proof.
  destruct (dec (reflexive_translation A)) as [HP|HN].
  - left. now apply is4_derivation_reflection.
  - right. intro H. apply HN. now apply is4_derivation_translation.
Defined.

(** The IK4 Hilbert decider follows from the syntactic equivalence. *)
Definition is4_hilbert_dec (A : formula) :
    {is4_hilbert A} + {~ is4_hilbert A} :=
  is4_dec_from_ik4 ik4_hilbert_dec A.

Definition is4_hilbertb (A : formula) : bool :=
  ik4_hilbertb (reflexive_translation A).

Theorem is4_hilbertb_spec : forall A,
  is4_hilbertb A = true <-> is4_hilbert A.
Proof.
  intro A. unfold is4_hilbertb. rewrite ik4_hilbertb_spec.
  symmetry. apply is4_ik4_embedding.
Qed.

Theorem is4_hilbertb_false_spec : forall A,
  is4_hilbertb A = false <-> ~ is4_hilbert A.
Proof.
  intro A. rewrite <- is4_hilbertb_spec.
  destruct (is4_hilbertb A); intuition discriminate.
Qed.

Theorem is4_hilbertb_reflect : forall A,
  reflect (is4_hilbert A) (is4_hilbertb A).
Proof.
  intro A. destruct (is4_hilbertb A) eqn:H; constructor.
  - now apply is4_hilbertb_spec.
  - now apply is4_hilbertb_false_spec.
Qed.

Print Assumptions is4_dec_from_ik4.
Print Assumptions is4_hilbert_dec.
Print Assumptions is4_hilbertb_spec.
Print Assumptions is4_hilbertb_false_spec.
Print Assumptions is4_hilbertb_reflect.
