# Axiomatic IS4 and its embedding into IK4

This folder defines IS4 as the existing IK4 Hilbert system extended by
the two reflexivity schemes `Box A -> A` and `A -> Diamond A`. Modus
ponens and theorem-only necessitation are the inference rules. The
[root manifest](../../_CoqProject) maps this directory to `IK4V2.IS4`.
The [direct IS4 decider](../Decidability/IS4/AxiomaticDecision.v) applies saturation directly to IS4 sequents.

The computable translation commutes with atoms, bottom, conjunction,
disjunction, and implication. Its modal clauses recursively translate their operands.

```text
t(Box A)     = t(A) /\ Box t(A)
t(Diamond A) = t(A) \/ Diamond t(A).
```

The main results are:

```rocq
is4_ik4_embedding : forall A,
  is4_hilbert A <-> hilbert (reflexive_translation A).

is4_hilbert_dec : forall A,
  {is4_hilbert A} + {~ is4_hilbert A}.

is4_hilbertb_spec : forall A,
  is4_hilbertb A = true <-> is4_hilbert A.
```

## Syntactic proof

The forward implication is induction on an IS4 Hilbert derivation.
Each translated IK4 axiom is derived in IK4; the translated T schemes
are conjunction elimination and disjunction introduction. Modus ponens
commutes with translation. For necessitation, a proof of `t(A)` gives
both `t(A)` and `Box t(A)`, hence their conjunction.

The reverse implication uses two syntactic facts. Every IK4 theorem is
an IS4 theorem, by induction on its derivation. Also, induction on a
formula proves both `A -> t(A)` and `t(A) -> A` within IS4, using the
two T schemes at modal constructors. An IK4 proof of `t(A)` therefore
yields an IS4 proof of `A` by inclusion and modus ponens.

The embedding imports only formula syntax and Hilbert proof tools.
It does not depend on a nested calculus, Kripke semantics, a canonical
model, or semantic completeness.

## Decidability and files

`is4_dec_from_ik4` transfers any IK4 Hilbert decider through the embedding.
`is4_hilbert_dec` instantiates it with Version2's constructive
`ik4_hilbert_dec`. The boolean procedure is
`ik4_hilbertb (reflexive_translation A)`, with positive and negative
correctness theorems and a `reflect` theorem. The decision procedure
inherits the existing nested saturation algorithm through IK4's
syntactic equivalence.

| File | Contents |
| --- | --- |
| [Axiomatic.v](Axiomatic.v) | IS4 axioms, derivations, IK4 inclusion, and deduction lemmas. |
| [Translation.v](Translation.v) | Recursive formula translation. |
| [TranslatedModalAxioms.v](TranslatedModalAxioms.v) | IK4 proofs of the translated modal axiom schemes. |
| [TranslationIdentity.v](TranslationIdentity.v) | Both directions of `A` and `t(A)` within IS4. |
| [Embedding.v](Embedding.v) | Derivation translation, reflection, and theoremhood equivalence. |
| [Decidability.v](Decidability.v) | Certified and boolean IS4 deciders, with correctness. |
| [EmbeddingExamples.v](EmbeddingExamples.v) | Recursive syntax computation and theorem-level regressions for T, 4, modal interaction, and necessitation. |

Run `opam exec -- make check-Version2` from the repository root to build and
independently kernel-check these modules. The embedding and final IS4
decision results are closed under the global context. The examples
compute the formula translation and use the proved specifications to
establish the theoremhood decisions.
