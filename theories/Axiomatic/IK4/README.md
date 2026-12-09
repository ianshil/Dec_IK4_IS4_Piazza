# Axiomatic IK4 and its syntactic proof tools

`hilbert A` is the theoremhood predicate decided by Version2. The axiom
schemes and inference rules are defined independently of the auxiliary
relation for proofs under assumptions.

| File | Contents |
| --- | --- |
| [Axiomatic.v](Axiomatic.v) | IK4 axiom schemes, `hilbert`, and the closed identity theorem. |
| [Consequence.v](Consequence.v) | `consequence`, temporary assumptions, the deduction theorem, empty-context equivalence, and propositional proof tools. |
| [AxiomaticLists.v](AxiomaticLists.v) | Finite conjunctions and their introduction and projection lemmas. |
| [ModalConsequence.v](ModalConsequence.v) | Box and diamond proof tools used by the formula interpretation and IS4 embedding. |

The [root manifest](../../../_CoqProject) maps this directory to
`IK4V2.IK4.Axiomatic`. To import the object logic, use

```rocq
From IK4V2 Require Import IK4.Axiomatic.Axiomatic.
```

Import `IK4.Axiomatic.Consequence` from the same namespace for
temporary assumptions. It re-exports the object logic.

`consequence Gamma A` is generated only by assumptions, closed Hilbert
theorems, and modus ponens. It has no rule that necessitates an open
derivation. The deduction theorem discharges assumptions, and
`consequence_empty` converts an empty-context derivation into `hilbert`.
The nested-to-Hilbert translation and the IS4 embedding use this syntax;
neither use Kripke semantics or canonical models.
