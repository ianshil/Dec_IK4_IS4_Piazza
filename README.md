# Decidability of IK4 and IS4 in Rocq

This repository mechanises Mario Piazza’s finite-basis method for deciding
theoremhood in intuitionistic modal logic IK4. It gives two proofs of IS4
decidability. One translates IS4 formulas into IK4. The other applies the
same finite-basis method directly to nested IS4 sequents.

| Development | Decision theorem | How it works |
| --- | --- | --- |
| [IK4](theories/Decidability/IK4/AxiomaticDecision.v) | `ik4_hilbert_dec` | Saturates finite bases of nested sequents. Kruskal’s theorem gives termination, and a syntactic equivalence connects nested and Hilbert theoremhood. |
| [IS4 via IK4](theories/IS4Translation/Decidability.v) | `is4_hilbert_dec` in `IK4V2` | Applies the IK4 decider to the reflexive translation of the input formula. |
| [IS4 directly](theories/Decidability/IS4/AxiomaticDecision.v) | `is4_hilbert_dec` in `PiazzaIS4` | Allows reflexive modal propagation in Lyon’s nested IS4 calculus and saturates over the subformulas of the original input. |

The IK4 mechanisation follows Piazza’s nested-sequent saturation strategy
and proves the correspondence with Hilbert theoremhood syntactically.
[Piazza’s manuscript](https://arxiv.org/abs/2608.10283v1) · [Syntactic equivalence](theories/Completeness/IK4/SyntacticEquivalence.v)

## Source layout

All Rocq sources are under [theories/](theories). The topic folders put
the IK4 development and the direct IS4 development side by side.

| Topic | Contents |
| --- | --- |
| [Syntax](theories/Syntax) and [Axiomatic](theories/Axiomatic) | Formula syntax, Hilbert systems, and consequence. |
| [Sequent](theories/Sequent), [FormulaInterpretation](theories/FormulaInterpretation), and [Completeness](theories/Completeness) | Nested calculi, cut admissibility, and the correspondence with Hilbert theoremhood. |
| [Embedding](theories/Embedding) and [Kruskal](theories/Kruskal) | Embeddings of nested sequents and the proof that these embeddings form a well-quasi-order over a fixed formula vocabulary. |
| [Decidability](theories/Decidability) | Pruning, bounded rule enumeration, predecessor bases, and terminating saturation. |
| [IS4Translation](theories/IS4Translation) | The separate deduction of IS4 decidability by translation into IK4. |
| [Validation](theories/Validation) | Regression examples for the direct IS4 construction. |

The [root Rocq project file](_CoqProject) maps these folders to the
`IK4V2` and `PiazzaIS4` namespaces used in imports.

### Shared Kruskal libraries

Both decision procedures use Dominique Larchey-Wendling’s constructive
proof of Kruskal’s tree theorem to show that, in any
infinite sequence of nested sequents over a fixed vocabulary, an earlier
sequent embeds into a later one. Each strict saturation step must add a
sequent outside the set already covered by the basis. The constructive
embedding theorem gives the well-foundedness proof that makes this iteration
terminate. [Coq-Kruskal project](https://github.com/DmxLarchey/Coq-Kruskal) · [IK4 termination proof](theories/Decidability/IK4/BasisTermination.v) · [IS4 termination proof](theories/Decidability/IS4/BasisTermination.v)

## Build and verify

The build uses GNU Make, Rocq 9.2, its standard library, and the opam
package `coq-kruskal-theorems.2.2`. Opam fetches the six supporting
Kruskal packages automatically. Release 2.2 of the tree and almost-full
libraries requires Rocq 9.2.x. [Package metadata](https://rocq-prover.org/p/coq-kruskal-trees/2.2)

With [opam initialised](https://rocq-prover.org/docs/using-opam), run
these commands from the repository root. The first command creates a
switch local to this checkout in `_opam/`. If you already have a Rocq
9.2 switch active, start with the second command.

```sh
opam switch create . ocaml-base-compiler.5.4.1
opam repo add rocq-released https://rocq-prover.org/opam/released
opam install rocq-core.9.2.0 rocq-stdlib.9.2.0 coq-kruskal-theorems.2.2
```

After installation, run the build and independent kernel check together.

```sh
opam exec -- make -j4 check
```

For compilation alone, run `opam exec -- make -j4`. To check a single
development, use the root target `check-Version2` for IK4 and the IS4
translation, or `check-Piazza_IS4` for direct IS4.
