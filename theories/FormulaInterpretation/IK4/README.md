# Formula interpretation

This directory proves the nested-to-Hilbert direction directly in the
original IK4 axiomatic system. The [root manifest](../../../_CoqProject)
maps this directory to `IK4V2.IK4.FormulaTranslation`. The final theorem
`nested_hilbert` is in [Rules.v](Rules.v).

For a tree `Node Γ o ts`, write `E` for `input_reading` and `F` for
`formula_reading`. The definitions are

```text
E(Node Γ o ts) = (⋀ Γ) ∧ ⋀{◇E(t) | t ∈ ts}
F(Node Γ o ts) = E(Node Γ o ts) → (out(o) ∧ ⋀{□F(t) | t ∈ ts})
out(None) = ⊤
out(Some A) = A
```

Empty conjunctions denote `⊤`. The recursion is defined on every tree;
the calculus itself restricts derivations to trees with exactly one
output. Input readings ignore outputs, so erasure preserves `E`. A tree
with no output has a Hilbert-provable `F` reading. These properties avoid
having to select the unique output path in the definition.

The active child's input requirement is redundant in the output reading.
The crucial removal is an IK4 theorem:

```text
(◇E → □(E → O)) → □(E → O).
```

Fischer–Servi first gives `□(E → (E → O))`; intuitionistic contraction,
lifted through box, gives `□(E → O)`. Thus the uniform reading agrees with
the usual intuition of input branches as diamond requirements and the
output branch as a boxed obligation.

`HilbertTools.v` supplies implication, equivalence, finite-conjunction,
and modal lemmas, using the auxiliary syntactic relation in
[`Consequence.v`](../../Axiomatic/IK4/Consequence.v) to discharge temporary
assumptions. [`ModalConsequence.v`](../../Axiomatic/IK4/ModalConsequence.v)
supplies the underlying modal proof tools. `Propositional.v` supplies a small proof-producing tactic
for intuitionistic propositional steps; it treats modal formulas as
atoms. Neither file adds an axiom or extends the object logic.

`Interpretation.v` defines the readings. `InterpretationProperties.v`
handles output-free trees, contexts, display equivalence, and the
one-node endpoint: `F(formula_sequent A)` is Hilbert-equivalent to `A`.
The remaining files establish rule preservation and assemble the
translation of derivations.
