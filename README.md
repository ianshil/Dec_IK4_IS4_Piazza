# Decidability of IK4 and IS4 in Rocq

This library mechanises two decidability proofs for intuitionistic modal logics with box and diamond.
Under Ian Shillito’s supervision, GPT-6 Astra carried out the Rocq mechanisation and created this repository.

- **IK4 decidability and its transfer to IS4.** The first development mechanises Mario Piazza’s finite-basis procedure for IK4 and proves syntactically that it decides Hilbert theoremhood. A translation of IS4 formulas into IK4 gives a decision procedure for IS4 theoremhood as well. [Piazza’s paper](https://arxiv.org/abs/2608.10283v1) · [IK4 decision theorem](theories/Decidability/IK4/AxiomaticDecision.v) · [IS4 decision by translation](theories/IS4Translation/Decidability.v)
- **Direct decidability of IS4.** The second development adapts Piazza’s procedure to Tim S. Lyon’s nested sequent calculus for IS4, using reflexive modal propagation. Saturation over the subformulas of the input formula terminates and decides IS4 Hilbert theoremhood directly. [Lyon’s paper, *Nested Sequents for Intuitionistic Modal Logics via Structural Refinement*](https://arxiv.org/abs/2107.01998) · [Termination proof](theories/Decidability/IS4/BasisTermination.v) · [IS4 decision theorem](theories/Decidability/IS4/AxiomaticDecision.v)

## Building

The library was checked with Rocq 9.2.0, `rocq-stdlib` 9.2.0 and Coq-Kruskal 2.2. To create and activate a project-local opam switch, run these optional commands from the repository root.

```sh
opam switch create . ocaml-base-compiler.5.4.1
eval "$(opam env)"
```

In the active switch, add the Rocq package repository and install the dependencies.

```sh
opam repo add rocq-released https://rocq-prover.org/opam/released
opam install rocq-core.9.2.0 rocq-stdlib.9.2.0 coq-kruskal-theorems.2.2
```

### Instructions

Run `make all` to compile both developments and check their proofs.
If the load paths in `_CoqProject` change, run `make clean` before `make all` to rebuild the proofs under their new library names.
