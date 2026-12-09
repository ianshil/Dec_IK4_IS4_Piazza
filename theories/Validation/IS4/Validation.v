From Stdlib Require Import Lists.List.
From PiazzaIS4 Require Import Foundations.Syntax
  IS4.Nested.NestedSequents IS4.Nested.Calculus
  IS4.Nested.NestedIdentity IS4.Nested.NestedShiftGeometry
  IS4.Embedding.EmbeddingDecision
  IS4.Decidability.Enumeration.RuleTemplateEnumeration
  IS4.Completeness.AxiomaticNested
  IS4.Completeness.SyntacticEquivalence
  IS4.Decidability.AxiomaticDecision IS4.Decidability.SaturationDecision.
Import ListNotations.

(** Reflexivity is present in the raw calculus on a single node. *)
Example self_box_rule :
  raw_rule PropBox (Node [Box (Atom 0)] (Some (Atom 0)) [])
    [Node [Atom 0; Box (Atom 0)] (Some (Atom 0)) []].
Proof.
  exact (r_prop_box Hole Hole (Node [Box (Atom 0)] (Some (Atom 0)) [])
    (Atom 0) (reflexive_context_all Hole) (or_introl eq_refl)).
Qed.

Example self_diamond_rule :
  raw_rule PropDiamond (Node [Atom 0] (Some (Diamond (Atom 0))) [])
    [Node [Atom 0] (Some (Atom 0)) []].
Proof.
  exact (r_prop_diamond Hole Hole (input_leaf [Atom 0]) (Atom 0)
    (reflexive_context_all Hole) eq_refl).
Qed.

(** The effective rule enumerator includes the new empty-path cases. *)
Example self_box_enumerated :
  In (template_prop_box Hole Hole
        (Node [Box (Atom 0)] (Some (Atom 0)) []) (Atom 0))
    (templates_prop_box [Hole] [] [] []
        [Node [Box (Atom 0)] (Some (Atom 0)) []] [Atom 0]).
Proof. vm_compute. now left. Qed.

Example self_diamond_enumerated :
  In (template_prop_diamond Hole Hole (input_leaf [Atom 0]) (Atom 0))
    (templates_prop_diamond [Hole] [] [] [] [input_leaf [Atom 0]] [Atom 0]).
Proof. vm_compute. now left. Qed.

(** In contrast, the order used by Kruskal still forbids edge collapse. *)
Example geometric_embedding_does_not_collapse :
  homeomorphic_embeddingb (Node [] None [formula_sequent (Atom 0)])
    (formula_sequent (Atom 0)) = false.
Proof. vm_compute. reflexivity. Qed.

Example direct_nested_t_box : forall A, theorem (Imp (Box A) A).
Proof. exact nested_ax_box_t. Qed.

Example direct_nested_t_diamond : forall A, theorem (Imp A (Diamond A)).
Proof. exact nested_ax_diamond_t. Qed.

(** The extra cut-reduction case can shift an entire child to its parent. *)
Example reflexive_subtree_shift : forall A,
  provable (Node [A] (Some A) []).
Proof.
  intro A.
  change (provable (fill Hole (fill Hole
    (merge_roots (Node [A] (Some A) []) (input_leaf []))))).
  eapply (provable_subtree_shift Hole [] None []
    (Node [A] (Some A) []) Hole (input_leaf []));
    [apply reflexive_context_all|reflexivity|].
  apply (nested_identity A (Under [] None [] Hole []) [A] []);
    [now left|reflexivity].
Qed.

Example decide_original_formula : forall A,
  is4_hilbertb A = is4_theoremb A.
Proof. reflexivity. Qed.

Print Assumptions hilbert_iff_nested.
Print Assumptions is4_hilbert_dec.
Print Assumptions is4_hilbertb_spec.
Print Assumptions is4_hilbertb_false_spec.
Print Assumptions is4_hilbertb_reflect.
Print Assumptions geometric_embedding_does_not_collapse.
