From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus IS4.Nested.Subformula IS4.Embedding.Embedding IS4.Embedding.EmbeddingSimulation
  IS4.Decidability.FiniteBases IS4.Decidability.PredecessorBases.
Import ListNotations.

Lemma provable_rule : forall r C Ps,
  rule r C Ps -> Forall provable Ps -> provable C.
Proof.
  intros r C Ps HR HP.
  assert (HN : length Ps <= 2).
  { rewrite (rule_arity r C Ps HR). destruct r; cbn; lia. }
  destruct Ps as [|P [|Q [|R rest]]]; cbn in HN; try lia.
  - exists 0. constructor. exact (d_initial r C HR).
  - inversion HP as [|? ? [h [d]] _]; subst.
    exists (S h). constructor. exact (d_unary r C P h HR d).
  - inversion HP as [|? ? [h [d]] Htail]; subst.
    inversion Htail as [|? ? [k [e]] _]; subst.
    exists (S (Nat.max h k)). constructor. exact (d_binary r C P Q h k HR d e).
Qed.

Theorem basis_covers_provable : forall K,
  Forall provable K -> forall C, basis_covers K C -> provable C.
Proof.
  intros K HK C [B [HB HE]]. eapply provable_sequent_embedding; [exact HE|].
  now apply (proj1 (Forall_forall _ _) HK).
Qed.

Theorem rule_predecessor_provable : forall Phi K r C,
  Forall provable K -> rule_predecessor Phi K r C -> provable C.
Proof.
  intros Phi K r C HK [_ [Ps [HR HP]]]. eapply provable_rule; [exact HR|].
  eapply Forall_impl; [|exact HP]. intros P HE. now apply (basis_covers_provable K HK).
Qed.

Theorem predecessor_provable : forall Phi K C,
  Forall provable K -> predecessor Phi K C -> provable C.
Proof.
  intros Phi K C HK [r HR]. now apply (rule_predecessor_provable Phi K r C HK).
Qed.

Theorem predecessor_basis_provable : forall Phi K,
  Forall provable K -> Forall provable (predecessor_basis Phi K).
Proof.
  intros Phi K HK. apply Forall_forall. intros C HC.
  apply predecessor_basis_members_sound in HC.
  now apply (predecessor_provable Phi K C HK).
Qed.

Theorem predecessor_basis_closure_provable : forall Phi K C,
  Forall provable K -> basis_covers (predecessor_basis Phi K) C -> provable C.
Proof.
  intros Phi K C HK HC. eapply basis_covers_provable; [|exact HC].
  now apply predecessor_basis_provable.
Qed.

(** In particular, the empty basis computes the nullary starting stage. *)
Corollary initial_predecessor_basis_provable : forall Phi,
  Forall provable (predecessor_basis Phi []).
Proof. intro Phi. apply predecessor_basis_provable. constructor. Qed.

Print Assumptions predecessor_basis_provable.
Print Assumptions predecessor_basis_closure_provable.
