From Stdlib Require Import Lists.List.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.NestedCutAlignment.
Import ListNotations.

Lemma ca_left_output_formula : forall A c Gamma F ts R C,
  cut_alignment A (fill c (Node Gamma (Some F) ts)) R C -> A = F.
Proof.
  intros A c Gamma F ts R C H.
  destruct (ca_focus_left A c (Node Gamma (Some F) ts) R C H)
    as [rc [cc [r [t [ER [EC [Hctx Hfocus]]]]]]].
  inversion Hfocus; subst.
  match goal with Hi : aligned_inputs _ _ _ _ _ |- _ =>
    destruct Hi as [_ [[E _] |[E _]]]; congruence
  end.
Qed.

Lemma ca_left_put_formula : forall A c F t R C,
  cut_alignment A (fill c (put_output F t)) R C -> A = F.
Proof. intros A c F [Gamma o ts] R C H. now apply (ca_left_output_formula A c Gamma F ts R C). Qed.

(** An input used on the right either remains available in the conclusion,
    or is precisely the marked cut occurrence. *)
Lemma aligned_input_principal : forall A o Gamma Delta Xi B,
  aligned_inputs A o Gamma Delta Xi -> In B Delta ->
  In B Xi \/ (B = A /\ o = Some A).
Proof.
  intros A o Gamma Delta Xi B [_ [[E HD] |[E HD]]] HB.
  - left. now apply HD.
  - apply HD in HB. simpl in HB. destruct HB as [HB |HB].
    + right. split; congruence.
    + now left.
Qed.
