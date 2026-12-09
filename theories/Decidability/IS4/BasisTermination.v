From Stdlib Require Import Lists.List.
From KruskalAfProp Require Import almost_full.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Embedding.Embedding IS4.Kruskal.Kruskal IS4.Decidability.FiniteBases.

(** The first argument is the larger represented upward closure, hence
    the recursive successor of the second argument. Its strictness has
    an explicit finite-vocabulary witness. No validity hypothesis on the
    remaining generators is needed. *)
Definition basis_growth (Phi : list formula) (L K : list tree) : Prop :=
  basis_included K L /\
  exists C, finite_sequent Phi C /\ basis_covers L C /\ ~basis_covers K C.

Lemma basis_growth_irrefl : forall Phi K, ~basis_growth Phi K K.
Proof. intros Phi K [_ [C [_ [HC Hnot]]]]. exact (Hnot HC). Qed.

Lemma basis_growth_trans : forall Phi K L M,
  basis_growth Phi M L -> basis_growth Phi L K -> basis_growth Phi M K.
Proof.
  intros Phi K L M [HLM [C [HP [HC Hnot]]]] [HKL _]. split.
  - intros D HD. apply HLM, HKL, HD.
  - exists C. split; [exact HP|]. split; [exact HC|].
    intro H. apply Hnot, HKL, H.
Qed.

(** The invariant interprets the successive lifts in an almost-fullness
    proof. An extra lifted disjunct is harmless once its left endpoint
    is already covered by the current basis. The proof consumes that
    inductive certificate directly; it does not select an infinite bad
    sequence or use classical reasoning to obtain accessibility. *)
Lemma almost_full_basis_accessible : forall Phi (R : tree -> tree -> Prop),
  afs (finite_sequent Phi) R -> forall K,
  (forall C D, finite_sequent Phi C -> finite_sequent Phi D -> R C D ->
    basis_covers K C \/ sequent_embedding C D) ->
  Acc (basis_growth Phi) K.
Proof.
  intros Phi R H. induction H as [R HR|R HR IH]; intros K Hcompat.
  - constructor. intros L [HKL [C [HC [HLC HnotKC]]]].
    constructor. intros M [HLM [D [HD [HMD HnotLD]]]].
    destruct (Hcompat C D HC HD (HR C D HC HD)) as [HKC|HCD].
    + exact (False_rect _ (HnotKC HKC)).
    + exfalso. apply HnotLD. eapply basis_covers_upward; eassumption.
  - constructor. intros L [HKL [C [HC [HLC HnotKC]]]].
    apply (IH C HC L). intros D E HD HE Hlift.
    destruct Hlift as [HDE|HCD].
    + destruct (Hcompat D E HD HE HDE) as [HKD|HDE'];
        [left; exact (HKL D HKD)|now right].
    + destruct (Hcompat C D HC HD HCD) as [HKC|HCD'].
      * exact (False_rect _ (HnotKC HKC)).
      * left. eapply basis_covers_upward; eassumption.
Defined.

Theorem basis_growth_well_founded : forall Phi,
  well_founded (basis_growth Phi).
Proof.
  intros Phi K.
  apply (almost_full_basis_accessible Phi sequent_embedding
    (sequent_embedding_almost_full Phi) K).
  intros C D HC HD HCD. now right.
Defined.

Corollary basis_growth_accessible : forall Phi K,
  Acc (basis_growth Phi) K.
Proof. intros. apply basis_growth_well_founded. Defined.

Print Assumptions basis_growth_well_founded.
