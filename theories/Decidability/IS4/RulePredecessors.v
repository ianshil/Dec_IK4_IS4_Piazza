From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus IS4.Nested.Subformula
  IS4.Embedding.Embedding IS4.Embedding.EmbeddingDecision IS4.Decidability.Enumeration.RuleTemplateEnumeration IS4.Decidability.Pruning.FiniteSupport
  IS4.Decidability.Enumeration.BoundedRuleEnumeration.
Import ListNotations.

Definition rule_name_eq_dec : forall r s : rule_name, {r=s}+{r<>s}.
Proof. decide equality. Defined.

(** Match the entire ordered tuple, including its arity. Each premise is
    tested against its own chosen basis element. *)
Fixpoint premises_matchb (Bs Ps : list tree) : bool :=
  match Bs,Ps with
  | [],[]=>true
  | B::Bs,P::Ps=>
      (if sequent_embedding_dec B P then true else false) && premises_matchb Bs Ps
  | _,_=>false
  end.

Lemma premises_matchb_spec : forall Bs Ps,
  premises_matchb Bs Ps=true <-> Forall2 sequent_embedding Bs Ps.
Proof.
  induction Bs as [|B Bs IH]; intros [|P Ps]; cbn [premises_matchb].
  - split; [constructor|reflexivity].
  - split; [discriminate|intro H; inversion H].
  - split; [discriminate|intro H; inversion H].
  - rewrite andb_true_iff, IH. destruct (sequent_embedding_dec B P) as [HE|HE].
    + split; [intros [_ H]; now constructor|intro H; inversion H; auto].
    + split; [intros [H _]; discriminate|intro H; inversion H; contradiction].
Qed.

Definition tuple_instanceb (r : rule_name) (Bs : list tree) (I : raw_instance) : bool :=
  (if rule_name_eq_dec (ri_name I) r then true else false) &&
    premises_matchb Bs (ri_premises I).

Lemma tuple_instanceb_spec : forall r Bs I,
  tuple_instanceb r Bs I=true <->
  ri_name I=r /\ Forall2 sequent_embedding Bs (ri_premises I).
Proof.
  intros r Bs I. unfold tuple_instanceb. rewrite andb_true_iff, premises_matchb_spec.
  destruct (rule_name_eq_dec (ri_name I) r); intuition discriminate.
Qed.

Definition tuple_predecessors_from (r : rule_name) (Bs : list tree)
    (instances : list raw_instance) : list tree :=
  map ri_conclusion (filter (tuple_instanceb r Bs) instances).

Definition tuple_predecessors (Phi : list formula) (r : rule_name)
    (Bs : list tree) : list tree :=
  tuple_predecessors_from r Bs (bounded_rule_instances Phi (finite_support_bound r Bs)).

Lemma tuple_predecessors_from_spec : forall r Bs instances D,
  In D (tuple_predecessors_from r Bs instances) <->
  exists I, In I instances /\ ri_name I=r /\
    ri_conclusion I=D /\ Forall2 sequent_embedding Bs (ri_premises I).
Proof.
  intros r Bs instances D. unfold tuple_predecessors_from. rewrite in_map_iff. split.
  - intros [I [Eq HI]]. apply filter_In in HI as [HI HM].
    apply tuple_instanceb_spec in HM as [Hname HP]. exists I. auto.
  - intros [I [HI [Hname [Eq HP]]]]. exists I. split; [exact Eq|].
    apply filter_In. split; [exact HI|]. apply tuple_instanceb_spec. auto.
Qed.

Theorem tuple_predecessors_sound : forall Phi r Bs D,
  In D (tuple_predecessors Phi r Bs) ->
  exists Ps, rule r D Ps /\ Forall2 sequent_embedding Bs Ps /\ tree_within Phi D.
Proof.
  intros Phi r Bs D HI. apply tuple_predecessors_from_spec in HI.
  destruct HI as [I [HI [Hname [<- HP]]]].
  destruct (bounded_rule_instances_sound Phi _ I HI) as [HR [HN HW]].
  exists (ri_premises I). rewrite Hname in HR. auto.
Qed.

Corollary tuple_predecessors_bound : forall Phi r Bs D,
  In D (tuple_predecessors Phi r Bs) -> nodes D<=finite_support_bound r Bs.
Proof.
  intros Phi r Bs D HI. apply tuple_predecessors_from_spec in HI.
  destruct HI as [I [HI [_ [<- _]]]].
  exact (proj1 (proj2 (bounded_rule_instances_sound Phi _ I HI))).
Qed.

(** Ordered independent choices with replacement. In particular there is
    exactly one empty tuple, even when the basis itself is empty. *)
Fixpoint basis_tuples (K : list tree) (n : nat) : list (list tree) :=
  match n with
  | 0=>[[]]
  | S k=>flat_map (fun B=>map (cons B) (basis_tuples K k)) K
  end.

Theorem basis_tuples_sound : forall K n Bs,
  In Bs (basis_tuples K n) -> length Bs=n /\ Forall (fun B=>In B K) Bs.
Proof.
  intros K n. induction n as [|n IH]; intros Bs HI.
  - cbn in HI. destruct HI as [<-|[]]. split; [reflexivity|constructor].
  - apply in_flat_map in HI as [B [HB HI]]. apply in_map_iff in HI as [Cs [<- HC]].
    destruct (IH Cs HC) as [HN HK]. split; cbn; auto.
Qed.

Theorem basis_tuples_complete : forall K n Bs,
  length Bs=n -> Forall (fun B=>In B K) Bs -> In Bs (basis_tuples K n).
Proof.
  intros K n Bs HN HK. subst n. induction HK as [|B Bs HB HK IH]; cbn.
  - now left.
  - apply in_flat_map. exists B. split; [exact HB|]. now apply in_map.
Qed.

Print Assumptions tuple_predecessors_sound.
Print Assumptions basis_tuples_sound.

(** The conclusion below is exactly [basis_covers] unfolded. Keeping this
    module independent of basis minimization separates the construction
    of candidate inferences from optional simplification of their list. *)
Theorem tuple_predecessors_complete : forall Phi r C Ps Bs,
  subformula_closed Phi -> tree_within Phi C ->
  rule r C Ps -> Forall2 sequent_embedding Bs Ps ->
  exists D, In D (tuple_predecessors Phi r Bs) /\ sequent_embedding D C.
Proof.
  intros Phi r C Ps Bs HC HW HR HB.
  destruct (finite_support_enumerated Phi r C Ps Bs HC HW HR HB)
    as [I [HI [Hname [HE HP]]]].
  exists (ri_conclusion I). split; [|exact HE].
  apply tuple_predecessors_from_spec. exists I. auto.
Qed.

Theorem choose_basis_tuple : forall K Ps,
  Forall (fun P=>exists B, In B K /\ sequent_embedding B P) Ps ->
  exists Bs, In Bs (basis_tuples K (length Ps)) /\
    Forall2 sequent_embedding Bs Ps.
Proof.
  intros K Ps H. induction H as [|P Ps [B [HB HE]] H [Bs [HI HP]]].
  - exists []. split; [now left|constructor].
  - exists (B::Bs). split; [|now constructor].
    cbn [length basis_tuples]. apply in_flat_map. exists B.
    split; [exact HB|]. now apply in_map.
Qed.

Print Assumptions tuple_predecessors_complete.
Print Assumptions choose_basis_tuple.
