From Stdlib Require Import Lists.List Arith.PeanoNat.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus IS4.Nested.Subformula IS4.Embedding.Embedding IS4.Embedding.EmbeddingComposition
  IS4.Decidability.FiniteBases IS4.Decidability.RulePredecessors.
Import ListNotations.

(** Direct predecessors stay in the vocabulary. Their upward closure is
    explicit: no one-step rule-lifting theorem is assumed. *)
Definition rule_predecessor (Phi : list formula) (K : list tree)
    (r : rule_name) (C : tree) : Prop :=
  tree_within Phi C /\ exists Ps,
    rule r C Ps /\ Forall (basis_covers K) Ps.

Definition predecessor (Phi : list formula) (K : list tree) (C : tree) : Prop :=
  exists r, rule_predecessor Phi K r C.

Definition upward_closure (P : tree -> Prop) (C : tree) : Prop :=
  exists D, P D /\ sequent_embedding D C.

Definition all_rule_names : list rule_name :=
  [Id; BotInput; AndInput; AndOutput; OrInput; OrOutputLeft; OrOutputRight;
   ImpInput; ImpOutput; DiamondInput; BoxOutput; PropDiamond; PropBox].

Lemma all_rule_names_complete : forall r, In r all_rule_names.
Proof. intro r. destruct r; cbn; tauto. Qed.

Definition rule_predecessor_generators Phi K r : list tree :=
  flat_map (tuple_predecessors Phi r) (basis_tuples K (arity r)).

Definition predecessor_generators Phi K : list tree :=
  flat_map (rule_predecessor_generators Phi K) all_rule_names.

Definition rule_predecessor_basis Phi K r : list tree :=
  minimize_basis (rule_predecessor_generators Phi K r).

Definition predecessor_basis Phi K : list tree :=
  minimize_basis (predecessor_generators Phi K).

Lemma chosen_premises_covered : forall K Bs Ps,
  Forall (fun B => In B K) Bs -> Forall2 sequent_embedding Bs Ps ->
  Forall (basis_covers K) Ps.
Proof.
  intros K Bs Ps HK HE. induction HE; inversion HK; subst; constructor; auto.
  exists x. auto.
Qed.

Theorem rule_predecessor_generators_sound : forall Phi K r D,
  In D (rule_predecessor_generators Phi K r) -> rule_predecessor Phi K r D.
Proof.
  intros Phi K r D HD. apply in_flat_map in HD as [Bs [HB HD]].
  destruct (tuple_predecessors_sound Phi r Bs D HD) as [Ps [HR [HE HW]]].
  split; [exact HW|]. exists Ps. split; [exact HR|].
  eapply chosen_premises_covered; [|exact HE].
  now apply basis_tuples_sound in HB as [_ HB].
Qed.

Theorem rule_predecessor_generators_complete : forall Phi K r C,
  subformula_closed Phi -> rule_predecessor Phi K r C ->
  basis_covers (rule_predecessor_generators Phi K r) C.
Proof.
  intros Phi K r C HC [HW [Ps [HR HP]]].
  destruct (choose_basis_tuple K Ps HP) as [Bs [HB HE]].
  rewrite (rule_arity r C Ps HR) in HB.
  destruct (tuple_predecessors_complete Phi r C Ps Bs HC HW HR HE)
    as [D [HD HDC]].
  exists D. split; [|exact HDC]. apply in_flat_map. now exists Bs.
Qed.

Theorem predecessor_generators_sound : forall Phi K D,
  In D (predecessor_generators Phi K) -> predecessor Phi K D.
Proof.
  intros Phi K D HD. apply in_flat_map in HD as [r [_ HD]].
  exists r. now apply rule_predecessor_generators_sound.
Qed.

Theorem predecessor_generators_complete : forall Phi K C,
  subformula_closed Phi -> predecessor Phi K C ->
  basis_covers (predecessor_generators Phi K) C.
Proof.
  intros Phi K C HC [r HR].
  destruct (rule_predecessor_generators_complete Phi K r C HC HR) as [D [HD HE]].
  exists D. split; [|exact HE]. apply in_flat_map.
  exists r. split; [apply all_rule_names_complete|exact HD].
Qed.

Lemma generators_upward_spec : forall G P,
  (forall D, In D G -> P D) ->
  (forall D, P D -> basis_covers G D) ->
  forall C, basis_covers G C <-> upward_closure P C.
Proof.
  intros G P HS HC C. split.
  - intros [D [HD HE]]. exists D. auto.
  - intros [D [HD HDC]]. destruct (HC D HD) as [E [HE HED]].
    exists E. split; [exact HE|]. eapply sequent_embedding_trans; eassumption.
Qed.

Theorem rule_predecessor_generators_spec : forall Phi K r C,
  subformula_closed Phi ->
  (basis_covers (rule_predecessor_generators Phi K r) C <->
   upward_closure (rule_predecessor Phi K r) C).
Proof.
  intros Phi K r C HC. apply generators_upward_spec.
  - apply rule_predecessor_generators_sound.
  - intros D HD. now apply rule_predecessor_generators_complete.
Qed.

Theorem predecessor_generators_spec : forall Phi K C,
  subformula_closed Phi ->
  (basis_covers (predecessor_generators Phi K) C <->
   upward_closure (predecessor Phi K) C).
Proof.
  intros Phi K C HC. apply generators_upward_spec.
  - apply predecessor_generators_sound.
  - intros D HD. now apply predecessor_generators_complete.
Qed.

Lemma rule_predecessor_full : forall Phi K r C,
  rule_predecessor Phi K r C -> full C.
Proof. intros Phi K r C [_ [Ps [HR _]]]. now apply rule_full in HR. Qed.

Lemma predecessor_full : forall Phi K C, predecessor Phi K C -> full C.
Proof. intros Phi K C [r H]. now apply rule_predecessor_full in H. Qed.

Theorem rule_predecessor_generators_full : forall Phi K r,
  Forall full (rule_predecessor_generators Phi K r).
Proof.
  intros Phi K r. apply Forall_forall. intros D HD.
  apply rule_predecessor_generators_sound in HD. now apply rule_predecessor_full in HD.
Qed.

Theorem predecessor_generators_full : forall Phi K,
  Forall full (predecessor_generators Phi K).
Proof.
  intros Phi K. apply Forall_forall. intros D HD.
  apply predecessor_generators_sound in HD. now apply predecessor_full in HD.
Qed.

Theorem rule_predecessor_basis_spec : forall Phi K r C,
  subformula_closed Phi ->
  (basis_covers (rule_predecessor_basis Phi K r) C <->
   upward_closure (rule_predecessor Phi K r) C).
Proof.
  intros Phi K r C HC. unfold rule_predecessor_basis.
  rewrite minimize_basis_covers. now apply rule_predecessor_generators_spec.
Qed.

Theorem predecessor_basis_spec : forall Phi K C,
  subformula_closed Phi ->
  (basis_covers (predecessor_basis Phi K) C <->
   upward_closure (predecessor Phi K) C).
Proof.
  intros Phi K C HC. unfold predecessor_basis.
  rewrite minimize_basis_covers. now apply predecessor_generators_spec.
Qed.

Corollary rule_predecessor_basis_complete : forall Phi K r C,
  subformula_closed Phi -> rule_predecessor Phi K r C ->
  basis_covers (rule_predecessor_basis Phi K r) C.
Proof.
  intros Phi K r C HC HR. unfold rule_predecessor_basis.
  apply (proj2 (minimize_basis_covers _ _)).
  now apply rule_predecessor_generators_complete.
Qed.

Corollary predecessor_basis_complete : forall Phi K C,
  subformula_closed Phi -> predecessor Phi K C ->
  basis_covers (predecessor_basis Phi K) C.
Proof.
  intros Phi K C HC HR. unfold predecessor_basis.
  apply (proj2 (minimize_basis_covers _ _)).
  now apply predecessor_generators_complete.
Qed.

Theorem rule_predecessor_basis_members_sound : forall Phi K r D,
  In D (rule_predecessor_basis Phi K r) -> rule_predecessor Phi K r D.
Proof.
  intros Phi K r D HD. apply rule_predecessor_generators_sound.
  exact (minimize_basis_incl _ _ HD).
Qed.

Theorem predecessor_basis_members_sound : forall Phi K D,
  In D (predecessor_basis Phi K) -> predecessor Phi K D.
Proof.
  intros Phi K D HD. apply predecessor_generators_sound.
  exact (minimize_basis_incl _ _ HD).
Qed.

Theorem predecessor_basis_full_within : forall Phi K,
  Forall (fun D => full D /\ tree_within Phi D) (predecessor_basis Phi K).
Proof.
  intros Phi K. apply Forall_forall. intros D HD.
  apply predecessor_basis_members_sound in HD. split.
  - now apply predecessor_full in HD.
  - destruct HD as [r [HW _]]. exact HW.
Qed.

Theorem predecessor_basis_antichain : forall Phi K,
  basis_antichain (predecessor_basis Phi K).
Proof. intros. apply minimize_basis_antichain. Qed.

Theorem predecessor_basis_nodup : forall Phi K,
  NoDup (predecessor_basis Phi K).
Proof.
  intros Phi K. apply basis_antichain_nodup; [|apply predecessor_basis_antichain].
  eapply Forall_impl; [|apply predecessor_basis_full_within]. intros D [HF _]. exact HF.
Qed.

(** Decidable membership of the represented predecessor closure. *)
Definition predecessor_coversb Phi K C : bool :=
  basis_coversb (predecessor_basis Phi K) C.

Theorem predecessor_coversb_spec : forall Phi K C,
  subformula_closed Phi ->
  (predecessor_coversb Phi K C = true <->
   upward_closure (predecessor Phi K) C).
Proof.
  intros Phi K C HC. unfold predecessor_coversb.
  rewrite basis_coversb_spec. now apply predecessor_basis_spec.
Qed.

Definition predecessor_closure_dec Phi K C (HC : subformula_closed Phi) :
  {upward_closure (predecessor Phi K) C} +
  {~ upward_closure (predecessor Phi K) C}.
Proof.
  destruct (basis_covers_dec (predecessor_basis Phi K) C) as [H|H].
  - left. now apply (proj1 (predecessor_basis_spec Phi K C HC)).
  - right. intro HP. apply H. now apply (proj2 (predecessor_basis_spec Phi K C HC)).
Defined.

Theorem rule_predecessor_monotone : forall Phi K L r C,
  (forall P, basis_covers K P -> basis_covers L P) ->
  rule_predecessor Phi K r C -> rule_predecessor Phi L r C.
Proof.
  intros Phi K L r C HKL [HW [Ps [HR HP]]]. split; [exact HW|].
  exists Ps. split; [exact HR|]. eapply Forall_impl; [|exact HP]. auto.
Qed.

Theorem predecessor_monotone : forall Phi K L C,
  (forall P, basis_covers K P -> basis_covers L P) ->
  predecessor Phi K C -> predecessor Phi L C.
Proof.
  intros Phi K L C HKL [r HR]. exists r.
  eapply rule_predecessor_monotone; eassumption.
Qed.

Theorem predecessor_basis_monotone : forall Phi K L C,
  subformula_closed Phi ->
  (forall P, basis_covers K P -> basis_covers L P) ->
  basis_covers (predecessor_basis Phi K) C ->
  basis_covers (predecessor_basis Phi L) C.
Proof.
  intros Phi K L C HC HKL HK.
  apply (proj2 (predecessor_basis_spec Phi L C HC)).
  apply (proj1 (predecessor_basis_spec Phi K C HC)) in HK as [D [HD HE]].
  exists D. split; [|exact HE]. eapply predecessor_monotone; eassumption.
Qed.

Corollary predecessor_basis_extensional : forall Phi K L,
  subformula_closed Phi ->
  (forall C, basis_covers K C <-> basis_covers L C) ->
  forall C, basis_covers (predecessor_basis Phi K) C <->
    basis_covers (predecessor_basis Phi L) C.
Proof.
  intros Phi K L HC HKL C. split; apply predecessor_basis_monotone; auto;
    intros P HP; apply HKL; exact HP.
Qed.

Lemma empty_basis_premises : forall Ps,
  Forall (basis_covers []) Ps -> Ps = [].
Proof.
  intros [|P Ps] HP; [reflexivity|].
  inversion HP as [|? ? H _]. exfalso. now apply (basis_covers_nil P).
Qed.

Theorem predecessor_empty_basis : forall Phi C,
  predecessor Phi [] C <-> tree_within Phi C /\ exists r, rule r C [].
Proof.
  intros Phi C. split.
  - intros [r [HW [Ps [HR HP]]]]. apply empty_basis_premises in HP. subst Ps.
    split; [exact HW|]. now exists r.
  - intros [HW [r HR]]. exists r. split; [exact HW|].
    exists []. split; [exact HR|constructor].
Qed.

Corollary initial_predecessor_basis_spec : forall Phi C,
  subformula_closed Phi ->
  (basis_covers (predecessor_basis Phi []) C <->
   exists D r, tree_within Phi D /\ rule r D [] /\ sequent_embedding D C).
Proof.
  intros Phi C HC. rewrite (predecessor_basis_spec Phi [] C HC).
  split.
  - intros [D [HD HE]]. apply predecessor_empty_basis in HD as [HW [r HR]].
    exists D, r. auto.
  - intros [D [r [HW [HR HE]]]]. exists D. split; [|exact HE].
    apply predecessor_empty_basis. split; [exact HW|]. now exists r.
Qed.

Print Assumptions rule_predecessor_basis_spec.
Print Assumptions predecessor_basis_spec.
Print Assumptions predecessor_basis_antichain.
Print Assumptions predecessor_closure_dec.
Print Assumptions predecessor_basis_extensional.
Print Assumptions initial_predecessor_basis_spec.
