From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents.
Import ListNotations.

(** Addresses identify occurrences, so even identical siblings have distinct
    vertices. Child indices are only a concrete presentation, not an order
    constraint on embeddings. *)
Definition address := list nat.
Definition address_eq_dec : forall a b : address, {a=b}+{a<>b} :=
  list_eq_dec Nat.eq_dec.

Fixpoint subtree_at (t : tree) (a : address) : option tree :=
  match a with
  | [] => Some t
  | i::p => match t with Node _ _ ts =>
      match nth_error ts i with None => None | Some s => subtree_at s p end
    end
  end.

Fixpoint child_addresses (f : tree -> list address) (n : nat) (ts : list tree) : list address :=
  match ts with
  | [] => []
  | t::rest => map (cons n) (f t) ++ child_addresses f (S n) rest
  end.

Fixpoint tree_addresses (t : tree) : list address :=
  match t with Node _ _ ts => [] :: child_addresses tree_addresses 0 ts end.

Lemma child_addresses_spec : forall f ts n a,
  In a (child_addresses f n ts) <->
  exists i t p, nth_error ts i = Some t /\ In p (f t) /\ a = (n+i)::p.
Proof.
  intros f ts. induction ts as [|s ts IH]; intros n a; simpl.
  - split; [tauto|]. intros [i [t [p [H _]]]]. destruct i; discriminate.
  - rewrite in_app_iff, in_map_iff, IH. split.
    + intros [[p [<- Hp]]|[i [t [p [Ht [Hp ->]]]]]].
      * exists 0, s, p. simpl. rewrite Nat.add_0_r. auto.
      * exists (S i), t, p. simpl. replace (n+S i) with (S n+i) by lia. auto.
    + intros [i [t [p [Ht [Hp ->]]]]]. destruct i.
      * simpl in Ht. inversion Ht; subst. left. exists p. rewrite Nat.add_0_r. auto.
      * right. exists i, t, p. simpl in Ht. replace (S n+i) with (n+S i) by lia. auto.
Qed.

Lemma tree_addresses_spec : forall a t,
  In a (tree_addresses t) <-> exists s, subtree_at t a = Some s.
Proof.
  induction a as [|i p IH]; intros [G o ts]; simpl.
  - split; [intros _; eexists; reflexivity|auto].
  - rewrite child_addresses_spec. split.
    + intros [H|[j [s [q [Hs [Hq Heq]]]]]]; [discriminate|].
      simpl in Heq. inversion Heq; subst. rewrite Hs. now apply IH.
    + intros [s H]. destruct (nth_error ts i) as [u|] eqn:Hu; [|discriminate].
      right. exists i, u, p. repeat split; auto. apply IH. now exists s.
Qed.

Definition node_inputs (t : tree) (a : address) : list formula :=
  match subtree_at t a with Some (Node G _ _) => G | None => [] end.
Definition node_output (t : tree) (a : address) : option formula :=
  match subtree_at t a with Some (Node _ o _) => o | None => None end.

(** In a rooted tree, an edge and its unique directed path can be described
    entirely by addresses. Path endpoints are included. *)
Definition address_prefix (a b : address) : Prop := exists p, b = a ++ p.
Definition strict_prefix (a b : address) : Prop := address_prefix a b /\ a<>b.
Definition address_edge (a b : address) : Prop :=
  address_prefix a b /\ length b = S (length a).
Definition path_vertex (a b v : address) : Prop :=
  address_prefix a v /\ address_prefix v b.
Definition path_internal (a b v : address) : Prop :=
  strict_prefix a v /\ strict_prefix v b.

Lemma prefix_refl : forall a, address_prefix a a.
Proof. intro a. exists []. now rewrite app_nil_r. Qed.
Lemma prefix_trans : forall a b c,
  address_prefix a b -> address_prefix b c -> address_prefix a c.
Proof.
  intros a b c [p ->] [q ->]. exists (p++q). now rewrite app_assoc.
Qed.
Lemma prefix_length : forall a b, address_prefix a b -> length a <= length b.
Proof. intros a b [p ->]. rewrite length_app. lia. Qed.
Lemma prefix_same_length : forall a b,
  address_prefix a b -> length a = length b -> a=b.
Proof.
  intros a b [p ->] H. rewrite length_app in H.
  assert (length p=0) by lia. apply length_zero_iff_nil in H0. subst. now rewrite app_nil_r.
Qed.
Lemma prefix_antisym : forall a b,
  address_prefix a b -> address_prefix b a -> a=b.
Proof.
  intros a b H K. apply prefix_same_length; [exact H|].
  pose proof (prefix_length _ _ H). pose proof (prefix_length _ _ K). lia.
Qed.
Lemma strict_prefix_length : forall a b,
  strict_prefix a b -> length a < length b.
Proof.
  intros a b [HP HN]. pose proof (prefix_length _ _ HP).
  assert (length a <> length b) by (intro HE; apply HN; now apply prefix_same_length).
  lia.
Qed.

Lemma prefix_firstn : forall a b,
  address_prefix a b <-> firstn (length a) b = a.
Proof.
  intros a b. split.
  - intros [p ->]. rewrite firstn_app, firstn_all, Nat.sub_diag. simpl. apply app_nil_r.
  - intro H. exists (skipn (length a) b).
    pose proof (firstn_skipn (length a) b) as E. rewrite H in E. symmetry. exact E.
Qed.

Definition prefix_dec (a b : address) : {address_prefix a b}+{~address_prefix a b}.
Proof.
  destruct (address_eq_dec (firstn (length a) b) a) as [H|H].
  - left. now apply prefix_firstn.
  - right. intro HP. apply H. now apply prefix_firstn.
Defined.

Lemma edge_endpoints : forall a b v,
  address_edge a b -> path_vertex a b v -> v=a \/ v=b.
Proof.
  intros a b v [HP HL] [HV HW].
  pose proof (prefix_length _ _ HV). pose proof (prefix_length _ _ HW).
  destruct (Nat.eq_dec (length a) (length v)) as [HE|HE].
  - left. symmetry. now apply prefix_same_length.
  - right. apply prefix_same_length; [exact HW|lia].
Qed.

Lemma edge_strict : forall a b, address_edge a b -> strict_prefix a b.
Proof. intros a b [HP HL]. split; [exact HP|]. intro HE. subst. lia. Qed.

Lemma edge_has_no_internal_vertex : forall a b v,
  address_edge a b -> ~path_internal a b v.
Proof.
  intros a b v [_ HL] [HV HW].
  apply strict_prefix_length in HV. apply strict_prefix_length in HW. lia.
Qed.

(** Explicit finite edge list. Its definition keeps the geometric interface
    independent of any particular traversal of the children. *)
Definition address_edge_dec (a b : address) : {address_edge a b}+{~address_edge a b}.
Proof.
  destruct (prefix_dec a b), (Nat.eq_dec (length b) (S (length a)));
    unfold address_edge; [left|right|right|right]; tauto.
Defined.
Definition tree_edges (t : tree) : list (address * address) :=
  filter (fun e => if address_edge_dec (fst e) (snd e) then true else false)
    (list_prod (tree_addresses t) (tree_addresses t)).

Lemma tree_edges_spec : forall t a b,
  In (a,b) (tree_edges t) <->
  In a (tree_addresses t) /\ In b (tree_addresses t) /\ address_edge a b.
Proof.
  intros t a b. unfold tree_edges. rewrite filter_In, in_prod_iff. simpl.
  destruct (address_edge_dec a b); simpl; intuition discriminate.
Qed.

Lemma tree_addresses_root : forall t, In [] (tree_addresses t).
Proof. intros [G o ts]. now left. Qed.

Lemma subtree_at_append : forall a t p,
  subtree_at t (a++p) =
  match subtree_at t a with Some s => subtree_at s p | None => None end.
Proof.
  induction a as [|i a IH]; intros [G o ts] p; simpl; [reflexivity|].
  destruct (nth_error ts i); [apply IH|reflexivity].
Qed.

Lemma tree_addresses_prefix_closed : forall t a b,
  address_prefix a b -> In b (tree_addresses t) -> In a (tree_addresses t).
Proof.
  intros t a b [p ->] HB. apply tree_addresses_spec in HB.
  destruct HB as [u H]. rewrite subtree_at_append in H.
  apply tree_addresses_spec. destruct (subtree_at t a) as [v|];
    [now exists v|discriminate].
Qed.

Lemma address_edge_child : forall a b,
  address_edge a b <-> exists i, b=a++[i].
Proof.
  intros a b. split.
  - intros [[p ->] H]. rewrite length_app in H.
    destruct p as [|i p]; [simpl in H; lia|].
    assert (length p=0) by (simpl in H; lia).
    apply length_zero_iff_nil in H0. subst. now exists i.
  - intros [i ->]. split; [now exists [i]|]. rewrite length_app. simpl. lia.
Qed.

(** The interval predicates above coincide with directed paths in the
    actual finite tree, rather than paths through nonexistent addresses. *)
Inductive address_reaches (t : tree) : address -> address -> Prop :=
| reaches_refl : forall a, In a (tree_addresses t) -> address_reaches t a a
| reaches_step : forall a b c, In (a,b) (tree_edges t) ->
    address_reaches t b c -> address_reaches t a c.

Lemma address_reaches_prefix : forall t a b,
  address_reaches t a b -> address_prefix a b.
Proof.
  intros t a b H. induction H; [apply prefix_refl|].
  apply tree_edges_spec in H. destruct H as [_ [_ [HP _]]].
  eapply prefix_trans; eassumption.
Qed.

Lemma prefix_address_reaches : forall t a b,
  In b (tree_addresses t) -> address_prefix a b -> address_reaches t a b.
Proof.
  intros t a b HB [p ->]. revert a HB. induction p as [|i p IH]; intros a HB.
  - rewrite app_nil_r in *. now apply reaches_refl.
  - assert (E : a ++ i::p = (a++[i])++p) by (rewrite <- app_assoc; reflexivity).
    assert (Ha : In a (tree_addresses t)).
    { eapply tree_addresses_prefix_closed; [|exact HB]. now exists (i::p). }
    assert (Hi : In (a++[i]) (tree_addresses t)).
    { eapply tree_addresses_prefix_closed; [|exact HB]. exists p. exact E. }
    eapply reaches_step with (b:=a++[i]).
    + apply tree_edges_spec. repeat split; auto.
      * now exists [i].
      * rewrite length_app. simpl. lia.
    + rewrite E in *. now apply IH.
Qed.

Theorem path_vertex_actual : forall t a b v,
  In b (tree_addresses t) ->
  (path_vertex a b v <-> address_reaches t a v /\ address_reaches t v b).
Proof.
  intros t a b v HB. split.
  - intros [HA HV]. split; apply prefix_address_reaches; auto.
    eapply tree_addresses_prefix_closed; eassumption.
  - intros [HA HV]. split; now apply address_reaches_prefix in HA, HV.
Qed.
