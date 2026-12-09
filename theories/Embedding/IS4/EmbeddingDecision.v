From Stdlib Require Import Lists.List Arith.PeanoNat.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Embedding.TreeAddresses IS4.Embedding.Embedding.
Import ListNotations.

Definition dec_and (P Q : Prop) (p : {P}+{~P}) (q : {Q}+{~Q}) :
  {P /\ Q}+{~(P /\ Q)}.
Proof. destruct p, q; [left|right|right|right]; tauto. Defined.
Definition dec_or (P Q : Prop) (p : {P}+{~P}) (q : {Q}+{~Q}) :
  {P \/ Q}+{~(P \/ Q)}.
Proof. destruct p, q; [left|left|left|right]; tauto. Defined.
Definition dec_imp (P Q : Prop) (p : {P}+{~P}) (q : {Q}+{~Q}) :
  {P -> Q}+{~(P -> Q)}.
Proof. destruct p, q; [left|right|left|left]; tauto. Defined.
Definition dec_iff (P Q : Prop) (p : {P}+{~P}) (q : {Q}+{~Q}) :
  {P <-> Q}+{~(P <-> Q)}.
Proof. destruct p, q; [left|right|right|left]; tauto. Defined.
Definition dec_not (P : Prop) (p : {P}+{~P}) : {~P}+{~~P}.
Proof. destruct p; [right|left]; tauto. Defined.

Definition finite_forall_dec {A : Type} (xs : list A) (P : A -> Prop)
    (d : forall a, {P a}+{~P a}) :
  {forall a, In a xs -> P a}+{~forall a, In a xs -> P a}.
Proof.
  destruct (Forall_dec P d xs) as [H|H].
  - left. now apply Forall_forall.
  - right. intro K. apply H. now apply Forall_forall.
Defined.

Definition strict_prefix_dec (a b : address) : {strict_prefix a b}+{~strict_prefix a b} :=
  dec_and _ _ (prefix_dec a b) (dec_not _ (address_eq_dec a b)).
Definition path_vertex_dec (a b v : address) : {path_vertex a b v}+{~path_vertex a b v} :=
  dec_and _ _ (prefix_dec a v) (prefix_dec v b).
Definition path_internal_dec (a b v : address) : {path_internal a b v}+{~path_internal a b v} :=
  dec_and _ _ (strict_prefix_dec a v) (strict_prefix_dec v b).
Definition edge_eq_dec : forall e d : address * address, {e=d}+{e<>d}.
Proof. decide equality; apply address_eq_dec. Defined.

Definition output_preserved_dec S T f a :
  {output_preserved S T f a}+{~output_preserved S T f a}.
Proof.
  unfold output_preserved. destruct (node_output S a) as [A|]; [|left; exact I].
  decide equality. apply formula_eq_dec.
Defined.

Definition shared_endpoint_image_dec f e d v :
  {shared_endpoint_image f e d v}+{~shared_endpoint_image f e d v} :=
  dec_or _ _
    (dec_and _ _ (dec_or _ _ (address_eq_dec (fst e) (fst d))
      (address_eq_dec (fst e) (snd d))) (address_eq_dec v (f (fst e))))
    (dec_and _ _ (dec_or _ _ (address_eq_dec (snd e) (fst d))
      (address_eq_dec (snd e) (snd d))) (address_eq_dec v (f (snd e)))).

Definition vertices_condition_dec S T f :
  {forall a, In a (tree_addresses S) ->
    In (f a) (tree_addresses T) /\
    incl (node_inputs S a) (node_inputs T (f a)) /\ output_preserved S T f a}+
  {~forall a, In a (tree_addresses S) ->
    In (f a) (tree_addresses T) /\
    incl (node_inputs S a) (node_inputs T (f a)) /\ output_preserved S T f a}.
Proof.
  apply finite_forall_dec. intro a. apply dec_and.
  - apply in_dec, address_eq_dec.
  - apply dec_and.
    + apply finite_forall_dec. intro A. apply in_dec, formula_eq_dec.
    + apply output_preserved_dec.
Defined.

Definition injective_condition_dec (S : tree) (f : address -> address) :
  {forall a b, In a (tree_addresses S) -> In b (tree_addresses S) -> f a=f b -> a=b}+
  {~forall a b, In a (tree_addresses S) -> In b (tree_addresses S) -> f a=f b -> a=b}.
Proof.
  assert (D : {forall a, In a (tree_addresses S) ->
    forall b, In b (tree_addresses S) -> f a=f b -> a=b}+
    {~forall a, In a (tree_addresses S) ->
    forall b, In b (tree_addresses S) -> f a=f b -> a=b}).
  { apply finite_forall_dec. intro a. apply finite_forall_dec. intro b.
    apply dec_imp; apply address_eq_dec. }
  destruct D as [H|H].
  - left. intros a b Ha Hb. exact (H a Ha b Hb).
  - right. intro K. apply H. intros a Ha b Hb. exact (K a b Ha Hb).
Defined.

Definition edges_condition_dec S f :
  {forall e, In e (tree_edges S) -> strict_prefix (f (fst e)) (f (snd e))}+
  {~forall e, In e (tree_edges S) -> strict_prefix (f (fst e)) (f (snd e))}.
Proof. apply finite_forall_dec. intros [a b]. apply strict_prefix_dec. Defined.

Definition intersections_condition_dec S T f :
  {forall e d, In e (tree_edges S) -> In d (tree_edges S) -> e<>d ->
    forall v, In v (tree_addresses T) ->
    (path_vertex (f (fst e)) (f (snd e)) v /\
     path_vertex (f (fst d)) (f (snd d)) v <-> shared_endpoint_image f e d v)}+
  {~forall e d, In e (tree_edges S) -> In d (tree_edges S) -> e<>d ->
    forall v, In v (tree_addresses T) ->
    (path_vertex (f (fst e)) (f (snd e)) v /\
     path_vertex (f (fst d)) (f (snd d)) v <-> shared_endpoint_image f e d v)}.
Proof.
  assert (D : {forall e, In e (tree_edges S) ->
    forall d, In d (tree_edges S) -> e<>d ->
    forall v, In v (tree_addresses T) ->
    (path_vertex (f (fst e)) (f (snd e)) v /\
     path_vertex (f (fst d)) (f (snd d)) v <-> shared_endpoint_image f e d v)}+
    {~forall e, In e (tree_edges S) ->
    forall d, In d (tree_edges S) -> e<>d ->
    forall v, In v (tree_addresses T) ->
    (path_vertex (f (fst e)) (f (snd e)) v /\
     path_vertex (f (fst d)) (f (snd d)) v <-> shared_endpoint_image f e d v)}).
  { apply finite_forall_dec. intro e. apply finite_forall_dec. intro d.
    apply dec_imp; [apply dec_not, edge_eq_dec|].
    apply finite_forall_dec. intro v. apply dec_iff.
    - apply dec_and; apply path_vertex_dec.
    - apply shared_endpoint_image_dec. }
  destruct D as [H|H].
  - left. intros e d He Hd. exact (H e He d Hd).
  - right. intro K. apply H. intros e He d Hd. exact (K e d He Hd).
Defined.

Definition internal_condition_dec S f :
  {forall e, In e (tree_edges S) -> forall a, In a (tree_addresses S) ->
    ~path_internal (f (fst e)) (f (snd e)) (f a)}+
  {~forall e, In e (tree_edges S) -> forall a, In a (tree_addresses S) ->
    ~path_internal (f (fst e)) (f (snd e)) (f a)}.
Proof.
  apply finite_forall_dec. intro e. apply finite_forall_dec. intro a.
  apply dec_not, path_internal_dec.
Defined.

(** Every condition is checked by finite quantification over actual vertices
    and edges; no bound on modal depth and no classical axiom is used. *)
Definition embedding_map_dec S T f : {embedding_map S T f}+{~embedding_map S T f}.
Proof.
  destruct (vertices_condition_dec S T f) as [HV|HV];
    [|right; intro H; apply HV; exact (embedding_vertices _ _ _ H)].
  destruct (injective_condition_dec S f) as [HI|HI];
    [|right; intro H; apply HI; exact (embedding_injective _ _ _ H)].
  destruct (address_eq_dec (f []) []) as [HR|HR];
    [|right; intro H; apply HR; exact (embedding_root _ _ _ H)].
  destruct (edges_condition_dec S f) as [HE|HE];
    [|right; intro H; apply HE; exact (embedding_edges _ _ _ H)].
  destruct (intersections_condition_dec S T f) as [HX|HX];
    [|right; intro H; apply HX; exact (embedding_intersections _ _ _ H)].
  destruct (internal_condition_dec S f) as [HN|HN];
    [|right; intro H; apply HN; exact (embedding_internal _ _ _ H)].
  left. constructor; assumption.
Defined.

Fixpoint image_vectors (vs : list address) (n : nat) : list (list address) :=
  match n with
  | 0 => [[]]
  | S k => flat_map (fun v => map (cons v) (image_vectors vs k)) vs
  end.

Lemma image_vectors_complete : forall vs xs,
  Forall (fun a => In a vs) xs -> In xs (image_vectors vs (length xs)).
Proof.
  intros vs xs H. induction H; simpl; [now left|].
  apply in_flat_map. exists x. split; [exact H|]. apply in_map. exact IHForall.
Qed.

Fixpoint table_map (keys values : list address) (a : address) : address :=
  match keys, values with
  | k::ks, v::vs => if address_eq_dec a k then v else table_map ks vs a
  | _, _ => []
  end.

Lemma table_map_agrees : forall keys f a,
  In a keys -> table_map keys (map f keys) a = f a.
Proof.
  induction keys as [|k ks IH]; intros f a Ha; simpl in *; [contradiction|].
  destruct (address_eq_dec a k) as [->|Hneq]; [reflexivity|].
  apply IH. destruct Ha; [congruence|assumption].
Qed.

Lemma embedding_has_finite_table : forall S T f,
  embedding_map S T f ->
  exists values, In values (image_vectors (tree_addresses T) (length (tree_addresses S))) /\
    embedding_map S T (table_map (tree_addresses S) values).
Proof.
  intros S T f H. exists (map f (tree_addresses S)). split.
  - rewrite <- (length_map f (tree_addresses S)). apply image_vectors_complete.
    apply Forall_map, Forall_forall. intros a Ha.
    exact (proj1 (embedding_vertices _ _ _ H a Ha)).
  - eapply embedding_map_ext; [|exact H].
    intros a Ha. symmetry. now apply table_map_agrees.
Qed.

(** Exhaustive finite search returns a certified witness when successful. *)
Definition homeomorphic_embedding_dec S T :
  {homeomorphic_embedding S T}+{~homeomorphic_embedding S T}.
Proof.
  destruct (Exists_dec
    (fun values => embedding_map S T (table_map (tree_addresses S) values))
    (image_vectors (tree_addresses T) (length (tree_addresses S)))
    (fun values => embedding_map_dec S T (table_map (tree_addresses S) values))) as [H|H].
  - left. apply Exists_exists in H. destruct H as [values [_ H]].
    exists (table_map (tree_addresses S) values). exact H.
  - right. intros [f Hf]. destruct (embedding_has_finite_table S T f Hf) as [values [Hv He]].
    apply H, Exists_exists. now exists values.
Defined.

Definition homeomorphic_embeddingb S T : bool :=
  if homeomorphic_embedding_dec S T then true else false.

Theorem homeomorphic_embeddingb_spec : forall S T,
  homeomorphic_embeddingb S T = true <-> homeomorphic_embedding S T.
Proof.
  intros S T. unfold homeomorphic_embeddingb.
  destruct (homeomorphic_embedding_dec S T); intuition discriminate.
Qed.

Definition sequent_embedding_dec S T : {sequent_embedding S T}+{~sequent_embedding S T} :=
  dec_and _ _ (Nat.eq_dec (outputs S) 1)
    (dec_and _ _ (Nat.eq_dec (outputs T) 1) (homeomorphic_embedding_dec S T)).

Print Assumptions homeomorphic_embedding_dec.
Print Assumptions homeomorphic_embeddingb_spec.
Print Assumptions sequent_embedding_dec.
