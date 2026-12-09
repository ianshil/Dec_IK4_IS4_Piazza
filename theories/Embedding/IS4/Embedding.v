From Stdlib Require Import Lists.List.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Embedding.TreeAddresses.
Import ListNotations.

Definition shared_endpoint_image (f : address -> address)
    (e d : address * address) (v : address) : Prop :=
  ((fst e = fst d \/ fst e = snd d) /\ v = f (fst e)) \/
  ((snd e = fst d \/ snd e = snd d) /\ v = f (snd e)).

Definition output_preserved (S T : tree) (f : address -> address) (a : address) : Prop :=
  match node_output S a with
  | None => True
  | Some A => node_output T (f a) = Some A
  end.

(** Piazza's four geometric conditions, with the two parts of clause (iv)
    separated. A total address function is used only on actual source
    vertices. On full sequents, output_preserved maps the unique output
    vertex to the unique target output with the same formula.

    Unmarked source nodes impose no extra output constraint: this extends
    the relation to fragments without restricting its full-sequent instance. *)
Record embedding_map (S T : tree) (f : address -> address) : Prop := {
  embedding_vertices : forall a, In a (tree_addresses S) ->
    In (f a) (tree_addresses T) /\
    incl (node_inputs S a) (node_inputs T (f a)) /\ output_preserved S T f a;
  embedding_injective : forall a b,
    In a (tree_addresses S) -> In b (tree_addresses S) -> f a=f b -> a=b;
  embedding_root : f []=[];
  embedding_edges : forall e, In e (tree_edges S) ->
    strict_prefix (f (fst e)) (f (snd e));
  embedding_intersections : forall e d,
    In e (tree_edges S) -> In d (tree_edges S) -> e<>d ->
    forall v, In v (tree_addresses T) ->
    (path_vertex (f (fst e)) (f (snd e)) v /\
     path_vertex (f (fst d)) (f (snd d)) v <-> shared_endpoint_image f e d v);
  embedding_internal : forall e, In e (tree_edges S) ->
    forall a, In a (tree_addresses S) ->
    ~ path_internal (f (fst e)) (f (snd e)) (f a)
}.

Definition homeomorphic_embedding (S T : tree) : Prop :=
  exists f, embedding_map S T f.

(** The exact domain of Piazza's definition: exactly one output at each end. *)
Definition sequent_embedding (S T : tree) : Prop :=
  full S /\ full T /\ homeomorphic_embedding S T.

Lemma identity_embedding_map : forall S, embedding_map S S (fun a => a).
Proof.
  intro S. constructor.
  - intros a Ha. repeat split; auto using incl_refl.
    unfold output_preserved. destruct (node_output S a); auto.
  - auto.
  - reflexivity.
  - intros [a b] H. apply tree_edges_spec in H. simpl. apply edge_strict. tauto.
  - intros [a b] [c d] He Hd Hneq v Hv.
    apply tree_edges_spec in He. apply tree_edges_spec in Hd.
    destruct He as [_ [_ He]]. destruct Hd as [_ [_ Hd]].
    unfold shared_endpoint_image; simpl. split.
    + intros [H1 H2]. destruct (edge_endpoints _ _ _ He H1),
        (edge_endpoints _ _ _ Hd H2); subst; auto.
    + intros [[[H|H] ->]|[[H|H] ->]]; subst;
        unfold path_vertex; repeat split; try apply prefix_refl;
        destruct He, Hd; assumption.
  - intros [a b] He v Hv. apply tree_edges_spec in He. simpl.
    apply edge_has_no_internal_vertex. tauto.
Qed.

Theorem homeomorphic_embedding_refl : forall S, homeomorphic_embedding S S.
Proof. intro S. exists (fun a => a). apply identity_embedding_map. Qed.

Theorem sequent_embedding_refl : forall S, full S -> sequent_embedding S S.
Proof. intros S H. repeat split; auto using homeomorphic_embedding_refl. Qed.

Lemma embedding_representing_path : forall S T f e,
  embedding_map S T f -> In e (tree_edges S) ->
  address_reaches T (f (fst e)) (f (snd e)) /\ f (fst e)<>f (snd e).
Proof.
  intros S T f [a b] H He.
  pose proof (embedding_edges _ _ _ H (a,b) He) as [HP Hneq].
  apply tree_edges_spec in He. destruct He as [Ha [Hb Hedge]].
  split; [|exact Hneq]. apply prefix_address_reaches; [|exact HP].
  exact (proj1 (embedding_vertices _ _ _ H b Hb)).
Qed.

(** Finite tables may change a function outside the source vertex set.
    Such changes have no effect on any embedding condition. *)
Lemma embedding_map_ext : forall S T f g,
  (forall a, In a (tree_addresses S) -> f a=g a) ->
  embedding_map S T f -> embedding_map S T g.
Proof.
  intros S T f g HE H. destruct H as [HV HI HR HP HX HN].
  assert (HEdge : forall e, In e (tree_edges S) ->
    f (fst e)=g (fst e) /\ f (snd e)=g (snd e)).
  { intros [a b] Ha. apply tree_edges_spec in Ha. simpl. split; apply HE; tauto. }
  constructor.
  - intros a Ha. specialize (HV a Ha). unfold output_preserved in *.
    now rewrite (HE a Ha) in HV.
  - intros a b Ha Hb H. apply HI; auto. now rewrite (HE a Ha), (HE b Hb).
  - rewrite <- (HE [] (tree_addresses_root S)). exact HR.
  - intros e He. destruct (HEdge e He) as [H1 H2].
    specialize (HP e He). now rewrite H1, H2 in HP.
  - intros e d He Hd Hneq v Hv.
    destruct (HEdge e He) as [H1 H2]. destruct (HEdge d Hd) as [H3 H4].
    specialize (HX e d He Hd Hneq v Hv). unfold shared_endpoint_image in *.
    now rewrite H1, H2, H3, H4 in HX.
  - intros e He a Ha. destruct (HEdge e He) as [H1 H2].
    specialize (HN e He a Ha). now rewrite H1, H2, (HE a Ha) in HN.
Qed.
