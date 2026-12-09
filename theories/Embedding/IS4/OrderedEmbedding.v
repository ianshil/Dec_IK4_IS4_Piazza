From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Embedding.TreeAddresses
  IS4.Embedding.Embedding IS4.Embedding.EmbeddingComposition.
Import ListNotations.

(** An auxiliary unrooted map. Prefix reflection and separation of sibling
    branches are a convenient compositional presentation of the exact
    topological conditions in [embedding_map]. *)
Record branching_map (S T : tree) (f : address -> address) : Prop := {
  branching_vertices : forall a, In a (tree_addresses S) ->
    In (f a) (tree_addresses T) /\
    incl (node_inputs S a) (node_inputs T (f a)) /\ output_preserved S T f a;
  branching_injective : forall a b,
    In a (tree_addresses S) -> In b (tree_addresses S) -> f a=f b -> a=b;
  branching_prefix : forall a b,
    In a (tree_addresses S) -> In b (tree_addresses S) ->
    (address_prefix (f a) (f b) <-> address_prefix a b);
  branching_separate : forall a b c,
    In (a,b) (tree_edges S) -> In (a,c) (tree_edges S) -> b<>c ->
    forall v, path_vertex (f a) (f b) v ->
      path_vertex (f a) (f c) v -> v=f a
}.

Lemma edge_same_target : forall a b c,
  address_edge a b -> address_edge c b -> a=c.
Proof.
  intros a b c [Hab Hlen] [Hcb Hlen'].
  destruct (prefix_comparable b a c Hab Hcb).
  - apply prefix_same_length; auto; lia.
  - symmetry. apply prefix_same_length; auto; lia.
Qed.



Lemma branching_embedding : forall S T f,
  branching_map S T f -> f []=[] -> embedding_map S T f.
Proof.
  intros S T f H Hroot. destruct H as [HV HI HP HS].
  assert (HE : forall a b, In (a,b) (tree_edges S) ->
    address_prefix (f a) (f b)).
  { intros a b He. apply tree_edges_spec in He. destruct He as [Ha [Hb [Hab _]]].
    now apply (HP a b Ha Hb). }
  constructor; auto.
  - intros [a b] He. simpl. split; [now apply HE|].
    intro Eq. apply tree_edges_spec in He. destruct He as [Ha [Hb Hab]].
    apply (proj2 (edge_strict _ _ Hab)). now apply HI.
  - intros [a b] [c d] He Hd Hneq v Hv. simpl.
    pose proof (proj1 (tree_edges_spec S a b) He) as [Ha [Hb Hab]].
    pose proof (proj1 (tree_edges_spec S c d) Hd) as [Hc [Hd' Hcd]].
    unfold shared_endpoint_image; simpl. split.
    + intros [[Hav Hvb] [Hcv Hvd]].
      destruct (address_eq_dec a c) as [Eq|Hac].
      * subst c. assert (Hbd : b<>d) by congruence.
        left. split; [now left|].
        exact (HS a b d He Hd Hbd v (conj Hav Hvb) (conj Hcv Hvd)).
      * destruct (prefix_comparable v (f a) (f c) Hav Hcv) as [Hac'|Hca'].
        -- apply (HP a c Ha Hc) in Hac'.
           assert (Hcb : address_prefix c b).
           { apply (HP c b Hc Hb). eapply prefix_trans; eassumption. }
           destruct (edge_endpoints a b c Hab (conj Hac' Hcb)) as [Eq|Eq];
             [congruence|subst c].
           right. split; [now left|]. now apply prefix_antisym.
        -- apply (HP c a Hc Ha) in Hca'.
           assert (Had : address_prefix a d).
           { apply (HP a d Ha Hd'). eapply prefix_trans; eassumption. }
           destruct (edge_endpoints c d a Hcd (conj Hca' Had)) as [Eq|Eq];
             [congruence|subst d].
           left. split; [now right|]. now apply prefix_antisym.
    + intros [[[Eq|Eq] ->]|[[Eq|Eq] ->]]; subst;
        unfold path_vertex; repeat split; auto using prefix_refl, HE.
  - intros [a b] He u Hu [[Hau Hneq1] [Hub Hneq2]]. simpl in *.
    apply tree_edges_spec in He. destruct He as [Ha [Hb Hab]].
    apply (HP a u Ha Hu) in Hau. apply (HP u b Hu Hb) in Hub.
    destruct (edge_endpoints a b u Hab (conj Hau Hub)); congruence.
Qed.

Lemma embedding_branching : forall S T f,
  embedding_map S T f -> branching_map S T f.
Proof.
  intros S T f H. constructor.
  - exact (embedding_vertices _ _ _ H).
  - exact (embedding_injective _ _ _ H).
  - intros a b Ha Hb. split.
    + intro Hab. assert (Hv : path_vertex (f []) (f b) (f a)).
      { split; [rewrite (embedding_root _ _ _ H); apply prefix_nil|exact Hab]. }
      exact (proj2 (embedding_image_on_path S T f [] b a H Hb Ha (prefix_nil b) Hv)).
    + now apply embedding_prefix with (S:=S) (T:=T).
  - intros a b c Hb Hc Hneq v Hv Hw.
    assert (HE : (a,b)<>(a,c)) by congruence.
    assert (HV : In v (tree_addresses T)).
    { eapply tree_addresses_prefix_closed; [exact (proj2 Hv)|].
      apply tree_edges_spec in Hb. exact (proj1 (embedding_vertices _ _ _ H b (proj1 (proj2 Hb)))). }
    pose proof (proj1 (embedding_intersections _ _ _ H (a,b) (a,c)
      Hb Hc HE v HV) (conj Hv Hw)) as HH.
    unfold shared_endpoint_image in HH. simpl in HH.
    destruct HH as [[_ Eq]|[[Eq|Eq] Hv']]; auto.
    + apply tree_edges_spec in Hb. destruct Hb as [_ [_ Hab]].
      exfalso. exact (proj2 (edge_strict _ _ Hab) (eq_sym Eq)).
    + contradiction.
Qed.

Definition descendant_embedding (s t : tree) : Prop :=
  exists c u, t = fill c u /\ homeomorphic_embedding s u.

Inductive ordered_forest_embedding : list tree -> list tree -> Prop :=
| ofe_nil : forall us, ordered_forest_embedding [] us
| ofe_skip : forall s ts us, ordered_forest_embedding ts us ->
    ordered_forest_embedding ts (s::us)
| ofe_match : forall s t ts us, descendant_embedding s t ->
    ordered_forest_embedding ts us -> ordered_forest_embedding (s::ts) (t::us).

Lemma descendant_embedding_child : forall s t G o ts,
  In t ts -> descendant_embedding s t ->
  descendant_embedding s (Node G o ts).
Proof.
  intros s t G o ts Ht [c [u [Eq HE]]].
  apply in_split in Ht. destruct Ht as [before [after ->]].
  exists (Under G o before c after), u. simpl. split; [now rewrite <- Eq|exact HE].
Qed.

Lemma descendant_embedding_root : forall s t,
  homeomorphic_embedding s t -> descendant_embedding s t.
Proof. intros s t H. exists Hole,t. auto. Qed.

Lemma node_address_child : forall G o ts i a,
  In (i::a) (tree_addresses (Node G o ts)) <->
  exists t, nth_error ts i=Some t /\ In a (tree_addresses t).
Proof.
  intros G o ts i a. rewrite tree_addresses_spec. cbn [subtree_at].
  destruct (nth_error ts i) as [t|] eqn:Ht.
  - rewrite <- tree_addresses_spec. split.
    + intro H. exists t. auto.
    + intros [u [Eq H]]. inversion Eq; subst. exact H.
  - split; [intros [s Eq]; discriminate|intros [t [Eq _]]; discriminate].
Qed.

Lemma edge_cons_iff : forall i j a b,
  address_edge (i::a) (j::b) <-> i=j /\ address_edge a b.
Proof.
  intros. unfold address_edge. rewrite prefix_cons_iff. cbn [length].
  intuition lia.
Qed.

Lemma path_cons_iff : forall i a b v,
  path_vertex (i::a) (i::b) v <->
  exists w, v=i::w /\ path_vertex a b w.
Proof.
  intros i a b [|j v]; unfold path_vertex.
  - split.
    + intros [[p Eq] _]. discriminate.
    + intros [w [Eq _]]. discriminate.
  - rewrite !prefix_cons_iff. split.
    + intros [[Eq H1] [_ H2]]. subst j. exists v. auto.
    + intros [w [Eq [H1 H2]]]. inversion Eq; subst. auto.
Qed.

Lemma branching_target_child : forall S t f G o ts i,
  nth_error ts i=Some t -> branching_map S t f ->
  branching_map S (Node G o ts) (fun a => i::f a).
Proof.
  intros S t f G o ts i Ht [HV HI HP HS]. constructor.
  - intros a Ha. destruct (HV a Ha) as [Hfa [Hinputs Houtput]]. split.
    + apply node_address_child. exists t. auto.
    + unfold output_preserved, node_inputs, node_output in *. cbn [subtree_at].
      rewrite Ht. auto.
  - intros a b Ha Hb Eq. apply (HI a b Ha Hb). now inversion Eq.
  - intros a b Ha Hb. rewrite prefix_cons_iff. specialize (HP a b Ha Hb). tauto.
  - intros a b c Hb Hc Hneq v Hv Hw.
    apply path_cons_iff in Hv, Hw.
    destruct Hv as [v' [-> Hv]], Hw as [w [Eq Hw]]. inversion Eq; subst w.
    f_equal. exact (HS a b c Hb Hc Hneq v' Hv Hw).
Qed.

Lemma branching_target_fill : forall c S T f,
  branching_map S T f -> exists g, branching_map S (fill c T) g.
Proof.
  induction c as [|G o before c IH after]; intros S T f Hf.
  - exists f. exact Hf.
  - destruct (IH S T f Hf) as [g Hg].
    exists (fun a=>length before::g a). simpl.
    eapply branching_target_child; [|exact Hg].
    rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
Qed.

Lemma descendant_branching : forall s t,
  descendant_embedding s t -> exists f, branching_map s t f.
Proof.
  intros s t [c [u [-> [f Hf]]]].
  exact (branching_target_fill c s u f (embedding_branching s u f Hf)).
Qed.

Lemma ordered_forest_maps : forall ts us,
  ordered_forest_embedding ts us ->
  exists ix : nat -> nat, exists fm : nat -> address -> address,
    (forall i j s t, nth_error ts i=Some s -> nth_error ts j=Some t ->
      ix i=ix j -> i=j) /\
    (forall i s, nth_error ts i=Some s ->
      exists t, nth_error us (ix i)=Some t /\ branching_map s t (fm i)).
Proof.
  intros ts us H. induction H as [us|s ts us H [ix [fm [HI HM]]]|s t ts us Hd H [ix [fm [HI HM]]]].
  - exists (fun i=>i), (fun _ a=>a). split.
    + intros i j s t Hi. destruct i; discriminate.
    + intros i s Hi. destruct i; discriminate.
  - exists (fun i=>S(ix i)), fm. split.
    + intros i j u v Hu Hv Eq. eapply HI; eauto.
    + intros i u Hu. exact (HM i u Hu).
  - destruct (descendant_branching s t Hd) as [f Hf].
    exists (fun i=>match i with 0=>0 | S j=>S(ix j) end),
      (fun i=>match i with 0=>f | S j=>fm j end).
    split.
    + intros [|i] [|j] u v Hu Hv Eq; cbn in *; try reflexivity; try discriminate.
      f_equal. eapply HI; eauto.
    + intros [|i] u Hu; cbn in *.
      * inversion Hu; subst. exists t. auto.
      * exact (HM i u Hu).
Qed.

Lemma node_edge_root : forall G o ts b,
  In ([],b) (tree_edges (Node G o ts)) ->
  exists i s, b=[i] /\ nth_error ts i=Some s.
Proof.
  intros G o ts b H. apply tree_edges_spec in H.
  destruct H as [_ [Hb [_ Hlen]]]. cbn [length] in Hlen.
  destruct b as [|i b]; [discriminate|].
  assert (b=[]) by (apply length_zero_iff_nil; cbn [length] in Hlen; lia).
  subst b. apply node_address_child in Hb. destruct Hb as [s [Hs _]].
  exists i,s. auto.
Qed.

Lemma node_edge_child : forall G o ts i a b,
  In (i::a,b) (tree_edges (Node G o ts)) ->
  exists s b', nth_error ts i=Some s /\ b=i::b' /\
    In (a,b') (tree_edges s).
Proof.
  intros G o ts i a b H. apply tree_edges_spec in H.
  destruct H as [Ha [Hb Hedge]]. destruct b as [|j b].
  - destruct Hedge as [[p Eq] _]. discriminate.
  - apply edge_cons_iff in Hedge. destruct Hedge as [Eq Hedge]. subst j.
    apply node_address_child in Ha, Hb.
    destruct Ha as [s [Hs Ha]], Hb as [u [Hu Hb]].
    rewrite Hs in Hu. inversion Hu; subst u.
    exists s,b. repeat split; auto. apply tree_edges_spec. auto.
Qed.

Definition graft_map (ix : nat -> nat) (fm : nat -> address -> address)
    (a : address) : address :=
  match a with []=>[] | i::p=>ix i::fm i p end.

Lemma branching_node_map : forall G D o p ts us ix fm,
  incl G D -> (forall A, o=Some A -> p=Some A) ->
  (forall i j s t, nth_error ts i=Some s -> nth_error ts j=Some t ->
    ix i=ix j -> i=j) ->
  (forall i s, nth_error ts i=Some s ->
    exists t, nth_error us (ix i)=Some t /\ branching_map s t (fm i)) ->
  branching_map (Node G o ts) (Node D p us) (graft_map ix fm).
Proof.
  intros G D o p ts us ix fm Hin Hout Hix Hfm. constructor.
  - intros [|i a] Ha; cbn [graft_map].
    + split; [apply tree_addresses_root|]. split; [exact Hin|].
      unfold output_preserved, node_output; cbn [subtree_at].
      destruct o as [A|]; [apply Hout; reflexivity|exact I].
    + apply node_address_child in Ha. destruct Ha as [s [Hs Ha]].
      destruct (Hfm i s Hs) as [t [Ht Hf]].
      destruct (branching_vertices _ _ _ Hf a Ha) as [HV [HI HO]].
      split; [apply node_address_child; exists t; auto|].
      unfold output_preserved, node_inputs, node_output in *. cbn [subtree_at graft_map].
      rewrite Hs,Ht. auto.
  - intros [|i a] [|j b] Ha Hb Eq; cbn [graft_map] in Eq;
      try reflexivity; try discriminate.
    apply node_address_child in Ha,Hb. destruct Ha as [s [Hs Ha]], Hb as [t [Ht Hb]].
    inversion Eq as [[Eix Ef]].
    assert (i=j) by (eapply Hix; eauto). subst j.
    rewrite Hs in Ht. inversion Ht; subst t.
    destruct (Hfm i s Hs) as [u [Hu Hf]]. f_equal.
    exact (branching_injective _ _ _ Hf a b Ha Hb Ef).
  - intros [|i a] [|j b] Ha Hb; cbn [graft_map].
    + split; intros; apply prefix_refl.
    + split; intros; apply prefix_nil.
    + split; intros [q Eq]; discriminate.
    + apply node_address_child in Ha,Hb.
      destruct Ha as [s [Hs Ha]], Hb as [t [Ht Hb]]. rewrite !prefix_cons_iff. split.
      * intros [Eix Hab]. assert (i=j) by (eapply Hix; eauto). subst j.
        rewrite Hs in Ht. inversion Ht; subst t.
        destruct (Hfm i s Hs) as [u [Hu Hf]]. split; [reflexivity|].
        now apply (branching_prefix _ _ _ Hf a b Ha Hb).
      * intros [Eq Hab]. subst j. rewrite Hs in Ht. inversion Ht; subst t.
        destruct (Hfm i s Hs) as [u [Hu Hf]]. split; [reflexivity|].
        now apply (branching_prefix _ _ _ Hf a b Ha Hb).
  - intros [|i a] b c He Hd Hneq v Hv Hw.
    + destruct (node_edge_root G o ts b He) as [i [s [-> Hs]]],
        (node_edge_root G o ts c Hd) as [j [t [-> Ht]]].
      cbn [graft_map] in *. destruct v as [|k v]; [reflexivity|].
      destruct Hv as [_ Hvb], Hw as [_ Hvc].
      apply prefix_cons_iff in Hvb,Hvc.
      destruct Hvb as [E1 _], Hvc as [E2 _].
      assert (i=j) by (eapply Hix; eauto; congruence). subst j. contradiction.
    + destruct (node_edge_child G o ts i a b He) as [s [b' [Hs [-> Heb]]]],
        (node_edge_child G o ts i a c Hd) as [t [c' [Ht [-> Hec]]]].
      rewrite Hs in Ht. inversion Ht; subst t.
      cbn [graft_map] in *.
      apply path_cons_iff in Hv,Hw.
      destruct Hv as [v' [-> Hv]], Hw as [w [Eq Hw]]. inversion Eq; subst w.
      destruct (Hfm i s Hs) as [u [Hu Hf]]. f_equal.
      assert (Hbc : b'<>c') by congruence.
      exact (branching_separate _ _ _ Hf a b' c' Heb Hec Hbc v' Hv Hw).
Qed.

Theorem ordered_embedding_node : forall G D o p ts us,
  incl G D -> (forall A, o=Some A -> p=Some A) ->
  ordered_forest_embedding ts us ->
  homeomorphic_embedding (Node G o ts) (Node D p us).
Proof.
  intros G D o p ts us Hin Hout Hforest.
  destruct (ordered_forest_maps ts us Hforest) as [ix [fm [HI HM]]].
  exists (graft_map ix fm). apply branching_embedding; [|reflexivity].
  now apply branching_node_map.
Qed.

Print Assumptions ordered_embedding_node.
