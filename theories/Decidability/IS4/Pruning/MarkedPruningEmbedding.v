From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Embedding.TreeAddresses
  IS4.Embedding.Embedding IS4.Embedding.EmbeddingComposition IS4.Embedding.OrderedEmbedding IS4.Decidability.Pruning.MarkedPruning.
Import ListNotations.

Definition marked_coverage (mark : address -> bool)
    (select : address -> list formula -> list formula)
    (D C : tree) (f : address -> address) : Prop :=
  forall a, In a (tree_addresses C) -> mark a=true ->
    exists b, In b (tree_addresses D) /\ f b=a /\
      node_inputs D b=select a (node_inputs C a) /\
      node_output D b=node_output C a.

Definition pruning_certificate (mark : address -> bool)
    (select : address -> list formula -> list formula)
    (C : tree) (result : option tree) : Prop :=
  match result with
  | None => forall a, In a (tree_addresses C) -> mark a=false
  | Some D => exists f, branching_map D C f /\ marked_coverage mark select D C f
  end.

Definition forest_pruning_maps (mark : address -> bool)
    (select : address -> list formula -> list formula)
    (n : nat) (ts ds : list tree) : Prop :=
  exists ix : nat -> nat, exists fm : nat -> address -> address,
    (forall j k d e, nth_error ds j=Some d -> nth_error ds k=Some e ->
      ix j=ix k -> j=k) /\
    (forall j d, nth_error ds j=Some d ->
      exists t, nth_error ts (ix j)=Some t /\ branching_map d t (fm j)) /\
    (forall i t a, nth_error ts i=Some t -> In a (tree_addresses t) ->
      mark ((n+i)::a)=true ->
      exists j d b, nth_error ds j=Some d /\ In b (tree_addresses d) /\
        ix j=i /\ fm j b=a /\
        node_inputs d b=select ((n+i)::a) (node_inputs t a) /\
        node_output d b=node_output t a).

Lemma forest_pruning_nil : forall mark select n,
  forest_pruning_maps mark select n [] [].
Proof.
  intros. exists (fun i=>i), (fun _ a=>a). split.
  - intros j k d e Hj. destruct j; discriminate.
  - split.
    + intros j d Hj. destruct j; discriminate.
    + intros i t a Hi. destruct i; discriminate.
Qed.

Lemma forest_pruning_discard : forall mark select n t ts ds,
  (forall a, In a (tree_addresses t) -> mark (n::a)=false) ->
  forest_pruning_maps mark select (S n) ts ds ->
  forest_pruning_maps mark select n (t::ts) ds.
Proof.
  intros mark select n t ts ds Hnone [ix [fm [HI [HM HC]]]].
  exists (fun j=>S(ix j)), fm. split.
  - intros j k d e Hj Hk Eq. eapply HI; eauto.
  - split.
    + intros j d Hj. exact (HM j d Hj).
    + intros [|i] u a Hu Ha Hmark; cbn in Hu.
      * inversion Hu; subst u. rewrite Nat.add_0_r in Hmark.
        rewrite (Hnone a Ha) in Hmark. discriminate.
      * replace (n+S i) with (S n+i) in Hmark by lia.
        destruct (HC i u a Hu Ha Hmark) as [j [d [b [Hj [Hb [Hix [Hfm [Hin Hout]]]]]]]].
        exists j,d,b. repeat split; auto. replace (n+S i) with (S n+i) by lia. exact Hin.
Qed.

Lemma forest_pruning_keep : forall mark select n t d ts ds f,
  branching_map d t f ->
  marked_coverage (fun a=>mark(n::a)) (fun a G=>select(n::a)G) d t f ->
  forest_pruning_maps mark select (S n) ts ds ->
  forest_pruning_maps mark select n (t::ts) (d::ds).
Proof.
  intros mark select n t d ts ds f Hf Hcovered [ix [fm [HI [HM HC]]]].
  exists (fun j=>match j with 0=>0 | S k=>S(ix k) end),
    (fun j=>match j with 0=>f | S k=>fm k end). split.
  - intros [|j] [|k] u v Hj Hk Eq; cbn in *; try reflexivity; try discriminate.
    f_equal. eapply HI; eauto.
  - split.
    + intros [|j] u Hj; cbn in *.
      * inversion Hj; subst u. exists t. auto.
      * exact (HM j u Hj).
    + intros [|i] u a Hu Ha Hmark; cbn in Hu.
      * inversion Hu; subst u. rewrite Nat.add_0_r in Hmark.
        destruct (Hcovered a Ha Hmark) as [b [Hb [Eq [Hin Hout]]]].
        exists 0,d,b. cbn. rewrite Nat.add_0_r. repeat split; auto.
      * replace (n+S i) with (S n+i) in Hmark by lia.
        destruct (HC i u a Hu Ha Hmark) as [j [u' [b [Hj [Hb [Hix [Hfm [Hin Hout]]]]]]]].
        exists (S j),u',b. cbn. repeat split; auto.
        replace (n+S i) with (S n+i) by lia. exact Hin.
Qed.

Lemma marked_coverage_root : forall mark select D C f,
  branching_map D C f -> marked_coverage mark select D C f ->
  mark []=true -> f []=[].
Proof.
  intros mark select D C f Hf HC HM.
  destruct (HC [] (tree_addresses_root C) HM) as [b [Hb [Eq _]]].
  pose proof (proj2 (branching_prefix _ _ _ Hf [] b (tree_addresses_root D) Hb)
    (prefix_nil b)) as HP. rewrite Eq in HP.
  destruct HP as [p Eq']. symmetry in Eq'. apply app_eq_nil in Eq'. tauto.
Qed.

Lemma forest_pruning_node : forall mark select G o G' o' ts ds,
  incl G' G -> (forall A, o'=Some A -> o=Some A) ->
  (mark []=true -> G'=select [] G /\ o'=o) ->
  forest_pruning_maps mark select 0 ts ds ->
  pruning_certificate mark select (Node G o ts) (Some (Node G' o' ds)).
Proof.
  intros mark select G o G' o' ts ds Hin Hout Hroot [ix [fm [HI [HM HC]]]].
  exists (graft_map ix fm). split.
  - now apply branching_node_map.
  - intros [|i a] Ha Hmark.
    + exists []. split; [apply tree_addresses_root|]. split; [reflexivity|].
      exact (Hroot Hmark).
    + apply node_address_child in Ha. destruct Ha as [t [Ht Ha]].
      destruct (HC i t a Ht Ha Hmark) as [j [d [b [Hj [Hb [Hix [Hfb [HG HO]]]]]]]].
      exists (j::b). split; [apply node_address_child; exists d; auto|].
      split; [cbn [graft_map]; now rewrite Hix,Hfb|].
      unfold node_inputs,node_output in *. cbn [subtree_at]. rewrite Hj,Ht. auto.
Qed.

Lemma forest_pruning_single : forall mark select G o ts d,
  mark []=false -> forest_pruning_maps mark select 0 ts [d] ->
  pruning_certificate mark select (Node G o ts) (Some d).
Proof.
  intros mark select G o ts d Hroot [ix [fm [HI [HM HC]]]].
  destruct (HM 0 d eq_refl) as [t [Ht Hf]].
  exists (fun b=>ix 0::fm 0 b). split.
  - eapply branching_target_child; eassumption.
  - intros [|i a] Ha Hmark; [congruence|].
    apply node_address_child in Ha. destruct Ha as [u [Hu Ha]].
    destruct (HC i u a Hu Ha Hmark) as [j [e [b [Hj [Hb [Hix [Hfb [HG HO]]]]]]]].
    assert (j=0).
    { destruct j as [|j]; [reflexivity|]. destruct j; discriminate. }
    subst j. inversion Hj; subst e. rewrite Hix in Ht. rewrite Hu in Ht. inversion Ht; subst u.
    exists b. split; [exact Hb|]. split; [now rewrite Hix,Hfb|].
    unfold node_inputs,node_output in *. cbn [subtree_at]. rewrite Hu. auto.
Qed.

Lemma forest_pruning_empty : forall mark select G o ts,
  mark []=false -> forest_pruning_maps mark select 0 ts [] ->
  pruning_certificate mark select (Node G o ts) None.
Proof.
  intros mark select G o ts Hroot [ix [fm [HI [HM HC]]]] [|i a] Ha; [exact Hroot|].
  apply node_address_child in Ha. destruct Ha as [t [Ht Ha]].
  destruct (mark (i::a)) eqn:Hmark; [|reflexivity].
  destruct (HC i t a Ht Ha Hmark) as [j [d [b [Hj _]]]]. destruct j; discriminate.
Qed.

Lemma prune_children_maps : forall f mark select ts n,
  (forall i t, In t ts ->
    pruning_certificate (shift_mark mark i) (shift_select select i) t (f i t)) ->
  forest_pruning_maps mark select n ts (prune_children f n ts).
Proof.
  intros f mark select ts. induction ts as [|t ts IH]; intros n Hall.
  - apply forest_pruning_nil.
  - specialize (IH (S n) (fun i s Hs=>Hall i s (or_intror Hs))).
    specialize (Hall n t (or_introl eq_refl)). cbn [prune_children].
    destruct (f n t) as [d|] eqn:E; cbn [pruning_certificate] in Hall.
    + destruct Hall as [g [Hg HC]]. eapply forest_pruning_keep; eassumption.
    + now apply forest_pruning_discard.
Qed.

Theorem prune_marked_certificate : forall C mark select,
  (forall a G, incl (select a G) G) ->
  pruning_certificate mark select C (prune_marked mark select C).
Proof.
  fix IH 1. intros [G o ts] mark select Hselect.
  rewrite prune_marked_node.
  assert (Hforest : forest_pruning_maps mark select 0 ts
    (prune_children
      (fun i s=>prune_marked (shift_mark mark i) (shift_select select i) s) 0 ts)).
  { apply prune_children_maps. intros i s Hs.
    assert (Hall : Forall (fun s=>forall mark select,
      (forall a G, incl (select a G) G) ->
      pruning_certificate mark select s (prune_marked mark select s)) ts).
    { clear s Hs. induction ts as [|s ts IHts]; constructor; auto. }
    apply (proj1 (Forall_forall _ _) Hall s Hs). intros a D. apply Hselect. }
  unfold prune_node. destruct (mark []) eqn:Hroot.
  - apply forest_pruning_node; [apply Hselect|auto|auto|exact Hforest].
  - destruct (prune_children
      (fun i s=>prune_marked (shift_mark mark i) (shift_select select i) s) 0 ts)
      as [|d [|e ds]].
    + now apply forest_pruning_empty.
    + now apply forest_pruning_single.
    + apply forest_pruning_node; [apply incl_nil_l|intros A Eq; discriminate|congruence|exact Hforest].
Qed.

Theorem prune_marked_embedding_map : forall mark select C D,
  (forall a G, incl (select a G) G) ->
  mark []=true -> prune_marked mark select C=Some D ->
  exists f, embedding_map D C f /\ marked_coverage mark select D C f.
Proof.
  intros mark select C D Hselect Hroot Hprune.
  pose proof (prune_marked_certificate C mark select Hselect) as H.
  rewrite Hprune in H. destruct H as [f [Hf HC]]. exists f. split; [|exact HC].
  apply branching_embedding; [exact Hf|].
  now apply marked_coverage_root with (mark:=mark) (select:=select) (D:=D) (C:=C).
Qed.

Corollary prune_marked_embedding : forall mark select C D,
  (forall a G, incl (select a G) G) ->
  mark []=true -> prune_marked mark select C=Some D ->
  homeomorphic_embedding D C.
Proof.
  intros. destruct (prune_marked_embedding_map mark select C D H H0 H1) as [f [Hf _]].
  now exists f.
Qed.

Print Assumptions prune_marked_embedding_map.
