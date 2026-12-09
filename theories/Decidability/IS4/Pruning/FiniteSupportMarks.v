From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Embedding.TreeAddresses IS4.Embedding.Embedding IS4.Decidability.Pruning.MarkedPruning IS4.Decidability.Pruning.MarkedPruningSets.
Import ListNotations.

(** Only inherited premise vertices contribute a conclusion origin. Fresh
    premise vertices, represented by [None], incur no additional mark. *)
Definition origin_images (origin : address -> option address)
    (e : address -> address) (B : tree) : list address :=
  flat_map (fun a => match origin (e a) with
                    | Some b => [b]
                    | None => []
                    end) (tree_addresses B).

Lemma origin_images_member : forall origin e B a b,
  In a (tree_addresses B) -> origin (e a) = Some b ->
  In b (origin_images origin e B).
Proof.
  intros origin e B a b Ha H. unfold origin_images.
  apply in_flat_map. exists a. split; auto. rewrite H. simpl; auto.
Qed.

Lemma origin_images_length : forall origin e B,
  length (origin_images origin e B) <= nodes B.
Proof.
  intros origin e B. rewrite <- tree_addresses_length. unfold origin_images.
  induction (tree_addresses B) as [|a rest IH]; simpl; [lia|].
  destruct (origin (e a)); simpl; lia.
Qed.

(** Every premise/basis/origin triple carries its chosen embedding and
    evidence that all inherited image vertices occur in the global marks. *)
Inductive covered_premises : list (address -> option address) ->
    list address -> list tree -> list tree -> Prop :=
| covered_premises_nil : forall marked,
    covered_premises [] marked [] []
| covered_premises_cons : forall origin origins marked B Bs P Ps e,
    embedding_map B P e ->
    (forall a b, In a (tree_addresses B) ->
      origin (e a) = Some b -> In b marked) ->
    covered_premises origins marked Bs Ps ->
    covered_premises (origin :: origins) marked (B :: Bs) (P :: Ps).

Lemma covered_premises_mono : forall origins marked Bs Ps,
  covered_premises origins marked Bs Ps -> forall larger,
  incl marked larger -> covered_premises origins larger Bs Ps.
Proof.
  intros origins marked Bs Ps H. induction H; intros larger Hin.
  - constructor.
  - eapply covered_premises_cons; eauto.
Qed.

Theorem collect_premise_marks : forall Bs Ps,
  Forall2 homeomorphic_embedding Bs Ps ->
  forall origins, length origins = length Ps ->
  exists marked,
    length marked <= fold_right (fun B n => nodes B + n) 0 Bs /\
    covered_premises origins marked Bs Ps.
Proof.
  intros Bs Ps H. induction H as [|B P Bs Ps HBP Hrest IH];
    intros [|origin origins] Hlen; simpl in Hlen; try discriminate.
  - exists []. split; [simpl; lia|constructor].
  - destruct HBP as [e He].
    destruct (IH origins ltac:(lia)) as [tail [Htail HC]].
    exists (origin_images origin e B ++ tail). split.
    + rewrite length_app. pose proof (origin_images_length origin e B). simpl; lia.
    + eapply covered_premises_cons; [exact He| |].
      * intros a b Ha Hb. apply in_or_app. left.
        eapply origin_images_member; eassumption.
      * eapply covered_premises_mono; [exact HC|].
        intros a Ha. apply in_or_app. now right.
Qed.

Fixpoint output_addresses (t : tree) : list address :=
  match t with
  | Node _ o ts =>
      (match o with None => [] | Some _ => [[]] end) ++
      child_addresses output_addresses 0 ts
  end.

Lemma output_addresses_spec : forall a t,
  In a (output_addresses t) <-> exists A, node_output t a = Some A.
Proof.
  induction a as [|i a IH]; intros [Gamma o ts].
  - cbn [output_addresses node_output subtree_at].
    rewrite in_app_iff, child_addresses_spec.
    destruct o as [A|]; simpl.
    + split; [intros _; eauto|auto].
    + split.
      * intros [H|[j [t [p [_ [_ H]]]]]]; discriminate || contradiction.
      * intros [A H]. discriminate.
  - cbn [output_addresses node_output subtree_at].
    rewrite in_app_iff, child_addresses_spec.
    assert (Hroot : ~ In (i :: a) (match o with None => [] | Some _ => [[]] end)).
    { destruct o; simpl; intuition discriminate. }
    unfold node_output. cbn [subtree_at].
    split.
    + intros [H|[j [t [p [Ht [Hp E]]]]]]; [contradiction|].
      simpl in E. inversion E; subst j p. rewrite Ht. now apply IH.
    + destruct (nth_error ts i) as [t|] eqn:Ht; [|intros [A H]; discriminate].
      intro H. right. exists i, t, a. repeat split; auto. now apply IH.
Qed.

Lemma output_addresses_length : forall t,
  length (output_addresses t) = outputs t.
Proof.
  fix IH 1. intros [Gamma o ts]. cbn [output_addresses]. rewrite length_app.
  assert (Hchildren : forall n,
    length (child_addresses output_addresses n ts) =
    fold_right (fun t total => outputs t + total) 0 ts).
  { induction ts as [|t ts IHts]; intro n; cbn; [reflexivity|].
    now rewrite length_app, length_map, IH, IHts. }
  rewrite Hchildren. destruct o; reflexivity.
Qed.

Theorem full_output_address : forall C, full C ->
  exists out,
    (exists A, node_output C out = Some A) /\
    (forall a A, node_output C a = Some A -> a = out).
Proof.
  intros C HC. unfold full in HC.
  pose proof (output_addresses_length C) as Hlen.
  destruct (output_addresses C) as [|out rest] eqn:E; simpl in Hlen; [lia|].
  assert (rest = []) by (apply length_zero_iff_nil; lia). subst rest.
  exists out. split.
  - apply output_addresses_spec. rewrite E. simpl; auto.
  - intros a A HA. assert (Hin : In a (output_addresses C)).
    { apply output_addresses_spec. eauto. }
    rewrite E in Hin. simpl in Hin. intuition congruence.
Qed.

Corollary full_single_output_mark : forall C, full C ->
  exists out, mark_outputs (mark_addresses [out]) C.
Proof.
  intros C HC. destruct (full_output_address C HC) as [out [_ Hout]].
  exists out. intros a A HA. apply mark_addresses_spec.
  rewrite (Hout a A HA). simpl; auto.
Qed.

Print Assumptions collect_premise_marks.
Print Assumptions full_output_address.
