From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat Arith.Compare_dec Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Embedding.TreeAddresses IS4.Embedding.Embedding
  IS4.Embedding.EmbeddingDecision IS4.Embedding.EmbeddingComposition.
Import ListNotations.

Definition lookup_equiv (s t : option tree) : Prop :=
  match s,t with
  | None,None => True
  | Some (Node G o _),Some (Node D p _) => same_inputs G D /\ o=p
  | _,_ => False
  end.
Lemma lookup_equiv_refl : forall t, lookup_equiv t t.
Proof. intros [[G o ts]|]; simpl; auto. split; [intro A; tauto|reflexivity]. Qed.
Lemma lookup_equiv_sym : forall s t, lookup_equiv s t -> lookup_equiv t s.
Proof.
  intros [[G o ts]|] [[D p us]|]; simpl; try tauto.
  intros [H E]. split; [intro A; symmetry; apply H|auto].
Qed.
Lemma lookup_equiv_trans : forall s t u,
  lookup_equiv s t -> lookup_equiv t u -> lookup_equiv s u.
Proof.
  intros [[G o ts]|] [[D p us]|] [[E q vs]|]; simpl; try tauto.
  intros [H1 E1] [H2 E2]. split; [intro A; transitivity (In A D); auto|congruence].
Qed.

(** Display changes induce genuine address bijections, preserving depths
    and the entire prefix relation, including addresses outside the tree. *)
Record address_relabelling (S T : tree) (f g : address -> address) : Prop := {
  relabel_left_inverse : forall a, g (f a)=a;
  relabel_right_inverse : forall a, f (g a)=a;
  relabel_length : forall a, length (f a)=length a;
  relabel_prefix : forall a b, address_prefix (f a) (f b) <-> address_prefix a b;
  relabel_lookup : forall a, lookup_equiv (subtree_at S a) (subtree_at T (f a))
}.
Definition trees_relabel (S T : tree) : Prop := exists f g, address_relabelling S T f g.

Lemma relabel_identity : forall S, address_relabelling S S (fun a=>a) (fun a=>a).
Proof. intro S. constructor; intros; try reflexivity; apply lookup_equiv_refl. Qed.
Lemma relabel_inverse : forall S T f g,
  address_relabelling S T f g -> address_relabelling T S g f.
Proof.
  intros S T f g H. destruct H as [HL HR Hlen HP Hlook]. constructor; auto.
  - intro a. specialize (Hlen (g a)). now rewrite HR in Hlen.
  - intros a b. specialize (HP (g a) (g b)). rewrite !HR in HP. symmetry. exact HP.
  - intro a. specialize (Hlook (g a)). rewrite HR in Hlook. now apply lookup_equiv_sym.
Qed.
Lemma relabel_compose : forall S T U f g h k,
  address_relabelling S T f g -> address_relabelling T U h k ->
  address_relabelling S U (fun a=>h(f a)) (fun a=>g(k a)).
Proof.
  intros S T U f g h k [HL HR Hlen HP Hlook] [KL KR Klen KP Klook].
  constructor; intro a; simpl.
  - now rewrite KL, HL.
  - now rewrite HR, KR.
  - now rewrite Klen, Hlen.
  - intro b. now rewrite KP, HP.
  - eapply lookup_equiv_trans; [apply Hlook|apply Klook].
Qed.

Lemma relabelling_embedding : forall S T f g,
  address_relabelling S T f g -> embedding_map S T f.
Proof.
  intros S T f g [HL HR Hlen HP Hlook].
  assert (HI : forall a b, f a=f b -> a=b) by (intros a b H; rewrite <- (HL a), <- (HL b); now rewrite H).
  assert (HE : forall a b, address_edge a b -> address_edge (f a) (f b)).
  { intros a b [Hab Hn]. split; [apply HP; exact Hab|now rewrite !Hlen]. }
  constructor.
  - intros a Ha. apply tree_addresses_spec in Ha. destruct Ha as [[G o ts] Ha].
    specialize (Hlook a). rewrite Ha in Hlook.
    destruct (subtree_at T (f a)) as [[D p us]|] eqn:Ht; [|contradiction].
    destruct Hlook as [HG Ho]. split.
    + apply tree_addresses_spec. now exists (Node D p us).
    + unfold node_inputs, output_preserved, node_output. rewrite Ha, Ht.
      split; [intros A H; now apply HG|]. destruct o; simpl; congruence || auto.
  - intros; now apply HI.
  - apply length_zero_iff_nil. rewrite Hlen. reflexivity.
  - intros [a b] He. apply tree_edges_spec in He. apply edge_strict, HE. tauto.
  - intros [a b] [c d] He Hd Hneq v Hv.
    apply tree_edges_spec in He, Hd. destruct He as [_ [_ He]], Hd as [_ [_ Hd]].
    simpl. unfold shared_endpoint_image; simpl. split.
    + intros [HV HW].
      destruct (edge_endpoints _ _ _ (HE _ _ He) HV) as [H1|H1];
        destruct (edge_endpoints _ _ _ (HE _ _ Hd) HW) as [H2|H2].
      * left. split; [left; apply HI; congruence|exact H1].
      * left. split; [right; apply HI; congruence|exact H1].
      * right. split; [left; apply HI; congruence|exact H1].
      * right. split; [right; apply HI; congruence|exact H1].
    + destruct He as [He _], Hd as [Hd _].
      intros [[[E|E] ->]|[[E|E] ->]]; subst;
        unfold path_vertex; repeat split; try apply prefix_refl; apply HP; tauto.
  - intros [a b] He u Hu. apply tree_edges_spec in He.
    apply edge_has_no_internal_vertex, HE. tauto.
Qed.

Definition lift_index (f : nat -> nat) (i : nat) :=
  match i with 0=>0 | S j=>S (f j) end.
Definition swap_index (i : nat) := match i with 0=>1 | 1=>0 | S(S j)=>S(S j) end.

Lemma permutation_indices : forall (xs ys : list tree), Permutation xs ys ->
  exists f g : nat -> nat,
    (forall i, g(f i)=i) /\ (forall i, f(g i)=i) /\
    (forall i, nth_error ys (f i)=nth_error xs i).
Proof.
  intros xs ys H. induction H.
  - exists (fun i=>i), (fun i=>i). auto.
  - destruct IHPermutation as [f [g [HL [HR Hn]]]].
    exists (lift_index f), (lift_index g). repeat split; intros [|i]; simpl; auto.
  - exists swap_index, swap_index. repeat split; intros [|[|i]]; reflexivity.
  - destruct IHPermutation1 as [f [g [HL [HR Hn]]]],
      IHPermutation2 as [h [k [KL [KR Kn]]]].
    exists (fun i=>h(f i)), (fun i=>g(k i)). repeat split; intro i.
    + now rewrite KL, HL.
    + now rewrite HR, KR.
    + now rewrite Kn, Hn.
Qed.

Definition rename_head (f : nat -> nat) (a : address) :=
  match a with []=>[] | i::p=>f i::p end.

Lemma relabel_children : forall G o ts us,
  Permutation ts us -> trees_relabel (Node G o ts) (Node G o us).
Proof.
  intros G o ts us Hperm. destruct (permutation_indices _ _ Hperm) as [f [g [HL [HR Hn]]]].
  exists (rename_head f), (rename_head g). constructor.
  - intros [|i a]; simpl; [reflexivity|now rewrite HL].
  - intros [|i a]; simpl; [reflexivity|now rewrite HR].
  - intros [|i a]; reflexivity.
  - intros [|i a] [|j b]; cbn [rename_head].
    + reflexivity.
    + split; intros; apply prefix_nil.
    + split; intros [p H]; discriminate.
    + rewrite !prefix_cons_iff. split; intros [H K]; split; auto.
      rewrite <- (HL i), <- (HL j). now rewrite H.
  - intros [|i a]; cbn [rename_head subtree_at].
    + simpl. split; [intro A; reflexivity|reflexivity].
    + rewrite Hn. destruct (nth_error ts i); apply lookup_equiv_refl.
Qed.

Definition rename_child (i : nat) (f : address -> address) (a : address) :=
  match a with []=>[] | j::p=>j::(if Nat.eq_dec j i then f p else p) end.

Lemma relabel_under : forall S T f g G o before after,
  address_relabelling S T f g ->
  address_relabelling (Node G o (before++S::after)) (Node G o (before++T::after))
    (rename_child (length before) f) (rename_child (length before) g).
Proof.
  intros S T f g G o before after [HL HR Hlen HP Hlook]. constructor.
  - intros [|i a]; cbn [rename_child]; [reflexivity|].
    destruct (Nat.eq_dec i (length before)); simpl; now rewrite ?HL.
  - intros [|i a]; cbn [rename_child]; [reflexivity|].
    destruct (Nat.eq_dec i (length before)); simpl; now rewrite ?HR.
  - intros [|i a]; cbn [rename_child]; [reflexivity|].
    destruct (Nat.eq_dec i (length before)); simpl; now rewrite ?Hlen.
  - intros [|i a] [|j b]; cbn [rename_child].
    + reflexivity.
    + split; intros; apply prefix_nil.
    + split; intros [p H]; discriminate.
    + rewrite !prefix_cons_iff. split; intros [-> H]; split; [reflexivity| |reflexivity|];
        destruct (Nat.eq_dec j (length before)); [apply HP| |apply HP|]; exact H.
  - intros [|i a]; cbn [rename_child subtree_at]; [simpl; split; [intro A; reflexivity|reflexivity]|].
    destruct (Nat.eq_dec i (length before)) as [->|Hneq].
    + rewrite !nth_error_app2 by lia. rewrite Nat.sub_diag. simpl. apply Hlook.
    + destruct (lt_dec i (length before)) as [Hlt|Hlt].
      * rewrite !nth_error_app1 by exact Hlt. destruct (nth_error before i); apply lookup_equiv_refl.
      * rewrite !nth_error_app2 by lia.
        destruct (i-length before) eqn:E; [lia|]. simpl.
        destruct (nth_error after n); apply lookup_equiv_refl.
Qed.

Lemma relabel_context : forall c S T,
  trees_relabel S T -> trees_relabel (fill c S) (fill c T).
Proof.
  induction c as [|G o before c IH after]; intros S T H; [exact H|].
  destruct (IH S T H) as [f [g Hr]]. simpl.
  exists (rename_child (length before) f), (rename_child (length before) g).
  now apply relabel_under.
Qed.

Theorem display_relabelling : forall S T, display S T -> trees_relabel S T.
Proof.
  intros S T H. induction H.
  - exists (fun a=>a), (fun a=>a). apply relabel_identity.
  - destruct IHdisplay as [f [g Hiso]]. exists g, f. now apply relabel_inverse.
  - destruct IHdisplay1 as [f [g H1]], IHdisplay2 as [h [k H2]].
    eexists; eexists. eapply relabel_compose; eassumption.
  - exists (fun a=>a), (fun a=>a). constructor; intros; try reflexivity.
    destruct a as [|i a]; cbn [subtree_at].
    + simpl. auto.
    + destruct (nth_error ts i); apply lookup_equiv_refl.
  - now apply relabel_children.
  - now apply relabel_context.
Qed.

Theorem display_embedding : forall S T, display S T -> homeomorphic_embedding S T.
Proof.
  intros S T H. destruct (display_relabelling _ _ H) as [f [g Hf]].
  exists f. now apply relabelling_embedding with (g:=g).
Qed.

Theorem homeomorphic_embedding_display : forall S S' T T',
  display S S' -> display T T' ->
  (homeomorphic_embedding S T <-> homeomorphic_embedding S' T').
Proof.
  intros S S' T T' HS HT. split; intro H.
  - exact (homeomorphic_embedding_trans S' S T'
      (display_embedding S' S (display_sym S S' HS))
      (homeomorphic_embedding_trans S T T' H (display_embedding T T' HT))).
  - exact (homeomorphic_embedding_trans S S' T
      (display_embedding S S' HS)
      (homeomorphic_embedding_trans S' T' T H (display_embedding T' T (display_sym T T' HT)))).
Qed.

Theorem sequent_embedding_display : forall S S' T T',
  display S S' -> display T T' ->
  (sequent_embedding S T <-> sequent_embedding S' T').
Proof.
  intros S S' T T' HS HT. unfold sequent_embedding.
  rewrite (display_full _ _ HS), (display_full _ _ HT),
    (homeomorphic_embedding_display _ _ _ _ HS HT). reflexivity.
Qed.

Corollary homeomorphic_embedding_display_source : forall S S' T,
  display S S' -> (homeomorphic_embedding S T <-> homeomorphic_embedding S' T).
Proof.
  intros S S' T H. apply homeomorphic_embedding_display; auto using display_refl.
Qed.

Corollary homeomorphic_embedding_display_target : forall S T T',
  display T T' -> (homeomorphic_embedding S T <-> homeomorphic_embedding S T').
Proof.
  intros S T T' H. apply homeomorphic_embedding_display; auto using display_refl.
Qed.

Theorem homeomorphic_embeddingb_display : forall S S' T T',
  display S S' -> display T T' ->
  homeomorphic_embeddingb S T = homeomorphic_embeddingb S' T'.
Proof.
  intros S S' T T' HS HT.
  pose proof (homeomorphic_embedding_display _ _ _ _ HS HT) as H.
  rewrite <- !homeomorphic_embeddingb_spec in H.
  destruct (homeomorphic_embeddingb S T), (homeomorphic_embeddingb S' T');
    intuition discriminate.
Qed.

Print Assumptions embedding_map_compose.
Print Assumptions display_relabelling.
Print Assumptions homeomorphic_embedding_display.
Print Assumptions homeomorphic_embeddingb_display.
