From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Subformula IS4.Decidability.Pruning.MarkedPruning IS4.Kruskal.FiniteKruskalLabels.
Import ListNotations.

(** Only input sets are normalized. Child order, repeated children, and
    the position and value of every output are retained. *)
Fixpoint normalized_tree (Phi : list formula) (t : tree) : tree :=
  match t with
  | Node Gamma o ts =>
      Node (normalize_inputs Phi Gamma) o (map (normalized_tree Phi) ts)
  end.

Lemma display_node_children_prefix : forall ts us,
  Forall2 display ts us -> forall Gamma o before,
  display (Node Gamma o (before ++ ts)) (Node Gamma o (before ++ us)).
Proof.
  intros ts us H. induction H; intros Gamma o before.
  - apply display_refl.
  - eapply display_trans with (t := Node Gamma o (before ++ y :: l)).
    + exact (display_inside (Under Gamma o before Hole l) _ _ H).
    + replace (before ++ y :: l) with ((before ++ [y]) ++ l)
        by (rewrite <- app_assoc; reflexivity).
      replace (before ++ y :: l') with ((before ++ [y]) ++ l')
        by (rewrite <- app_assoc; reflexivity).
      apply IHForall2.
Qed.

Lemma display_node_children : forall Gamma o ts us,
  Forall2 display ts us -> display (Node Gamma o ts) (Node Gamma o us).
Proof. intros. exact (display_node_children_prefix _ _ H Gamma o []). Qed.

Theorem normalized_tree_nodes : forall Phi t,
  nodes (normalized_tree Phi t) = nodes t.
Proof.
  intro Phi. fix IH 1. intros [Gamma o ts]. cbn [normalized_tree nodes].
  f_equal. induction ts as [|t ts IHts]; cbn; [reflexivity|].
  now rewrite IH, IHts.
Qed.

Theorem normalized_tree_outputs : forall Phi t,
  outputs (normalized_tree Phi t) = outputs t.
Proof.
  intro Phi. fix IH 1. intros [Gamma o ts]. cbn [normalized_tree outputs].
  f_equal. induction ts as [|t ts IHts]; cbn; [reflexivity|].
  now rewrite IH, IHts.
Qed.

Theorem normalized_tree_erase : forall Phi t,
  normalized_tree Phi (erase t) = erase (normalized_tree Phi t).
Proof.
  intro Phi. fix IH 1. intros [Gamma o ts]. cbn [normalized_tree erase].
  f_equal. induction ts as [|t ts IHts]; cbn; [reflexivity|].
  now rewrite IH, IHts.
Qed.

Theorem normalized_tree_within : forall Phi t,
  tree_within Phi t -> tree_within Phi (normalized_tree Phi t).
Proof.
  intro Phi. fix IH 1. intros [Gamma o ts] HW.
  apply tree_within_node in HW. destruct HW as [HG [HO HT]].
  cbn [normalized_tree]. apply tree_within_node. split.
  - apply Forall_forall. intros A HA. now apply normalize_inputs_member in HA.
  - split; [exact HO|]. induction ts as [|t ts IHts]; cbn; [constructor|].
    inversion HT; subst. constructor; [now apply IH|now apply IHts].
Qed.

Theorem normalized_tree_display : forall Phi t,
  tree_within Phi t -> display t (normalized_tree Phi t).
Proof.
  intro Phi. fix IH 1. intros [Gamma o ts] HW.
  apply tree_within_node in HW. destruct HW as [HG [HO HT]].
  cbn [normalized_tree]. eapply display_trans.
  - apply display_inputs. intro A. rewrite normalize_inputs_member. split.
    + intro HA. split; [now apply (proj1 (Forall_forall _ _) HG)|exact HA].
    + tauto.
  - apply display_node_children.
    induction ts as [|t ts IHts]; cbn; [constructor|].
    inversion HT; subst. constructor; [now apply IH|now apply IHts].
Qed.

Lemma normalized_forest_nodes : forall Phi ts,
  forest_nodes (map (normalized_tree Phi) ts) = forest_nodes ts.
Proof.
  intros Phi ts. unfold forest_nodes. induction ts; cbn; [reflexivity|].
  now rewrite normalized_tree_nodes, IHts.
Qed.

Lemma input_sublists_incl : forall Phi Gamma,
  In Gamma (input_sublists Phi) -> incl Gamma Phi.
Proof.
  induction Phi as [|A Phi IH]; intros Gamma H.
  - cbn in H. destruct H as [<-|H]; [apply incl_refl|contradiction].
  - cbn in H. apply in_app_iff in H. destruct H as [H|H].
    + intros B HB. right. exact (IH Gamma H B HB).
    + apply in_map_iff in H. destruct H as [Delta [<- HD]].
      intros B [<-|HB]; [now left|right]. exact (IH Delta HD B HB).
Qed.

Definition node_labels (Phi : list formula) : list (list formula * option formula) :=
  list_prod (input_sublists Phi) (None :: map (@Some formula) Phi).

Lemma node_labels_sound : forall Phi Gamma o,
  In (Gamma,o) (node_labels Phi) ->
  Forall (fun A => In A Phi) Gamma /\
  match o with None => True | Some A => In A Phi end.
Proof.
  intros Phi Gamma o H. apply in_prod_iff in H. destruct H as [HG HO]. split.
  - apply Forall_forall. exact (input_sublists_incl Phi Gamma HG).
  - destruct o as [A|]; [|exact I]. destruct HO as [H|H]; [discriminate|].
    apply in_map_iff in H. destruct H as [B [H HB]]. now inversion H; subst.
Qed.

Lemma node_labels_complete : forall Phi Gamma o,
  (match o with None => True | Some A => In A Phi end) ->
  In (normalize_inputs Phi Gamma,o) (node_labels Phi).
Proof.
  intros Phi Gamma o HO. apply in_prod_iff. split.
  - apply filter_in_input_sublists.
  - destruct o; simpl; [right; now apply in_map|auto].
Qed.

(** Exact total-node budgets avoid enumerating oversized intermediate
    trees. A nonempty forest consists of one labelled root, its child
    forest, and its remaining siblings. The two forests share [budget-1].
    Fuel makes these recursive calls structural; [fuel=budget] suffices. *)
Fixpoint forests_exact_fuel (Phi : list formula) (fuel budget : nat)
    {struct fuel} : list (list tree) :=
  match budget with
  | 0 => [[]]
  | S n =>
      match fuel with
      | 0 => []
      | S smaller =>
          flat_map (fun child_budget =>
            flat_map (fun children =>
              flat_map (fun rest =>
                map (fun label => Node (fst label) (snd label) children :: rest)
                  (node_labels Phi))
                (forests_exact_fuel Phi smaller (n-child_budget)))
              (forests_exact_fuel Phi smaller child_budget))
            (seq 0 (S n))
      end
  end.

Definition forests_exact (Phi : list formula) (n : nat) : list (list tree) :=
  forests_exact_fuel Phi n n.

Definition forests_at_most (Phi : list formula) (n : nat) : list (list tree) :=
  flat_map (forests_exact Phi) (seq 0 (S n)).

Definition trees_at_most (Phi : list formula) (n : nat) : list tree :=
  match n with
  | 0 => []
  | S budget =>
      flat_map (fun children =>
        map (fun label => Node (fst label) (snd label) children) (node_labels Phi))
        (forests_at_most Phi budget)
  end.

Theorem forests_exact_fuel_sound : forall Phi fuel n ts,
  In ts (forests_exact_fuel Phi fuel n) ->
  Forall (tree_within Phi) ts /\ forest_nodes ts = n.
Proof.
  intros Phi fuel. induction fuel as [|fuel IH]; intros [|n] ts H;
    cbn [forests_exact_fuel] in H.
  - destruct H as [<-|H]; [split; constructor|contradiction].
  - contradiction.
  - destruct H as [<-|H]; [split; constructor|contradiction].
  - apply in_flat_map in H. destruct H as [i [Hi H]].
    apply in_seq in Hi.
    apply in_flat_map in H. destruct H as [children [Hchildren H]].
    apply in_flat_map in H. destruct H as [rest [Hrest H]].
    apply in_map_iff in H. destruct H as [[Gamma o] [<- Hlabel]]. cbn [fst snd].
    destruct (IH _ _ Hchildren) as [HC HNC].
    destruct (IH _ _ Hrest) as [HR HNR].
    destruct (node_labels_sound _ _ _ Hlabel) as [HG HO]. split.
    + constructor; [apply tree_within_node; auto|exact HR].
    + unfold forest_nodes in *. cbn [fold_right nodes]. lia.
Qed.

Theorem forests_exact_fuel_complete : forall Phi fuel n ts,
  Forall (tree_within Phi) ts -> forest_nodes ts = n -> n <= fuel ->
  In (map (normalized_tree Phi) ts) (forests_exact_fuel Phi fuel n).
Proof.
  intros Phi fuel. induction fuel as [|fuel IH]; intros n ts HW HN HF.
  - assert (n=0) by lia. subst n.
    destruct ts as [|t ts]; [cbn; auto|].
    pose proof (nodes_positive t). unfold forest_nodes in *. cbn in *. lia.
  - destruct ts as [|[Gamma o children] rest].
    + cbn [forest_nodes fold_right] in HN. subst n. cbn. auto.
    + apply Forall_cons_iff in HW. destruct HW as [Hhead Hrest].
      apply tree_within_node in Hhead. destruct Hhead as [HG [HO HC]].
      assert (Hbudget : n = S (forest_nodes children + forest_nodes rest)).
      { unfold forest_nodes in *. cbn in HN. lia. }
      clear HN. subst n. cbn [forests_exact_fuel map normalized_tree].
      apply in_flat_map. exists (forest_nodes children). split.
      * apply in_seq. lia.
      * apply in_flat_map. exists (map (normalized_tree Phi) children). split.
        -- apply IH; auto; lia.
        -- apply in_flat_map. exists (map (normalized_tree Phi) rest). split.
           ++ replace (forest_nodes children + forest_nodes rest - forest_nodes children)
                with (forest_nodes rest) by lia. apply IH; auto; lia.
           ++ apply in_map_iff. exists (normalize_inputs Phi Gamma,o).
              split; [reflexivity|]. now apply node_labels_complete.
Qed.

Theorem forests_exact_sound : forall Phi n ts,
  In ts (forests_exact Phi n) ->
  Forall (tree_within Phi) ts /\ forest_nodes ts = n.
Proof. intros. now apply forests_exact_fuel_sound in H. Qed.

Theorem forests_exact_complete : forall Phi n ts,
  Forall (tree_within Phi) ts -> forest_nodes ts = n ->
  In (map (normalized_tree Phi) ts) (forests_exact Phi n).
Proof. intros. apply forests_exact_fuel_complete; auto. Qed.

Theorem forests_at_most_sound : forall Phi n ts,
  In ts (forests_at_most Phi n) ->
  Forall (tree_within Phi) ts /\ forest_nodes ts <= n.
Proof.
  intros Phi n ts H. apply in_flat_map in H. destruct H as [k [Hk H]].
  apply in_seq in Hk. apply forests_exact_sound in H. intuition lia.
Qed.

Theorem forests_at_most_complete : forall Phi n ts,
  Forall (tree_within Phi) ts -> forest_nodes ts <= n ->
  In (map (normalized_tree Phi) ts) (forests_at_most Phi n).
Proof.
  intros Phi n ts HW HN. apply in_flat_map. exists (forest_nodes ts). split.
  - apply in_seq. lia.
  - now apply forests_exact_complete.
Qed.

Theorem trees_at_most_sound : forall Phi n t,
  In t (trees_at_most Phi n) -> tree_within Phi t /\ nodes t <= n.
Proof.
  intros Phi [|n] t H; [contradiction|].
  apply in_flat_map in H. destruct H as [children [HC H]].
  apply in_map_iff in H. destruct H as [[Gamma o] [<- HL]]. cbn [fst snd].
  apply forests_at_most_sound in HC. destruct HC as [HW HN].
  apply node_labels_sound in HL. destruct HL as [HG HO]. split.
  - apply tree_within_node. auto.
  - cbn [nodes]. unfold forest_nodes in HN. lia.
Qed.

Theorem trees_at_most_complete : forall Phi n t,
  tree_within Phi t -> nodes t <= n ->
  In (normalized_tree Phi t) (trees_at_most Phi n).
Proof.
  intros Phi [|n] [Gamma o children] HW HN; [cbn in HN; lia|].
  apply tree_within_node in HW. destruct HW as [HG [HO HC]].
  cbn [trees_at_most normalized_tree]. apply in_flat_map.
  exists (map (normalized_tree Phi) children). split.
  - apply forests_at_most_complete; [exact HC|].
    cbn [nodes] in HN. unfold forest_nodes. lia.
  - apply in_map_iff. exists (normalize_inputs Phi Gamma,o).
    split; [reflexivity|]. now apply node_labels_complete.
Qed.

Corollary trees_at_most_display_complete : forall Phi n t,
  tree_within Phi t -> nodes t <= n ->
  exists u, In u (trees_at_most Phi n) /\ display t u.
Proof.
  intros Phi n t HW HN. exists (normalized_tree Phi t).
  split; [now apply trees_at_most_complete|now apply normalized_tree_display].
Qed.
