From Stdlib Require Import Lists.List Arith.PeanoNat.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus.
Import ListNotations.

Record raw_instance : Type := RawInstance {
  ri_name : rule_name;
  ri_conclusion : tree;
  ri_premises : list tree
}.

Definition raw_instance_valid (I : raw_instance) : Prop :=
  raw_rule (ri_name I) (ri_conclusion I) (ri_premises I).

Definition template_id c Gamma ts p : raw_instance :=
  RawInstance Id (fill c (Node (Atom p :: Gamma) (Some (Atom p)) ts))
    [].
Lemma template_id_sound : forall c Gamma ts p,
  raw_instance_valid (template_id c Gamma ts p).
Proof. intros. apply r_id. Qed.

Definition template_bot c Gamma o ts : raw_instance :=
  RawInstance BotInput (fill c (Node (Bot :: Gamma) (o) ts))
    [].
Lemma template_bot_sound : forall c Gamma o ts,
  raw_instance_valid (template_bot c Gamma o ts).
Proof. intros. apply r_bot. Qed.

Definition template_and_input c Gamma o ts A B : raw_instance :=
  RawInstance AndInput (fill c (Node (And A B :: Gamma) (o) ts))
    [fill c (Node (A :: B :: Gamma) o ts)].
Lemma template_and_input_sound : forall c Gamma o ts A B,
  raw_instance_valid (template_and_input c Gamma o ts A B).
Proof. intros. apply r_and_input. Qed.

Definition template_and_output c Gamma ts A B : raw_instance :=
  RawInstance AndOutput (fill c (Node (Gamma) (Some (And A B)) ts))
    [fill c (Node Gamma (Some A) ts); fill c (Node Gamma (Some B) ts)].
Lemma template_and_output_sound : forall c Gamma ts A B,
  raw_instance_valid (template_and_output c Gamma ts A B).
Proof. intros. apply r_and_output. Qed.

Definition template_or_input c Gamma o ts A B : raw_instance :=
  RawInstance OrInput (fill c (Node (Or A B :: Gamma) (o) ts))
    [fill c (Node (A :: Gamma) o ts); fill c (Node (B :: Gamma) o ts)].
Lemma template_or_input_sound : forall c Gamma o ts A B,
  raw_instance_valid (template_or_input c Gamma o ts A B).
Proof. intros. apply r_or_input. Qed.

Definition template_or_output_left c Gamma ts A B : raw_instance :=
  RawInstance OrOutputLeft (fill c (Node (Gamma) (Some (Or A B)) ts))
    [fill c (Node Gamma (Some A) ts)].
Lemma template_or_output_left_sound : forall c Gamma ts A B,
  raw_instance_valid (template_or_output_left c Gamma ts A B).
Proof. intros. apply r_or_output_left. Qed.

Definition template_or_output_right c Gamma ts A B : raw_instance :=
  RawInstance OrOutputRight (fill c (Node (Gamma) (Some (Or A B)) ts))
    [fill c (Node Gamma (Some B) ts)].
Lemma template_or_output_right_sound : forall c Gamma ts A B,
  raw_instance_valid (template_or_output_right c Gamma ts A B).
Proof. intros. apply r_or_output_right. Qed.

Definition template_imp_output c Gamma ts A B : raw_instance :=
  RawInstance ImpOutput (fill c (Node (Gamma) (Some (Imp A B)) ts))
    [fill c (Node (A :: Gamma) (Some B) ts)].
Lemma template_imp_output_sound : forall c Gamma ts A B,
  raw_instance_valid (template_imp_output c Gamma ts A B).
Proof. intros. apply r_imp_output. Qed.

Definition template_imp_input c Gamma o ts A B : raw_instance :=
  RawInstance ImpInput (fill c (Node (Imp A B :: Gamma) (o) ts))
    [fill (erase_context c) (Node (Imp A B :: Gamma) (Some A) (map erase ts)); fill c (Node (B :: Gamma) o ts)].
Lemma template_imp_input_sound : forall c Gamma o ts A B,
  raw_instance_valid (template_imp_input c Gamma o ts A B).
Proof. intros. apply r_imp_input. Qed.

Definition template_diamond_input c Gamma o ts A : raw_instance :=
  RawInstance DiamondInput (fill c (Node (Diamond A :: Gamma) (o) ts))
    [fill c (Node Gamma o (input_leaf [A] :: ts))].
Lemma template_diamond_input_sound : forall c Gamma o ts A,
  raw_instance_valid (template_diamond_input c Gamma o ts A).
Proof. intros. apply r_diamond_input. Qed.

Definition template_box_output c Gamma ts A : raw_instance :=
  RawInstance BoxOutput (fill c (Node (Gamma) (Some (Box A)) ts))
    [fill c (Node Gamma None (formula_sequent A :: ts))].
Lemma template_box_output_sound : forall c Gamma ts A,
  raw_instance_valid (template_box_output c Gamma ts A).
Proof. intros. apply r_box_output. Qed.

Definition template_prop_diamond outer path t A : raw_instance :=
  RawInstance PropDiamond (fill outer (put_output (Diamond A) (fill path t)))
    [fill outer (fill path (put_output A t))].
Lemma template_prop_diamond_sound : forall outer path t A,
  reflexive_context path -> output_free (fill outer (fill path t)) ->
  raw_instance_valid (template_prop_diamond outer path t A).
Proof. intros. now apply r_prop_diamond. Qed.

Definition template_prop_box outer path t A : raw_instance :=
  RawInstance PropBox (fill outer (fill path t))
    [fill outer (fill path (add_input A t))].
Lemma template_prop_box_sound : forall outer path t A,
  reflexive_context path -> root_has (Box A) (fill path t) ->
  raw_instance_valid (template_prop_box outer path t A).
Proof. intros. now apply r_prop_box. Qed.

Definition template_reflexive_dec (c : context) : {reflexive_context c}+{~reflexive_context c}.
Proof. left. apply reflexive_context_all. Defined.

Definition template_root_has_dec (A : formula) (t : tree) : {root_has A t}+{~root_has A t}.
Proof. destruct t as [Gamma o ts]. exact (in_dec formula_eq_dec A Gamma). Defined.

Definition templates_id (cs : list context) (gs : list (list formula)) (os : list (option formula))
    (tss : list (list tree)) (trees : list tree) (Phi : list formula) : list raw_instance :=
  flat_map (fun c =>
    flat_map (fun Gamma =>
    flat_map (fun children =>
    flat_map (fun F =>
    match F with Atom p => [template_id c Gamma children p] | _=>[] end) Phi) tss) gs) cs.

Definition templates_bot (cs : list context) (gs : list (list formula)) (os : list (option formula))
    (tss : list (list tree)) (trees : list tree) (Phi : list formula) : list raw_instance :=
  flat_map (fun c =>
    flat_map (fun Gamma =>
    flat_map (fun o =>
    flat_map (fun children =>
    [template_bot c Gamma o children]) tss) os) gs) cs.

Definition templates_binary_inputs (cs : list context) (gs : list (list formula)) (os : list (option formula))
    (tss : list (list tree)) (trees : list tree) (Phi : list formula) : list raw_instance :=
  flat_map (fun c =>
    flat_map (fun Gamma =>
    flat_map (fun o =>
    flat_map (fun children =>
    flat_map (fun A =>
    flat_map (fun B =>
    [template_and_input c Gamma o children A B; template_or_input c Gamma o children A B; template_imp_input c Gamma o children A B]) Phi) Phi) tss) os) gs) cs.

Definition templates_binary_outputs (cs : list context) (gs : list (list formula)) (os : list (option formula))
    (tss : list (list tree)) (trees : list tree) (Phi : list formula) : list raw_instance :=
  flat_map (fun c =>
    flat_map (fun Gamma =>
    flat_map (fun children =>
    flat_map (fun A =>
    flat_map (fun B =>
    [template_and_output c Gamma children A B; template_or_output_left c Gamma children A B; template_or_output_right c Gamma children A B; template_imp_output c Gamma children A B]) Phi) Phi) tss) gs) cs.

Definition templates_diamond_input (cs : list context) (gs : list (list formula)) (os : list (option formula))
    (tss : list (list tree)) (trees : list tree) (Phi : list formula) : list raw_instance :=
  flat_map (fun c =>
    flat_map (fun Gamma =>
    flat_map (fun o =>
    flat_map (fun children =>
    flat_map (fun A =>
    [template_diamond_input c Gamma o children A]) Phi) tss) os) gs) cs.

Definition templates_box_output (cs : list context) (gs : list (list formula)) (os : list (option formula))
    (tss : list (list tree)) (trees : list tree) (Phi : list formula) : list raw_instance :=
  flat_map (fun c =>
    flat_map (fun Gamma =>
    flat_map (fun children =>
    flat_map (fun A =>
    [template_box_output c Gamma children A]) Phi) tss) gs) cs.

Definition templates_prop_diamond (cs : list context) (gs : list (list formula)) (os : list (option formula))
    (tss : list (list tree)) (trees : list tree) (Phi : list formula) : list raw_instance :=
  flat_map (fun outer =>
    flat_map (fun path =>
    flat_map (fun t =>
    flat_map (fun A =>
    if template_reflexive_dec path then
      if Nat.eq_dec (outputs (fill outer (fill path t))) 0
      then [template_prop_diamond outer path t A] else []
    else []) Phi) trees) cs) cs.

Definition templates_prop_box (cs : list context) (gs : list (list formula)) (os : list (option formula))
    (tss : list (list tree)) (trees : list tree) (Phi : list formula) : list raw_instance :=
  flat_map (fun outer =>
    flat_map (fun path =>
    flat_map (fun t =>
    flat_map (fun A =>
    if template_reflexive_dec path then
      if template_root_has_dec (Box A) (fill path t)
      then [template_prop_box outer path t A] else []
    else []) Phi) trees) cs) cs.

(** Inputs are finite pools, not numerical search limits. Retaining and
    consuming instances differ only in which side input list is selected.
    Propagation guards enforce exactly the original raw-rule conditions. *)
Definition raw_rule_templates cs gs os tss trees Phi : list raw_instance :=
  concat [templates_id cs gs os tss trees Phi;
    templates_bot cs gs os tss trees Phi;
    templates_binary_inputs cs gs os tss trees Phi;
    templates_binary_outputs cs gs os tss trees Phi;
    templates_diamond_input cs gs os tss trees Phi;
    templates_box_output cs gs os tss trees Phi;
    templates_prop_diamond cs gs os tss trees Phi;
    templates_prop_box cs gs os tss trees Phi].

Ltac unpack_template_membership H :=
  repeat (apply in_flat_map in H; destruct H as [? [? H]]).

Theorem raw_rule_templates_sound : forall cs gs os tss trees Phi I,
  In I (raw_rule_templates cs gs os tss trees Phi) -> raw_instance_valid I.
Proof.
  intros cs gs os tss trees Phi I HI. apply in_concat in HI.
  destruct HI as [family [HF HI]]. cbn in HF.
  destruct HF as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]].
  - unfold templates_id in HI. unpack_template_membership HI.
    match type of HI with In _ (match ?F with _ => _ end) => destruct F end;
      cbn in HI; try contradiction. destruct HI as [<-|[]]. apply template_id_sound.
  - unfold templates_bot in HI. unpack_template_membership HI.
    destruct HI as [<-|[]]. apply template_bot_sound.
  - unfold templates_binary_inputs in HI. unpack_template_membership HI.
    cbn in HI. destruct HI as [<-|[<-|[<-|[]]]];
      auto using template_and_input_sound, template_or_input_sound, template_imp_input_sound.
  - unfold templates_binary_outputs in HI. unpack_template_membership HI.
    cbn in HI. destruct HI as [<-|[<-|[<-|[<-|[]]]]];
      auto using template_and_output_sound, template_or_output_left_sound, template_or_output_right_sound, template_imp_output_sound.
  - unfold templates_diamond_input in HI. unpack_template_membership HI.
    destruct HI as [<-|[]]. apply template_diamond_input_sound.
  - unfold templates_box_output in HI. unpack_template_membership HI.
    destruct HI as [<-|[]]. apply template_box_output_sound.
  - unfold templates_prop_diamond in HI. unpack_template_membership HI.
    destruct (template_reflexive_dec x0) as [HS|HS]; [|contradiction].
    destruct (Nat.eq_dec (outputs (fill x (fill x0 x1))) 0) as [HO|HO]; [|contradiction].
    destruct HI as [<-|[]]. now apply template_prop_diamond_sound.
  - unfold templates_prop_box in HI. unpack_template_membership HI.
    destruct (template_reflexive_dec x0) as [HS|HS]; [|contradiction].
    destruct (template_root_has_dec (Box x2) (fill x0 x1)) as [HB|HB]; [|contradiction].
    destruct HI as [<-|[]]. now apply template_prop_box_sound.
Qed.
Lemma template_id_in : forall cs gs os tss trees Phi c Gamma children p,
  In (c) cs -> In (Gamma) gs -> In (children) tss -> In (Atom p) Phi ->
  In (template_id c Gamma children p) (raw_rule_templates cs gs os tss trees Phi).
Proof.
  intros cs gs os tss trees Phi c Gamma children p Hc HG Ht HA .
  apply in_concat. exists (templates_id cs gs os tss trees Phi). split.
  - left. reflexivity.
  - unfold templates_id.
    apply in_flat_map. exists (c). split; [exact Hc|].
    apply in_flat_map. exists (Gamma). split; [exact HG|].
    apply in_flat_map. exists (children). split; [exact Ht|].
    apply in_flat_map. exists (Atom p). split; [exact HA|].
    cbn. auto.
Qed.

Lemma template_bot_in : forall cs gs os tss trees Phi c Gamma o children,
  In (c) cs -> In (Gamma) gs -> In (o) os -> In (children) tss ->
  In (template_bot c Gamma o children) (raw_rule_templates cs gs os tss trees Phi).
Proof.
  intros cs gs os tss trees Phi c Gamma o children Hc HG Ho Ht .
  apply in_concat. exists (templates_bot cs gs os tss trees Phi). split.
  - right. left. reflexivity.
  - unfold templates_bot.
    apply in_flat_map. exists (c). split; [exact Hc|].
    apply in_flat_map. exists (Gamma). split; [exact HG|].
    apply in_flat_map. exists (o). split; [exact Ho|].
    apply in_flat_map. exists (children). split; [exact Ht|].
    cbn. auto.
Qed.

Lemma template_and_input_in : forall cs gs os tss trees Phi c Gamma o children A B,
  In (c) cs -> In (Gamma) gs -> In (o) os -> In (children) tss -> In (A) Phi -> In (B) Phi ->
  In (template_and_input c Gamma o children A B) (raw_rule_templates cs gs os tss trees Phi).
Proof.
  intros cs gs os tss trees Phi c Gamma o children A B Hc HG Ho Ht HA HB .
  apply in_concat. exists (templates_binary_inputs cs gs os tss trees Phi). split.
  - right. right. left. reflexivity.
  - unfold templates_binary_inputs.
    apply in_flat_map. exists (c). split; [exact Hc|].
    apply in_flat_map. exists (Gamma). split; [exact HG|].
    apply in_flat_map. exists (o). split; [exact Ho|].
    apply in_flat_map. exists (children). split; [exact Ht|].
    apply in_flat_map. exists (A). split; [exact HA|].
    apply in_flat_map. exists (B). split; [exact HB|].
    cbn. auto.
Qed.

Lemma template_and_output_in : forall cs gs os tss trees Phi c Gamma children A B,
  In (c) cs -> In (Gamma) gs -> In (children) tss -> In (A) Phi -> In (B) Phi ->
  In (template_and_output c Gamma children A B) (raw_rule_templates cs gs os tss trees Phi).
Proof.
  intros cs gs os tss trees Phi c Gamma children A B Hc HG Ht HA HB .
  apply in_concat. exists (templates_binary_outputs cs gs os tss trees Phi). split.
  - right. right. right. left. reflexivity.
  - unfold templates_binary_outputs.
    apply in_flat_map. exists (c). split; [exact Hc|].
    apply in_flat_map. exists (Gamma). split; [exact HG|].
    apply in_flat_map. exists (children). split; [exact Ht|].
    apply in_flat_map. exists (A). split; [exact HA|].
    apply in_flat_map. exists (B). split; [exact HB|].
    cbn. auto.
Qed.

Lemma template_or_input_in : forall cs gs os tss trees Phi c Gamma o children A B,
  In (c) cs -> In (Gamma) gs -> In (o) os -> In (children) tss -> In (A) Phi -> In (B) Phi ->
  In (template_or_input c Gamma o children A B) (raw_rule_templates cs gs os tss trees Phi).
Proof.
  intros cs gs os tss trees Phi c Gamma o children A B Hc HG Ho Ht HA HB .
  apply in_concat. exists (templates_binary_inputs cs gs os tss trees Phi). split.
  - right. right. left. reflexivity.
  - unfold templates_binary_inputs.
    apply in_flat_map. exists (c). split; [exact Hc|].
    apply in_flat_map. exists (Gamma). split; [exact HG|].
    apply in_flat_map. exists (o). split; [exact Ho|].
    apply in_flat_map. exists (children). split; [exact Ht|].
    apply in_flat_map. exists (A). split; [exact HA|].
    apply in_flat_map. exists (B). split; [exact HB|].
    cbn. auto.
Qed.

Lemma template_or_output_left_in : forall cs gs os tss trees Phi c Gamma children A B,
  In (c) cs -> In (Gamma) gs -> In (children) tss -> In (A) Phi -> In (B) Phi ->
  In (template_or_output_left c Gamma children A B) (raw_rule_templates cs gs os tss trees Phi).
Proof.
  intros cs gs os tss trees Phi c Gamma children A B Hc HG Ht HA HB .
  apply in_concat. exists (templates_binary_outputs cs gs os tss trees Phi). split.
  - right. right. right. left. reflexivity.
  - unfold templates_binary_outputs.
    apply in_flat_map. exists (c). split; [exact Hc|].
    apply in_flat_map. exists (Gamma). split; [exact HG|].
    apply in_flat_map. exists (children). split; [exact Ht|].
    apply in_flat_map. exists (A). split; [exact HA|].
    apply in_flat_map. exists (B). split; [exact HB|].
    cbn. auto.
Qed.

Lemma template_or_output_right_in : forall cs gs os tss trees Phi c Gamma children A B,
  In (c) cs -> In (Gamma) gs -> In (children) tss -> In (A) Phi -> In (B) Phi ->
  In (template_or_output_right c Gamma children A B) (raw_rule_templates cs gs os tss trees Phi).
Proof.
  intros cs gs os tss trees Phi c Gamma children A B Hc HG Ht HA HB .
  apply in_concat. exists (templates_binary_outputs cs gs os tss trees Phi). split.
  - right. right. right. left. reflexivity.
  - unfold templates_binary_outputs.
    apply in_flat_map. exists (c). split; [exact Hc|].
    apply in_flat_map. exists (Gamma). split; [exact HG|].
    apply in_flat_map. exists (children). split; [exact Ht|].
    apply in_flat_map. exists (A). split; [exact HA|].
    apply in_flat_map. exists (B). split; [exact HB|].
    cbn. auto.
Qed.

Lemma template_imp_output_in : forall cs gs os tss trees Phi c Gamma children A B,
  In (c) cs -> In (Gamma) gs -> In (children) tss -> In (A) Phi -> In (B) Phi ->
  In (template_imp_output c Gamma children A B) (raw_rule_templates cs gs os tss trees Phi).
Proof.
  intros cs gs os tss trees Phi c Gamma children A B Hc HG Ht HA HB .
  apply in_concat. exists (templates_binary_outputs cs gs os tss trees Phi). split.
  - right. right. right. left. reflexivity.
  - unfold templates_binary_outputs.
    apply in_flat_map. exists (c). split; [exact Hc|].
    apply in_flat_map. exists (Gamma). split; [exact HG|].
    apply in_flat_map. exists (children). split; [exact Ht|].
    apply in_flat_map. exists (A). split; [exact HA|].
    apply in_flat_map. exists (B). split; [exact HB|].
    cbn. auto.
Qed.

Lemma template_imp_input_in : forall cs gs os tss trees Phi c Gamma o children A B,
  In (c) cs -> In (Gamma) gs -> In (o) os -> In (children) tss -> In (A) Phi -> In (B) Phi ->
  In (template_imp_input c Gamma o children A B) (raw_rule_templates cs gs os tss trees Phi).
Proof.
  intros cs gs os tss trees Phi c Gamma o children A B Hc HG Ho Ht HA HB .
  apply in_concat. exists (templates_binary_inputs cs gs os tss trees Phi). split.
  - right. right. left. reflexivity.
  - unfold templates_binary_inputs.
    apply in_flat_map. exists (c). split; [exact Hc|].
    apply in_flat_map. exists (Gamma). split; [exact HG|].
    apply in_flat_map. exists (o). split; [exact Ho|].
    apply in_flat_map. exists (children). split; [exact Ht|].
    apply in_flat_map. exists (A). split; [exact HA|].
    apply in_flat_map. exists (B). split; [exact HB|].
    cbn. auto.
Qed.

Lemma template_diamond_input_in : forall cs gs os tss trees Phi c Gamma o children A,
  In (c) cs -> In (Gamma) gs -> In (o) os -> In (children) tss -> In (A) Phi ->
  In (template_diamond_input c Gamma o children A) (raw_rule_templates cs gs os tss trees Phi).
Proof.
  intros cs gs os tss trees Phi c Gamma o children A Hc HG Ho Ht HA .
  apply in_concat. exists (templates_diamond_input cs gs os tss trees Phi). split.
  - right. right. right. right. left. reflexivity.
  - unfold templates_diamond_input.
    apply in_flat_map. exists (c). split; [exact Hc|].
    apply in_flat_map. exists (Gamma). split; [exact HG|].
    apply in_flat_map. exists (o). split; [exact Ho|].
    apply in_flat_map. exists (children). split; [exact Ht|].
    apply in_flat_map. exists (A). split; [exact HA|].
    cbn. auto.
Qed.

Lemma template_box_output_in : forall cs gs os tss trees Phi c Gamma children A,
  In (c) cs -> In (Gamma) gs -> In (children) tss -> In (A) Phi ->
  In (template_box_output c Gamma children A) (raw_rule_templates cs gs os tss trees Phi).
Proof.
  intros cs gs os tss trees Phi c Gamma children A Hc HG Ht HA .
  apply in_concat. exists (templates_box_output cs gs os tss trees Phi). split.
  - right. right. right. right. right. left. reflexivity.
  - unfold templates_box_output.
    apply in_flat_map. exists (c). split; [exact Hc|].
    apply in_flat_map. exists (Gamma). split; [exact HG|].
    apply in_flat_map. exists (children). split; [exact Ht|].
    apply in_flat_map. exists (A). split; [exact HA|].
    cbn. auto.
Qed.

Lemma template_prop_diamond_in : forall cs gs os tss trees Phi outer path t A,
  In (outer) cs -> In (path) cs -> In (t) trees -> In (A) Phi -> reflexive_context path -> output_free (fill outer (fill path t)) ->
  In (template_prop_diamond outer path t A) (raw_rule_templates cs gs os tss trees Phi).
Proof.
  intros cs gs os tss trees Phi outer path t A Houter Hpath Ht HA Hs Hfree.
  apply in_concat. exists (templates_prop_diamond cs gs os tss trees Phi). split.
  - right. right. right. right. right. right. left. reflexivity.
  - unfold templates_prop_diamond.
    apply in_flat_map. exists (outer). split; [exact Houter|].
    apply in_flat_map. exists (path). split; [exact Hpath|].
    apply in_flat_map. exists (t). split; [exact Ht|].
    apply in_flat_map. exists (A). split; [exact HA|].
    destruct (template_reflexive_dec path) as [HS|HS]; [|contradiction].
    destruct (Nat.eq_dec (outputs (fill outer (fill path t))) 0); [now left|contradiction].
Qed.

Lemma template_prop_box_in : forall cs gs os tss trees Phi outer path t A,
  In (outer) cs -> In (path) cs -> In (t) trees -> In (A) Phi -> reflexive_context path -> root_has (Box A) (fill path t) ->
  In (template_prop_box outer path t A) (raw_rule_templates cs gs os tss trees Phi).
Proof.
  intros cs gs os tss trees Phi outer path t A Houter Hpath Ht HA Hs Hbox.
  apply in_concat. exists (templates_prop_box cs gs os tss trees Phi). split.
  - right. right. right. right. right. right. right. left. reflexivity.
  - unfold templates_prop_box.
    apply in_flat_map. exists (outer). split; [exact Houter|].
    apply in_flat_map. exists (path). split; [exact Hpath|].
    apply in_flat_map. exists (t). split; [exact Ht|].
    apply in_flat_map. exists (A). split; [exact HA|].
    destruct (template_reflexive_dec path) as [HS|HS]; [|contradiction].
    destruct (template_root_has_dec (Box A) (fill path t)); [now left|contradiction].
Qed.

(** A parameter certificate exposes one concrete raw-rule template and
    the membership of all its parameters in the finite pools. No bound or
    unbounded search is hidden in this completeness interface. *)
Inductive raw_rule_parameters (cs : list context) (gs : list (list formula))
    (os : list (option formula)) (tss : list (list tree)) (trees : list tree)
    (Phi : list formula) : raw_instance -> Prop :=
| parameters_id : forall c Gamma children p,
    In (c) cs -> In (Gamma) gs -> In (children) tss -> In (Atom p) Phi ->
    raw_rule_parameters cs gs os tss trees Phi (template_id c Gamma children p)
| parameters_bot : forall c Gamma o children,
    In (c) cs -> In (Gamma) gs -> In (o) os -> In (children) tss ->
    raw_rule_parameters cs gs os tss trees Phi (template_bot c Gamma o children)
| parameters_and_input : forall c Gamma o children A B,
    In (c) cs -> In (Gamma) gs -> In (o) os -> In (children) tss -> In (A) Phi -> In (B) Phi ->
    raw_rule_parameters cs gs os tss trees Phi (template_and_input c Gamma o children A B)
| parameters_and_output : forall c Gamma children A B,
    In (c) cs -> In (Gamma) gs -> In (children) tss -> In (A) Phi -> In (B) Phi ->
    raw_rule_parameters cs gs os tss trees Phi (template_and_output c Gamma children A B)
| parameters_or_input : forall c Gamma o children A B,
    In (c) cs -> In (Gamma) gs -> In (o) os -> In (children) tss -> In (A) Phi -> In (B) Phi ->
    raw_rule_parameters cs gs os tss trees Phi (template_or_input c Gamma o children A B)
| parameters_or_output_left : forall c Gamma children A B,
    In (c) cs -> In (Gamma) gs -> In (children) tss -> In (A) Phi -> In (B) Phi ->
    raw_rule_parameters cs gs os tss trees Phi (template_or_output_left c Gamma children A B)
| parameters_or_output_right : forall c Gamma children A B,
    In (c) cs -> In (Gamma) gs -> In (children) tss -> In (A) Phi -> In (B) Phi ->
    raw_rule_parameters cs gs os tss trees Phi (template_or_output_right c Gamma children A B)
| parameters_imp_output : forall c Gamma children A B,
    In (c) cs -> In (Gamma) gs -> In (children) tss -> In (A) Phi -> In (B) Phi ->
    raw_rule_parameters cs gs os tss trees Phi (template_imp_output c Gamma children A B)
| parameters_imp_input : forall c Gamma o children A B,
    In (c) cs -> In (Gamma) gs -> In (o) os -> In (children) tss -> In (A) Phi -> In (B) Phi ->
    raw_rule_parameters cs gs os tss trees Phi (template_imp_input c Gamma o children A B)
| parameters_diamond_input : forall c Gamma o children A,
    In (c) cs -> In (Gamma) gs -> In (o) os -> In (children) tss -> In (A) Phi ->
    raw_rule_parameters cs gs os tss trees Phi (template_diamond_input c Gamma o children A)
| parameters_box_output : forall c Gamma children A,
    In (c) cs -> In (Gamma) gs -> In (children) tss -> In (A) Phi ->
    raw_rule_parameters cs gs os tss trees Phi (template_box_output c Gamma children A)
| parameters_prop_diamond : forall outer path t A,
    In (outer) cs -> In (path) cs -> In (t) trees -> In (A) Phi -> reflexive_context path -> output_free (fill outer (fill path t)) ->
    raw_rule_parameters cs gs os tss trees Phi (template_prop_diamond outer path t A)
| parameters_prop_box : forall outer path t A,
    In (outer) cs -> In (path) cs -> In (t) trees -> In (A) Phi -> reflexive_context path -> root_has (Box A) (fill path t) ->
    raw_rule_parameters cs gs os tss trees Phi (template_prop_box outer path t A).

Theorem raw_rule_templates_complete : forall cs gs os tss trees Phi I,
  raw_rule_parameters cs gs os tss trees Phi I ->
  In I (raw_rule_templates cs gs os tss trees Phi).
Proof.
  intros cs gs os tss trees Phi I H. destruct H.
  - eapply template_id_in; eassumption.
  - eapply template_bot_in; eassumption.
  - eapply template_and_input_in; eassumption.
  - eapply template_and_output_in; eassumption.
  - eapply template_or_input_in; eassumption.
  - eapply template_or_output_left_in; eassumption.
  - eapply template_or_output_right_in; eassumption.
  - eapply template_imp_output_in; eassumption.
  - eapply template_imp_input_in; eassumption.
  - eapply template_diamond_input_in; eassumption.
  - eapply template_box_output_in; eassumption.
  - eapply template_prop_diamond_in; eassumption.
  - eapply template_prop_box_in; eassumption.
Qed.

Print Assumptions raw_rule_templates_sound.
Print Assumptions raw_rule_templates_complete.

(** Regression checks: the finite enumerator includes the new reflexive
    instances even when its context pool contains only the empty path. *)
Example enumerate_reflexive_diamond : forall A,
  In (template_prop_diamond Hole Hole (input_leaf []) A)
    (raw_rule_templates [Hole] [] [] [] [input_leaf []] [A]).
Proof.
  intro A. apply template_prop_diamond_in;
    simpl; auto using reflexive_context_all; reflexivity.
Qed.

Example enumerate_reflexive_box : forall A,
  In (template_prop_box Hole Hole (Node [Box A] (Some A) []) A)
    (raw_rule_templates [Hole] [] [] [] [Node [Box A] (Some A) []] [A]).
Proof.
  intro A. apply template_prop_box_in;
    simpl; auto using reflexive_context_all.
Qed.

Print Assumptions enumerate_reflexive_diamond.
Print Assumptions enumerate_reflexive_box.
