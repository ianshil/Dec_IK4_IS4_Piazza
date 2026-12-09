From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus IS4.Nested.NestedIdentity IS4.Nested.NestedStructural IS4.Nested.NestedOccurrences
  IS4.Nested.MultisetTranslation IS4.Nested.CutReduction.
Import ListNotations.

Definition aligned_inputs A o Gamma Delta Xi :=
  same_inputs Gamma Xi /\
  ((o = None /\ same_inputs Delta Xi) \/
   (o = Some A /\ same_inputs Delta (A :: Xi))).

Inductive cut_alignment (A : formula) : tree -> tree -> tree -> Prop :=
| ca_node : forall Gamma Delta Xi o p ls rs cs,
    aligned_inputs A o Gamma Delta Xi ->
    cut_alignment_list A ls rs cs ->
    cut_alignment A (Node Gamma o ls) (Node Delta p rs) (Node Xi p cs)
with cut_alignment_list (A : formula) : list tree -> list tree -> list tree -> Prop :=
| ca_nil : cut_alignment_list A [] [] []
| ca_cons : forall l r c ls rs cs,
    cut_alignment A l r c -> cut_alignment_list A ls rs cs ->
    cut_alignment_list A (l :: ls) (r :: rs) (c :: cs).

Inductive cut_alignment_context (A : formula) : context -> context -> context -> Prop :=
| cac_hole : cut_alignment_context A Hole Hole Hole
| cac_under : forall Gamma Delta Xi o p lb rb cb lc rc cc la ra ca,
    aligned_inputs A o Gamma Delta Xi ->
    cut_alignment_list A lb rb cb ->
    cut_alignment_context A lc rc cc ->
    cut_alignment_list A la ra ca ->
    cut_alignment_context A
      (Under Gamma o lb lc la) (Under Delta p rb rc ra) (Under Xi p cb cc ca).

Lemma ca_list_app : forall A ls rs cs,
  cut_alignment_list A ls rs cs -> forall ls' rs' cs',
  cut_alignment_list A ls' rs' cs' ->
  cut_alignment_list A (ls ++ ls') (rs ++ rs') (cs ++ cs').
Proof. intros A ls rs cs H. induction H; intros; simpl; constructor || assumption; auto. Qed.

Lemma ca_fill : forall A lc rc cc,
  cut_alignment_context A lc rc cc -> forall l r c,
  cut_alignment A l r c ->
  cut_alignment A (fill lc l) (fill rc r) (fill cc c).
Proof.
  intros A lc rc cc H. induction H; intros l r c Hc; simpl; [exact Hc |].
  constructor; [exact H |]. apply ca_list_app; [exact H0 |].
  constructor; [now apply IHcut_alignment_context |exact H2].
Qed.

Lemma ca_list_focus_left : forall A before l after rs cs,
  cut_alignment_list A (before ++ l :: after) rs cs ->
  exists rb r ra cb c ca,
    rs = rb ++ r :: ra /\ cs = cb ++ c :: ca /\
    cut_alignment_list A before rb cb /\ cut_alignment A l r c /\
    cut_alignment_list A after ra ca.
Proof.
  intros A before. induction before as [|x before IH]; intros l after rs cs H.
  - inversion H as [|l0 r c ls0 rs0 cs0 Hhead Htail]; subst. exists [], r, rs0, [], c, cs0. simpl.
    repeat split; auto using ca_nil.
  - inversion H as [|l0 r c ls0 rs0 cs0 Hhead Htail]; subst.
    destruct (IH l after rs0 cs0 Htail) as [rb [r' [ra [cb [c' [ca [Er [Ec [Hb [Hm Ha]]]]]]]]]].
    exists (r :: rb), r', ra, (c :: cb), c', ca. simpl.
    subst rs0 cs0. repeat split; auto using ca_cons.
Qed.

Lemma ca_list_focus_right : forall A before r after ls cs,
  cut_alignment_list A ls (before ++ r :: after) cs ->
  exists lb l la cb c ca,
    ls = lb ++ l :: la /\ cs = cb ++ c :: ca /\
    cut_alignment_list A lb before cb /\ cut_alignment A l r c /\
    cut_alignment_list A la after ca.
Proof.
  intros A before. induction before as [|x before IH]; intros r after ls cs H.
  - inversion H as [|l r0 c ls0 rs0 cs0 Hhead Htail]; subst. exists [], l, ls0, [], c, cs0. simpl.
    repeat split; auto using ca_nil.
  - inversion H as [|l r0 c ls0 rs0 cs0 Hhead Htail]; subst.
    destruct (IH r after ls0 cs0 Htail) as [lb [l' [la [cb [c' [ca [El [Ec [Hb [Hm Ha]]]]]]]]]].
    exists (l :: lb), l', la, (c :: cb), c', ca. simpl.
    subst ls0 cs0. repeat split; auto using ca_cons.
Qed.

Lemma ca_focus_left : forall A lc l r c,
  cut_alignment A (fill lc l) r c ->
  exists rc cc r' c', r = fill rc r' /\ c = fill cc c' /\
    cut_alignment_context A lc rc cc /\ cut_alignment A l r' c'.
Proof.
  intros A lc. induction lc as [|Gamma o before lc IH after]; intros l r c H.
  - exists Hole, Hole, r, c. simpl. auto using cac_hole.
  - inversion H as [Gamma0 Delta Xi o0 p ls rs cs Hi Hchildren]; subst.
    destruct (ca_list_focus_left A before (fill lc l) after rs cs Hchildren)
      as [rb [r' [ra [cb [c' [ca [Er [Ec [Hb [Hm Ha]]]]]]]]]].
    destruct (IH l r' c' Hm) as [rc [cc [r'' [c'' [Er' [Ec' [Hc Hf]]]]]]].
    exists (Under Delta p rb rc ra), (Under Xi p cb cc ca), r'', c''.
    simpl. subst rs cs r' c'. repeat split; auto using cac_under.
Qed.

Lemma ca_focus_right : forall A rc r l c,
  cut_alignment A l (fill rc r) c ->
  exists lc cc l' c', l = fill lc l' /\ c = fill cc c' /\
    cut_alignment_context A lc rc cc /\ cut_alignment A l' r c'.
Proof.
  intros A rc. induction rc as [|Delta p before rc IH after]; intros r l c H.
  - exists Hole, Hole, l, c. simpl. auto using cac_hole.
  - inversion H as [Gamma Delta0 Xi o p0 ls rs cs Hi Hchildren]; subst.
    destruct (ca_list_focus_right A before (fill rc r) after ls cs Hchildren)
      as [lb [l' [la [cb [c' [ca [El [Ec [Hb [Hm Ha]]]]]]]]]].
    destruct (IH r l' c' Hm) as [lc [cc [l'' [c'' [El' [Ec' [Hc Hf]]]]]]].
    exists (Under Gamma o lb lc la), (Under Xi p cb cc ca), l'', c''.
    simpl. subst ls cs l' c'. repeat split; auto using cac_under.
Qed.

Lemma ca_list_permute_left : forall A ls ls', Permutation ls ls' -> forall rs cs,
  cut_alignment_list A ls rs cs -> exists rs' cs',
  cut_alignment_list A ls' rs' cs' /\ Permutation rs rs' /\ Permutation cs cs'.
Proof.
  intros A ls ls' H. induction H; intros rs cs HC.
  - inversion HC; subst. exists [], []. repeat split; constructor.
  - inversion HC as [|ln rn cn ls0 rs0 cs0 Hhead Htail]; subst.
    destruct (IHPermutation rs0 cs0 Htail) as [rs' [cs' [Ha [Hr Hc]]]].
    exists (rn :: rs'), (cn :: cs'). repeat split; auto using ca_cons, perm_skip.
  - inversion HC as [|l1 r1 c1 ls1 rs1 cs1 Hhead1 Htail1]; subst.
    inversion Htail1 as [|l2 r2 c2 ls2 rs2 cs2 Hhead2 Htail2]; subst.
    exists (r2 :: r1 :: rs2), (c2 :: c1 :: cs2).
    repeat split; auto using ca_cons, perm_swap.
  - destruct (IHPermutation1 rs cs HC) as [rs' [cs' [Ha [Hr Hc]]]].
    destruct (IHPermutation2 rs' cs' Ha) as [rs'' [cs'' [Ha' [Hr' Hc']]]].
    exists rs'', cs''. repeat split; eauto using Permutation_trans.
Qed.

Lemma ca_list_permute_right : forall A rs rs', Permutation rs rs' -> forall ls cs,
  cut_alignment_list A ls rs cs -> exists ls' cs',
  cut_alignment_list A ls' rs' cs' /\ Permutation ls ls' /\ Permutation cs cs'.
Proof.
  intros A rs rs' H. induction H; intros ls cs HC.
  - inversion HC; subst. exists [], []. repeat split; constructor.
  - inversion HC as [|ln rn cn ls0 rs0 cs0 Hhead Htail]; subst.
    destruct (IHPermutation ls0 cs0 Htail) as [ls' [cs' [Ha [Hl Hc]]]].
    exists (ln :: ls'), (cn :: cs'). repeat split; auto using ca_cons, perm_skip.
  - inversion HC as [|l1 r1 c1 ls1 rs1 cs1 Hhead1 Htail1]; subst.
    inversion Htail1 as [|l2 r2 c2 ls2 rs2 cs2 Hhead2 Htail2]; subst.
    exists (l2 :: l1 :: ls2), (c2 :: c1 :: cs2).
    repeat split; auto using ca_cons, perm_swap.
  - destruct (IHPermutation1 ls cs HC) as [ls' [cs' [Ha [Hl Hc]]]].
    destruct (IHPermutation2 ls' cs' Ha) as [ls'' [cs'' [Ha' [Hl' Hc']]]].
    exists ls'', cs''. repeat split; eauto using Permutation_trans.
Qed.

Definition ca_left_display A L L' := forall R C,
  cut_alignment A L R C -> exists R' C',
  cut_alignment A L' R' C' /\ display R R' /\ display C C'.

Definition ca_right_display A R R' := forall L C,
  cut_alignment A L R C -> exists L' C',
  cut_alignment A L' R' C' /\ display L L' /\ display C C'.

Lemma ca_left_display_inputs : forall A Gamma Delta o ts,
  same_inputs Gamma Delta -> ca_left_display A (Node Gamma o ts) (Node Delta o ts).
Proof.
  intros A Gamma Delta o ts HE R C H.
  inversion H as [Gamma0 Rho Xi o0 p ls rs cs Hi Hchildren]; subst.
  exists (Node Rho p rs), (Node Xi p cs). split; [|split; apply display_refl].
  constructor; [|exact Hchildren]. destruct Hi as [Hleft Hright]. split; [|exact Hright].
  intro B. rewrite <- (HE B). apply Hleft.
Qed.

Lemma ca_right_display_inputs : forall A Gamma Delta o ts,
  same_inputs Gamma Delta -> ca_right_display A (Node Gamma o ts) (Node Delta o ts).
Proof.
  intros A Gamma Delta o ts HE L C H.
  inversion H as [Lambda Gamma0 Xi p o0 ls rs cs Hi Hchildren]; subst.
  exists (Node Lambda p ls), (Node Xi o cs). split; [|split; apply display_refl].
  constructor; [|exact Hchildren]. destruct Hi as [Hleft [[E Hright] |[E Hright]]];
    split; [exact Hleft | |exact Hleft |]; [left |right]; split; [exact E | |exact E |];
    intro B; rewrite <- (HE B); apply Hright.
Qed.

Lemma ca_left_display_children : forall A Gamma o ts us,
  Permutation ts us -> ca_left_display A (Node Gamma o ts) (Node Gamma o us).
Proof.
  intros A Gamma o ts us HP R C H.
  inversion H as [Gamma0 Delta Xi o0 p ls rs cs Hi Hchildren]; subst.
  destruct (ca_list_permute_left A ts us HP rs cs Hchildren)
    as [rs' [cs' [Ha [Hr Hc]]]].
  exists (Node Delta p rs'), (Node Xi p cs').
  split; [now constructor |split; now apply display_children].
Qed.

Lemma ca_right_display_children : forall A Gamma o ts us,
  Permutation ts us -> ca_right_display A (Node Gamma o ts) (Node Gamma o us).
Proof.
  intros A Gamma o ts us HP L C H.
  inversion H as [Lambda Gamma0 Xi p o0 ls rs cs Hi Hchildren]; subst.
  destruct (ca_list_permute_right A ts us HP ls cs Hchildren)
    as [ls' [cs' [Ha [Hl Hc]]]].
  exists (Node Lambda p ls'), (Node Xi o cs').
  split; [now constructor |split; now apply display_children].
Qed.

Lemma ca_left_display_inside : forall A c s t,
  ca_left_display A s t -> ca_left_display A (fill c s) (fill c t).
Proof.
  intros A c s t H R C Ha.
  destruct (ca_focus_left A c s R C Ha)
    as [rc [cc [r [v [ER [EC [Hc Hf]]]]]]].
  destruct (H r v Hf) as [r' [v' [Ha' [Hr Hv]]]].
  exists (fill rc r'), (fill cc v'). subst R C.
  split; [eapply ca_fill; eassumption |split; now apply display_inside].
Qed.

Lemma ca_right_display_inside : forall A c s t,
  ca_right_display A s t -> ca_right_display A (fill c s) (fill c t).
Proof.
  intros A c s t H L C Ha.
  destruct (ca_focus_right A c s L C Ha)
    as [lc [cc [l [v [EL [EC [Hc Hf]]]]]]].
  destruct (H l v Hf) as [l' [v' [Ha' [Hl Hv]]]].
  exists (fill lc l'), (fill cc v'). subst L C.
  split; [eapply ca_fill; eassumption |split; now apply display_inside].
Qed.

Lemma ca_display_both_left : forall A s t, display s t ->
  ca_left_display A s t /\ ca_left_display A t s.
Proof.
  intros A s t H. induction H.
  - split; intros R C Ha; exists R, C; auto using display_refl.
  - tauto.
  - destruct IHdisplay1 as [Hst Hts]. destruct IHdisplay2 as [Htu Hut].
    split; intros R C Ha.
    + destruct (Hst R C Ha) as [R' [C' [Ha' [Hr Hc]]]].
      destruct (Htu R' C' Ha') as [R'' [C'' [Ha'' [Hr' Hc']]]].
      exists R'', C''. split; [exact Ha'' |split; eauto using display_trans].
    + destruct (Hut R C Ha) as [R' [C' [Ha' [Hr Hc]]]].
      destruct (Hts R' C' Ha') as [R'' [C'' [Ha'' [Hr' Hc']]]].
      exists R'', C''. split; [exact Ha'' |split; eauto using display_trans].
  - split; apply ca_left_display_inputs; [exact H |intro B; symmetry; apply H].
  - split; apply ca_left_display_children; auto using Permutation_sym.
  - destruct IHdisplay as [Hst Hts]. split; now apply ca_left_display_inside.
Qed.

Lemma ca_display_both_right : forall A s t, display s t ->
  ca_right_display A s t /\ ca_right_display A t s.
Proof.
  intros A s t H. induction H.
  - split; intros L C Ha; exists L, C; auto using display_refl.
  - tauto.
  - destruct IHdisplay1 as [Hst Hts]. destruct IHdisplay2 as [Htu Hut].
    split; intros L C Ha.
    + destruct (Hst L C Ha) as [L' [C' [Ha' [Hl Hc]]]].
      destruct (Htu L' C' Ha') as [L'' [C'' [Ha'' [Hl' Hc']]]].
      exists L'', C''. split; [exact Ha'' |split; eauto using display_trans].
    + destruct (Hut L C Ha) as [L' [C' [Ha' [Hl Hc]]]].
      destruct (Hts L' C' Ha') as [L'' [C'' [Ha'' [Hl' Hc']]]].
      exists L'', C''. split; [exact Ha'' |split; eauto using display_trans].
  - split; apply ca_right_display_inputs; [exact H |intro B; symmetry; apply H].
  - split; apply ca_right_display_children; auto using Permutation_sym.
  - destruct IHdisplay as [Hst Hts]. split; now apply ca_right_display_inside.
Qed.

Theorem cut_alignment_display_left : forall A L L', display L L' ->
  forall R C, cut_alignment A L R C -> exists R' C',
    cut_alignment A L' R' C' /\ display R R' /\ display C C'.
Proof. intros A L L' H. exact (proj1 (ca_display_both_left A L L' H)). Qed.

Theorem cut_alignment_display_right : forall A R R', display R R' ->
  forall L C, cut_alignment A L R C -> exists L' C',
    cut_alignment A L' R' C' /\ display L L' /\ display C C'.
Proof. intros A R R' H. exact (proj1 (ca_display_both_right A R R' H)). Qed.

Scheme cut_alignment_ind_all := Induction for cut_alignment Sort Prop
  with cut_alignment_list_ind_all := Induction for cut_alignment_list Sort Prop.
Combined Scheme cut_alignment_mutind from cut_alignment_ind_all, cut_alignment_list_ind_all.

Lemma ca_node_childwise : forall Gamma o ts us,
  Forall2 display ts us -> display (Node Gamma o ts) (Node Gamma o us).
Proof. intros. exact (display_childwise ts us H Gamma o []). Qed.

Lemma ca_forget_cut_all : forall A,
  (forall L R C, cut_alignment A L R C -> display (erase L) (erase C)) /\
  (forall ls rs cs, cut_alignment_list A ls rs cs ->
    Forall2 display (map erase ls) (map erase cs)).
Proof.
  intro A. apply cut_alignment_mutind; intros.
  - cbn [erase]. eapply display_trans.
    + apply display_inputs. exact (proj1 a).
    + now apply ca_node_childwise.
  - constructor.
  - cbn [map]. now constructor.
Qed.

Theorem cut_alignment_forget_cut : forall A L R C,
  cut_alignment A L R C -> display (erase L) (erase C).
Proof. intro A. exact (proj1 (ca_forget_cut_all A)). Qed.

Theorem cut_alignment_list_forget_cut : forall A ls rs cs,
  cut_alignment_list A ls rs cs -> Forall2 display (map erase ls) (map erase cs).
Proof. intro A. exact (proj2 (ca_forget_cut_all A)). Qed.

Lemma ca_context_erase_left : forall A lc rc cc,
  cut_alignment_context A lc rc cc -> forall t,
  display (fill (erase_context lc) t) (fill (erase_context cc) t).
Proof.
  intros A lc rc cc H. induction H; intro t; cbn [erase_context fill];
    [apply display_refl |].
  eapply display_trans.
  - apply display_inputs. exact (proj1 H).
  - apply ca_node_childwise, Forall2_app.
    + eapply cut_alignment_list_forget_cut. exact H0.
    + constructor; [apply IHcut_alignment_context |].
      eapply cut_alignment_list_forget_cut. exact H2.
Qed.

Lemma ca_erase : forall A t, cut_alignment A (erase t) t t.
Proof.
  intros A. induction t as [Gamma o ts IH]. cbn [erase]. constructor.
  - split; [intro B; reflexivity |left; split; [reflexivity |intro B; reflexivity]].
  - induction ts; cbn [map]; [constructor |]. inversion IH; subst.
    constructor; auto.
Qed.

Lemma ca_list_erase : forall A ts, cut_alignment_list A (map erase ts) ts ts.
Proof. intros A ts. induction ts; cbn [map]; constructor; auto using ca_erase. Qed.

Lemma ca_context_erase : forall A c,
  cut_alignment_context A (erase_context c) c c.
Proof.
  intros A c. induction c; cbn [erase_context]; constructor; auto using ca_list_erase.
  split; [intro B; reflexivity |left; split; [reflexivity |intro B; reflexivity]].
Qed.

Theorem cut_alignment_concrete : forall A c Gamma o ts,
  cut_alignment A (cut_left A c Gamma ts)
    (fill c (Node (A :: Gamma) o ts)) (fill c (Node Gamma o ts)).
Proof.
  intros. unfold cut_left. apply ca_fill; [apply ca_context_erase |].
  constructor; [|apply ca_list_erase].
  split; [intro B; reflexivity |right; split; [reflexivity |intro B; reflexivity]].
Qed.

Lemma ca_outputs_all : forall A,
  (forall L R C, cut_alignment A L R C -> outputs R = outputs C) /\
  (forall ls rs cs, cut_alignment_list A ls rs cs ->
    fold_right (fun t n => outputs t + n) 0 rs =
    fold_right (fun t n => outputs t + n) 0 cs).
Proof. intro A. apply cut_alignment_mutind; intros; cbn [outputs fold_right]; congruence. Qed.

Lemma ca_outputs : forall A L R C, cut_alignment A L R C -> outputs R = outputs C.
Proof. intro A. exact (proj1 (ca_outputs_all A)). Qed.

Lemma ca_full : forall A L R C, cut_alignment A L R C -> full R -> full C.
Proof. intros A L R C H. unfold full. now rewrite (ca_outputs A L R C H). Qed.

Lemma ca_free_all : forall A,
  (forall L R C, cut_alignment A L R C -> output_free L ->
    display L (erase C) /\ display R C) /\
  (forall ls rs cs, cut_alignment_list A ls rs cs ->
    fold_right (fun t n => outputs t + n) 0 ls = 0 ->
    Forall2 display ls (map erase cs) /\ Forall2 display rs cs).
Proof.
  intro A. apply cut_alignment_mutind.
  - intros Gamma Delta Xi o p ls rs cs Hi Ha IH HF.
    unfold output_free in HF. cbn [outputs] in HF.
    destruct o; [cbn [output_weight] in HF; lia |].
    cbn [output_weight] in HF. specialize (IH HF). destruct IH as [Hl Hr].
    destruct Hi as [Hi [[_ Hi'] |[E _]]]; [|discriminate]. split.
    + cbn [erase]. eapply display_trans; [apply display_inputs; exact Hi |].
      now apply ca_node_childwise.
    + eapply display_trans; [apply display_inputs; exact Hi' |].
      now apply ca_node_childwise.
  - intros _. split; constructor.
  - intros l r c ls rs cs Ha IH Hs IHs HF. cbn [fold_right] in HF.
    destruct (IH ltac:(unfold output_free; lia)) as [Hl Hr].
    destruct (IHs ltac:(lia)) as [Hls Hrs]. cbn [map]. split; now constructor.
Qed.

Lemma ca_free : forall A L R C, cut_alignment A L R C -> output_free L ->
  display L (erase C) /\ display R C.
Proof. intro A. exact (proj1 (ca_free_all A)). Qed.

Lemma ca_list_free : forall A ls rs cs, cut_alignment_list A ls rs cs ->
  fold_right (fun t n => outputs t + n) 0 ls = 0 ->
  Forall2 display ls (map erase cs) /\ Forall2 display rs cs.
Proof. intro A. exact (proj2 (ca_free_all A)). Qed.

Lemma ca_context_free : forall A lc rc cc,
  cut_alignment_context A lc rc cc -> free_context lc -> forall t,
  display (fill lc t) (fill (erase_context cc) t) /\ display (fill rc t) (fill cc t).
Proof.
  intros A lc rc cc H. induction H; intros HF t; cbn [fill erase_context];
    [split; apply display_refl |].
  unfold free_context, output_free in HF. cbn [fill outputs] in HF.
  rewrite fold_right_app in HF. cbn [fold_right] in HF.
  rewrite fold_plus in HF. destruct o; [cbn [output_weight] in HF; lia |].
  cbn [output_weight] in HF.
  destruct (ca_list_free A lb rb cb H0 ltac:(lia)) as [Hlb Hrb].
  destruct (ca_list_free A la ra ca H2 ltac:(lia)) as [Hla Hra].
  destruct (IHcut_alignment_context ltac:(unfold free_context, output_free; lia) t)
    as [Hlc Hrc].
  destruct H as [Hi [[_ Hi'] |[E _]]]; [|discriminate]. split.
  - eapply display_trans; [apply display_inputs; exact Hi |].
    apply ca_node_childwise, Forall2_app; [exact Hlb |]. now constructor.
  - eapply display_trans; [apply display_inputs; exact Hi' |].
    apply ca_node_childwise, Forall2_app; [exact Hrb |]. now constructor.
Qed.

Lemma ca_output_occurrence_all : forall A,
  (forall L R C, cut_alignment A L R C -> 0 < outputs L ->
    some_node (fun _ o => o = Some A) L) /\
  (forall ls rs cs, cut_alignment_list A ls rs cs ->
    0 < fold_right (fun t n => outputs t + n) 0 ls ->
    Exists (some_node (fun _ o => o = Some A)) ls).
Proof.
  intro A. apply cut_alignment_mutind.
  - intros Gamma Delta Xi o p ls rs cs Hi Ha IH HF.
    rewrite some_node_node. destruct Hi as [_ [[E _] |[E _]]]; subst o.
    + right. apply IH. cbn [outputs output_weight] in HF. exact HF.
    + now left.
  - cbn [fold_right]. lia.
  - intros l r c ls rs cs Ha IH Hs IHs HF. cbn [fold_right] in HF.
    destruct (Nat.eq_dec (outputs l) 0) as [E |Hne].
    + apply Exists_cons_tl, IHs. lia.
    + apply Exists_cons_hd, IH. lia.
Qed.

Lemma ca_output_focus : forall A L R C, cut_alignment A L R C -> full L ->
  exists lc Gamma ts, L = fill lc (Node Gamma (Some A) ts).
Proof.
  intros A L R C H HF.
  pose proof (proj1 (ca_output_occurrence_all A) L R C H ltac:(unfold full in HF; lia)) as Ho.
  destruct (some_node_focus _ _ Ho) as [lc [Gamma [o [ts [E Ho']]]]].
  subst o. exists lc, Gamma, ts. exact E.
Qed.

(** The ordered alignment is exactly an ordinary cut instance modulo
    the calculus's existing displays, whenever the left sequent is full. *)
Theorem cut_alignment_recover : forall A L R C,
  cut_alignment A L R C -> full L ->
  exists c Gamma o ts,
    display L (cut_left A c Gamma ts) /\
    display R (fill c (Node (A :: Gamma) o ts)) /\
    C = fill c (Node Gamma o ts).
Proof.
  intros A L R C H HF.
  destruct (ca_output_focus A L R C H HF) as [lc [Gamma [ls EL]]]. subst L.
  destruct (ca_focus_left A lc (Node Gamma (Some A) ls) R C H)
    as [rc [cc [r [c [ER [EC [Hctx Hfocus]]]]]]].
  inversion Hfocus as [Gamma0 Delta Xi o p ls0 rs cs Hi Hchildren]; subst.
  unfold full in HF. rewrite outputs_fill in HF. cbn [outputs output_weight] in HF.
  assert (Hfree : free_context lc) by (unfold free_context, output_free; lia).
  assert (Hls : fold_right (fun t n => outputs t + n) 0 ls = 0) by lia.
  destruct (ca_list_free A ls rs cs Hchildren Hls) as [Hleft Hright].
  destruct Hi as [Hi [[E _] |[_ Hi']]]; [discriminate |].
  exists cc, Xi, p, cs. split.
  - unfold cut_left. eapply display_trans.
    + exact (proj1 (ca_context_free A lc rc cc Hctx Hfree (Node Gamma (Some A) ls))).
    + apply display_inside. eapply display_trans; [apply display_inputs; exact Hi |].
      now apply ca_node_childwise.
  - split; [|reflexivity]. eapply display_trans.
    + exact (proj2 (ca_context_free A lc rc cc Hctx Hfree (Node Delta p rs))).
    + apply display_inside. eapply display_trans; [apply display_inputs; exact Hi' |].
      now apply ca_node_childwise.
Qed.
