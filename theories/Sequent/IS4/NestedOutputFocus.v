From Stdlib Require Import Lists.List Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents.
Import ListNotations.

Lemma outputs_list_unique_split : forall before s after before' t after',
  before ++ s :: after = before' ++ t :: after' ->
  0 < outputs s -> 0 < outputs t ->
  fold_right (fun v n => outputs v + n) 0 (before ++ s :: after) <= 1 ->
  before = before' /\ s = t /\ after = after'.
Proof.
  induction before as [|b before IH]; intros s after before' t after' E Hs Ht HF;
    destruct before' as [|b' before']; cbn [app] in E.
  - inversion E; auto.
  - inversion E; subst b' after. cbn [app fold_right] in HF.
    rewrite fold_right_app in HF. cbn [fold_right] in HF.
    rewrite fold_plus in HF. lia.
  - inversion E; subst t after'. cbn [app fold_right] in HF.
    rewrite fold_right_app in HF. cbn [fold_right] in HF.
    rewrite fold_plus in HF. lia.
  - inversion E; subst b'. cbn [app fold_right] in HF.
    destruct (IH s after before' t after' H1 Hs Ht ltac:(lia)) as [-> [-> ->]].
    auto.
Qed.

(** The one-output restriction identifies its zipper occurrence uniquely,
    even when unrelated sibling trees happen to be identical. *)
Theorem full_output_focus_unique : forall c d Gamma Delta A B ts us,
  full (fill c (Node Gamma (Some A) ts)) ->
  fill c (Node Gamma (Some A) ts) = fill d (Node Delta (Some B) us) ->
  c = d /\ Gamma = Delta /\ A = B /\ ts = us.
Proof.
  induction c as [|G o before c IH after];
    intros d Gamma Delta A B ts us HF E;
    destruct d as [|D p before' d after']; cbn [fill] in E.
  - inversion E; auto.
  - inversion E; subst D p ts.
    unfold full in HF. cbn [fill outputs output_weight] in HF.
    rewrite fold_right_app in HF. cbn [fold_right] in HF.
    rewrite fold_plus in HF.
    pose proof (outputs_fill d (Node Delta (Some B) us)) as Hout.
    cbn [outputs output_weight] in Hout. lia.
  - inversion E; subst G o us.
    unfold full in HF. cbn [fill outputs output_weight] in HF.
    rewrite fold_right_app in HF. cbn [fold_right] in HF.
    rewrite fold_plus in HF.
    pose proof (outputs_fill c (Node Gamma (Some A) ts)) as Hout.
    cbn [outputs output_weight] in Hout. lia.
  - inversion E; subst D p.
    assert (Hs : 0 < outputs (fill c (Node Gamma (Some A) ts))).
    { rewrite outputs_fill. cbn [outputs output_weight]. lia. }
    assert (Ht : 0 < outputs (fill d (Node Delta (Some B) us))).
    { rewrite outputs_fill. cbn [outputs output_weight]. lia. }
    assert (Hlist : fold_right (fun v n => outputs v + n) 0
      (before ++ fill c (Node Gamma (Some A) ts) :: after) <= 1).
    { unfold full in HF. cbn [fill outputs] in HF. lia. }
    assert (Echildren : before ++ fill c (Node Gamma (Some A) ts) :: after =
      before' ++ fill d (Node Delta (Some B) us) :: after') by congruence.
    destruct (outputs_list_unique_split before _ after before' _ after'
      Echildren Hs Ht Hlist) as [Eb [Et Ea]]. subst before' after'.
    assert (Hfull : full (fill c (Node Gamma (Some A) ts))).
    { unfold full. rewrite fold_right_app in Hlist. cbn [fold_right] in Hlist.
      rewrite fold_plus in Hlist. lia. }
    destruct (IH d Gamma Delta A B ts us Hfull Et) as [-> [-> [-> ->]]].
    auto.
Qed.
