From Stdlib Require Import Bool.Bool Arith.PeanoNat.

(** A deterministic iteration trace records each failed stopping test and
    the final successful test. It contains no externally supplied cutoff. *)
Inductive iteration_run {X : Type} (next : X -> X) (stop : X -> bool)
    : X -> X -> Prop :=
| iteration_done : forall x, stop x = true -> iteration_run next stop x x
| iteration_more : forall x y,
    stop x = false -> iteration_run next stop (next x) y ->
    iteration_run next stop x y.

Arguments iteration_done {X next stop} x _.
Arguments iteration_more {X next stop} x y _ _.

Section CertifiedIteration.
  Context {X : Type}.
  Variables (next : X -> X) (stop : X -> bool) (R : X -> X -> Prop)
    (P : X -> Prop).
  Hypothesis preserve : forall x, P x -> P (next x).
  Hypothesis progress : forall x, P x -> stop x = false -> R (next x) x.

  (** Accessibility has a single constructor and permits this elimination
      into Type even when its proof originates from a Prop-valued WQO. *)
  Fixpoint iterate_accessible (x : X) (HP : P x) (HA : Acc R x) {struct HA}
      : {y : X | iteration_run next stop x y}.
  Proof.
    destruct HA as [advance]. destruct (stop x) eqn:HS.
    - exists x. now apply iteration_done.
    - destruct (iterate_accessible (next x) (preserve x HP)
        (advance (next x) (progress x HP HS))) as [y HY].
      exists y. now apply (iteration_more x y).
  Defined.

  Definition certified_iteration (wf : well_founded R) (x : X) (HP : P x)
      : {y : X | iteration_run next stop x y} :=
    iterate_accessible x HP (wf x).
End CertifiedIteration.

Theorem iteration_run_stable : forall X next stop x y,
  @iteration_run X next stop x y -> stop y = true.
Proof. intros X next stop x y H. induction H; assumption. Qed.

Theorem iteration_run_preserves : forall X next stop (Q : X -> Prop),
  (forall x, Q x -> Q (next x)) -> forall x y,
  iteration_run next stop x y -> Q x -> Q y.
Proof.
  intros X next stop Q HQ x y H. induction H; intro HX; auto.
Qed.

Theorem iteration_run_deterministic : forall X next stop x y,
  @iteration_run X next stop x y -> forall z,
  iteration_run next stop x z -> y = z.
Proof.
  intros X next stop x y H. induction H; intros z Hz; inversion Hz; subst;
    try congruence. now apply IHiteration_run.
Qed.

(** This evaluator is useful inside Rocq without reducing accessibility
    proofs. Its eventual success follows from the certified iteration. *)
Fixpoint iteration_fuel {X : Type} (next : X -> X) (stop : X -> bool)
    (fuel : nat) (x : X) : option X :=
  if stop x then Some x else
    match fuel with
    | 0 => None
    | S smaller => iteration_fuel next stop smaller (next x)
    end.

Theorem iteration_fuel_sound : forall X next stop fuel x y,
  @iteration_fuel X next stop fuel x = Some y -> iteration_run next stop x y.
Proof.
  intros X next stop fuel. induction fuel; intros x y H;
    cbn [iteration_fuel] in H; destruct (stop x) eqn:HS.
  - inversion H; subst. now apply iteration_done.
  - discriminate.
  - inversion H; subst. now apply iteration_done.
  - apply (iteration_more x y HS). now apply IHfuel.
Qed.

Theorem iteration_fuel_complete : forall X next stop x y,
  @iteration_run X next stop x y ->
  exists fuel, iteration_fuel next stop fuel x = Some y.
Proof.
  intros X next stop x y H. induction H as [x HS|x y HS H [fuel HF]].
  - exists 0. cbn. now rewrite HS.
  - exists (S fuel). cbn. now rewrite HS.
Qed.

Print Assumptions certified_iteration.
Print Assumptions iteration_fuel_complete.
