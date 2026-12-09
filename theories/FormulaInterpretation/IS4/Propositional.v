From PiazzaIS4 Require Export IS4.FormulaTranslation.HilbertTools.

(** Small proof-producing automation for the intuitionistic propositional
    steps in the interpretation. Modal formulas are treated as atoms. *)
Ltac c_lift_facts :=
  match goal with |- consequence ?G _ =>
    repeat match goal with
    | H : consequence ?D ?A |- _ =>
      first [constr_eq D G; fail 1 |
        let K := fresh "lifted" in
        assert (K : consequence G A) by
          (eapply (consequence_monotone D G A); [intros; now left|exact H]);
        clear H]
    end
  end.

Ltac c_add_fact A p :=
  match goal with |- consequence ?G _ =>
    first [match goal with H : consequence G A |- _ => idtac end |
      let H := fresh "fact" in assert (H : consequence G A) by p]
  end.

Ltac c_saturate :=
  repeat first
  [ match goal with H : consequence ?G (And ?A ?B) |- _ =>
      c_add_fact A ltac:(exact (c_and_left G A B H));
      c_add_fact B ltac:(exact (c_and_right G A B H)); clear H
    end
  | match goal with
    | H : consequence ?G (Imp ?A ?B), K : consequence ?G ?A |- _ =>
      first [match goal with L : consequence G B |- _ => fail 2 end |
        let L := fresh "fact" in
        pose proof (c_mp G A B H K) as L]
    end ].

Ltac c_introduce :=
  apply consequence_deduction; c_lift_facts;
  match goal with |- consequence ?G _ =>
    lazymatch G with (fun X => _ \/ X = ?A) =>
      c_add_fact A ltac:(apply c_assume; now right)
    end
  end.

Ltac c_search n :=
  c_saturate;
  first [assumption | apply c_top | apply c_assume; intuition congruence |
    match goal with H : consequence ?G Bot |- consequence ?G ?A =>
      exact (c_ex_falso G A H)
    end |
    lazymatch n with S ?k =>
      first [
        match goal with |- consequence _ (And _ _) =>
          apply c_and_intro; c_search k
        end |
        match goal with |- consequence _ (Imp _ _) =>
          c_introduce; c_search k
        end |
        match goal with H : consequence ?G (Or ?A ?B) |- consequence ?G ?C =>
          eapply (c_or_elim G A B C H); clear H; c_lift_facts;
          [c_add_fact A ltac:(apply c_assume; now right)|
           c_add_fact B ltac:(apply c_assume; now right)]; c_search k
        end |
        match goal with |- consequence _ (Or _ _) =>
          first [apply c_or_left; c_search k|apply c_or_right; c_search k]
        end |
        match goal with H : consequence ?G (Imp ?A ?B) |- consequence ?G ?C =>
          let K := fresh "antecedent" in
          assert (K : consequence G A) by (clear H; c_search k);
          let L := fresh "fact" in pose proof (c_mp G A B H K) as L;
          clear H; c_search k
        end]
    end].

Ltac hpropositional :=
  apply himpl_intro;
  match goal with |- consequence ?G _ =>
    lazymatch G with (fun X => X = ?A) =>
      c_add_fact A ltac:(apply c_assume; reflexivity)
    end
  end; c_search 12.

Lemma himpl_uncurry : forall A B C,
  himpl (Imp A (Imp B C)) (Imp (And A B) C).
Proof. intros. hpropositional. Qed.

Lemma hequiv_and_or_distribute : forall A B C,
  hequiv (And A (Or B C)) (Or (And A B) (And A C)).
Proof. intros. split; hpropositional. Qed.
