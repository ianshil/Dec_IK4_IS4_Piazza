From Stdlib Require Import Lists.List Bool.Bool.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Calculus IS4.Nested.Subformula IS4.Embedding.Embedding IS4.Decidability.FiniteBases IS4.Kruskal.Kruskal
  IS4.Decidability.CertifiedIteration IS4.Decidability.BasisTermination IS4.Decidability.SaturationStep.
Import ListNotations.

Definition saturation_valid (Phi : list formula) (K : list tree) : Prop :=
  Forall (fun C => full C /\ tree_within Phi C) K.

Lemma basis_includedb_failure : forall K L,
  basis_includedb L K = false ->
  exists C, In C L /\ ~ basis_covers K C.
Proof.
  intros K L. induction L as [|C L IH]; intro H; [discriminate|].
  cbn [basis_includedb forallb] in H.
  destruct (basis_coversb K C) eqn:HC; cbn in H.
  - destruct (IH H) as [D [HD Hnot]]. exists D. split; [now right|exact Hnot].
  - exists C. split; [now left|]. now apply basis_coversb_false.
Qed.

Lemma saturation_step_valid : forall Phi K,
  saturation_valid Phi K -> saturation_valid Phi (saturation_step Phi K).
Proof. intros Phi K H. now apply saturation_step_full_within. Qed.

(** Every unsuccessful test supplies a genuinely new full sequent in the
    finite vocabulary, so it strictly grows the represented upward set. *)
Theorem saturation_progress : forall Phi K,
  saturation_valid Phi K -> saturation_stableb Phi K = false ->
  basis_growth Phi (saturation_step Phi K) K.
Proof.
  intros Phi K HK HS. split; [apply saturation_step_inflationary|].
  destruct (basis_includedb_failure K (saturation_step Phi K) HS) as [C [HC Hnot]].
  pose proof (saturation_step_valid Phi K HK) as HV.
  apply (proj1 (Forall_forall _ _) HV) in HC as HCvalid.
  destruct HCvalid as [HF HW]. exists C. split.
  - split; assumption.
  - split; [now apply basis_covers_member|exact Hnot].
Qed.

Definition saturation_run Phi :=
  iteration_run (saturation_step Phi) (saturation_stableb Phi).

(** Total, proof-certified iteration. The accessibility proof is erased
    on extraction; the resulting program repeats the decidable step. *)
Definition saturate_from (Phi : list formula) (K : list tree)
    (HK : saturation_valid Phi K) : {L : list tree | saturation_run Phi K L} :=
  certified_iteration (saturation_step Phi) (saturation_stableb Phi)
    (basis_growth Phi) (saturation_valid Phi)
    (saturation_step_valid Phi) (saturation_progress Phi)
    (basis_growth_well_founded Phi) K HK.

Definition initial_saturation (Phi : list formula)
    : {K : list tree | saturation_run Phi [] K} :=
  saturate_from Phi [] (Forall_nil _).

Definition saturated_basis (Phi : list formula) : list tree :=
  proj1_sig (initial_saturation Phi).

Theorem saturated_basis_run : forall Phi,
  saturation_run Phi [] (saturated_basis Phi).
Proof. intro Phi. exact (proj2_sig (initial_saturation Phi)). Qed.

Theorem saturation_run_stable : forall Phi K L,
  saturation_run Phi K L -> saturation_stableb Phi L = true.
Proof. intros Phi K L H. now apply iteration_run_stable in H. Qed.

Theorem saturation_run_valid : forall Phi K L,
  saturation_valid Phi K -> saturation_run Phi K L -> saturation_valid Phi L.
Proof.
  intros Phi K L HK HR. eapply iteration_run_preserves; [|exact HR|exact HK].
  apply saturation_step_valid.
Qed.

Theorem saturation_run_provable : forall Phi K L,
  Forall provable K -> saturation_run Phi K L -> Forall provable L.
Proof.
  intros Phi K L HK HR. eapply iteration_run_preserves; [|exact HR|exact HK].
  apply saturation_step_provable.
Qed.

Theorem saturation_run_included : forall Phi K L,
  saturation_run Phi K L -> basis_included K L.
Proof.
  intros Phi K L HR. induction HR; intros C HC; [exact HC|].
  apply IHHR. now apply saturation_step_inflationary.
Qed.

Theorem saturated_basis_valid : forall Phi, saturation_valid Phi (saturated_basis Phi).
Proof.
  intro Phi. eapply saturation_run_valid; [constructor|apply saturated_basis_run].
Qed.

Theorem saturated_basis_stable : forall Phi,
  saturation_stableb Phi (saturated_basis Phi) = true.
Proof. intro Phi. eapply saturation_run_stable. apply saturated_basis_run. Qed.

Theorem saturated_basis_provable : forall Phi,
  Forall provable (saturated_basis Phi).
Proof.
  intro Phi. eapply saturation_run_provable; [constructor|apply saturated_basis_run].
Qed.

Theorem saturated_basis_antichain : forall Phi,
  basis_antichain (saturated_basis Phi).
Proof.
  intro Phi. eapply (@iteration_run_preserves (list tree)
    (saturation_step Phi) (saturation_stableb Phi) basis_antichain).
  - intros K _. apply saturation_step_antichain.
  - apply saturated_basis_run.
  - constructor.
Qed.

Theorem saturated_basis_nodup : forall Phi, NoDup (saturated_basis Phi).
Proof.
  intro Phi. apply basis_antichain_nodup; [|apply saturated_basis_antichain].
  eapply Forall_impl; [|apply saturated_basis_valid]. intros C [HF _]. exact HF.
Qed.

(** Optional bounded evaluation is separate from the total procedure. A
    timeout is [None], never a negative provability answer. *)
Definition saturate_fuel Phi fuel K : option (list tree) :=
  iteration_fuel (saturation_step Phi) (saturation_stableb Phi) fuel K.

Theorem saturate_fuel_sound : forall Phi fuel K L,
  saturate_fuel Phi fuel K = Some L -> saturation_run Phi K L.
Proof. intros. now apply iteration_fuel_sound in H. Qed.

Theorem saturation_eventually_finishes : forall Phi K,
  saturation_valid Phi K -> exists fuel L, saturate_fuel Phi fuel K = Some L.
Proof.
  intros Phi K HK. destruct (saturate_from Phi K HK) as [L HL].
  apply iteration_fuel_complete in HL as [fuel HF]. now exists fuel, L.
Qed.

Theorem saturate_fuel_agrees : forall Phi fuel L,
  saturate_fuel Phi fuel [] = Some L -> L = saturated_basis Phi.
Proof.
  intros Phi fuel L H.
  eapply (@iteration_run_deterministic (list tree)
    (saturation_step Phi) (saturation_stableb Phi) [] L).
  - exact (saturate_fuel_sound Phi fuel [] L H).
  - apply saturated_basis_run.
Qed.

Corollary saturated_basis_reachable : forall Phi,
  exists fuel, saturate_fuel Phi fuel [] = Some (saturated_basis Phi).
Proof. intro Phi. apply iteration_fuel_complete, saturated_basis_run. Qed.

Print Assumptions saturate_from.
Print Assumptions saturated_basis_stable.
Print Assumptions saturation_eventually_finishes.
