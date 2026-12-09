From Stdlib Require Import Lists.List Bool.Bool Sorting.Sorted Lia.
From PiazzaIS4 Require Import Foundations.Syntax.
From PiazzaIS4 Require Import IS4.Nested.NestedSequents IS4.Nested.Subformula IS4.Embedding.Embedding IS4.Embedding.EmbeddingDecision IS4.Embedding.EmbeddingComposition.
Import ListNotations.

Definition sequent_embeddingb (S T : tree) : bool :=
  if sequent_embedding_dec S T then true else false.

Lemma sequent_embeddingb_spec : forall S T,
  sequent_embeddingb S T = true <-> sequent_embedding S T.
Proof.
  intros S T. unfold sequent_embeddingb.
  destruct (sequent_embedding_dec S T); intuition discriminate.
Qed.

Lemma sequent_embeddingb_false : forall S T,
  sequent_embeddingb S T = false <-> ~ sequent_embedding S T.
Proof.
  intros S T. unfold sequent_embeddingb.
  destruct (sequent_embedding_dec S T); intuition discriminate.
Qed.

(** A finite basis denotes the upward closure of its generators. *)
Definition basis_covers (K : list tree) (C : tree) : Prop :=
  exists B, In B K /\ sequent_embedding B C.

Definition basis_coversb (K : list tree) (C : tree) : bool :=
  existsb (fun B => sequent_embeddingb B C) K.

Theorem basis_coversb_spec : forall K C,
  basis_coversb K C = true <-> basis_covers K C.
Proof.
  intros K C. unfold basis_coversb, basis_covers. rewrite existsb_exists.
  split; intros [B [HB HE]]; exists B; split; [exact HB| |exact HB|];
    now apply sequent_embeddingb_spec.
Qed.

Lemma basis_coversb_false : forall K C,
  basis_coversb K C = false <-> ~ basis_covers K C.
Proof.
  intros K C. rewrite <- basis_coversb_spec.
  destruct (basis_coversb K C); intuition discriminate.
Qed.

Definition basis_covers_dec (K : list tree) (C : tree) :
  {basis_covers K C}+{~basis_covers K C}.
Proof.
  destruct (basis_coversb K C) eqn:H.
  - left. now apply basis_coversb_spec.
  - right. now apply basis_coversb_false.
Defined.

Lemma basis_covers_nil : forall C, ~ basis_covers [] C.
Proof. intros C [B [H _]]. exact H. Qed.

Lemma basis_covers_cons : forall B K C,
  basis_covers (B::K) C <-> sequent_embedding B C \/ basis_covers K C.
Proof.
  intros B K C. split.
  - intros [D [[<-|HD] HE]]; [now left|right; exists D; auto].
  - intros [HE|[D [HD HE]]]; [exists B|exists D]; simpl; auto.
Qed.

Lemma basis_covers_full : forall K C, basis_covers K C -> full C.
Proof. intros K C [B [_ [_ [H _]]]]. exact H. Qed.

Lemma basis_covers_member : forall K C,
  full C -> In C K -> basis_covers K C.
Proof. intros K C HF HC. exists C. auto using sequent_embedding_refl. Qed.

Lemma basis_covers_incl : forall K L C,
  incl K L -> basis_covers K C -> basis_covers L C.
Proof. intros K L C HI [B [HB HE]]. exists B. auto. Qed.

Lemma basis_covers_upward : forall K C D,
  basis_covers K C -> sequent_embedding C D -> basis_covers K D.
Proof.
  intros K C D [B [HB HE]] HCD. exists B. split; [exact HB|].
  eapply sequent_embedding_trans; eassumption.
Qed.

Lemma basis_covers_trans : forall K L C,
  (forall B, In B K -> basis_covers L B) ->
  basis_covers K C -> basis_covers L C.
Proof.
  intros K L C H [B [HB HE]]. eapply basis_covers_upward; [apply H; exact HB|exact HE].
Qed.

(** Inserting an already covered generator changes nothing. Otherwise it
    removes the old generators covered by the new one. *)
Definition insert_basis (C : tree) (K : list tree) : list tree :=
  if basis_coversb K C then K
  else C :: filter (fun B => negb (sequent_embeddingb C B)) K.

Fixpoint minimize_basis (K : list tree) : list tree :=
  match K with
  | [] => []
  | C :: rest => insert_basis C (minimize_basis rest)
  end.

Lemma insert_basis_incl : forall C K, incl (insert_basis C K) (C :: K).
Proof.
  intros C K B HB. unfold insert_basis in HB. destruct (basis_coversb K C).
  - now right.
  - destruct HB as [<-|HB]; [now left|right]. now apply filter_In in HB.
Qed.

Theorem insert_basis_covers : forall C K D,
  basis_covers (insert_basis C K) D <-> basis_covers (C :: K) D.
Proof.
  intros C K D. unfold insert_basis.
  destruct (basis_coversb K C) eqn:HC.
  - apply basis_coversb_spec in HC. rewrite basis_covers_cons. split.
    + now right.
    + intros [HE|HD]; [eapply basis_covers_upward; eassumption|exact HD].
  - rewrite !basis_covers_cons. split.
    + intros [HE|[B [HB HE]]]; [now left|right; exists B; split; auto].
      now apply filter_In in HB.
    + intros [HE|[B [HB HE]]]; [now left|].
      destruct (sequent_embeddingb C B) eqn:HCB.
      * left. apply sequent_embeddingb_spec in HCB.
        eapply sequent_embedding_trans; eassumption.
      * right. exists B. split; [apply filter_In; split; [exact HB|now rewrite HCB]|exact HE].
Qed.

Theorem minimize_basis_incl : forall K, incl (minimize_basis K) K.
Proof.
  induction K as [|C K IH]; intros B HB; [exact HB|].
  apply insert_basis_incl in HB. destruct HB as [<-|HB]; [now left|right]. now apply IH.
Qed.

Theorem minimize_basis_Forall : forall (P : tree -> Prop) K,
  Forall P K -> Forall P (minimize_basis K).
Proof.
  intros P K H. apply Forall_forall. intros B HB.
  apply (proj1 (Forall_forall _ _) H). now apply minimize_basis_incl in HB.
Qed.

Corollary minimize_basis_full : forall K,
  Forall full K -> Forall full (minimize_basis K).
Proof. intros. now apply minimize_basis_Forall. Qed.

Corollary minimize_basis_within : forall Phi K,
  Forall (tree_within Phi) K -> Forall (tree_within Phi) (minimize_basis K).
Proof. intros. now apply minimize_basis_Forall. Qed.

Theorem minimize_basis_covers : forall K C,
  basis_covers (minimize_basis K) C <-> basis_covers K C.
Proof.
  induction K as [|B K IH]; intro C; [reflexivity|].
  cbn [minimize_basis]. rewrite insert_basis_covers, !basis_covers_cons, IH.
  reflexivity.
Qed.

Definition basis_incomparable (A B : tree) : Prop :=
  ~sequent_embedding A B /\ ~sequent_embedding B A.
Definition basis_antichain (K : list tree) : Prop :=
  StronglySorted basis_incomparable K.

Lemma basis_antichain_filter : forall test K,
  basis_antichain K -> basis_antichain (filter test K).
Proof.
  intros test K H. induction H as [|a K HK IH Hhead]; cbn; [constructor|].
  destruct (test a); [|exact IH]. constructor; [exact IH|].
  apply Forall_forall. intros B HB. apply (proj1 (Forall_forall _ _) Hhead).
  now apply filter_In in HB.
Qed.

Lemma insert_basis_antichain : forall C K,
  basis_antichain K -> basis_antichain (insert_basis C K).
Proof.
  intros C K HK. unfold insert_basis. destruct (basis_coversb K C) eqn:HC; [exact HK|].
  constructor; [now apply basis_antichain_filter|].
  apply Forall_forall. intros B HB. apply filter_In in HB as [HB Hnot]. split.
  - apply negb_true_iff in Hnot. now apply sequent_embeddingb_false in Hnot.
  - intros HE. apply basis_coversb_false in HC. apply HC. exists B. auto.
Qed.

Theorem minimize_basis_antichain : forall K, basis_antichain (minimize_basis K).
Proof. induction K; cbn; [constructor|now apply insert_basis_antichain]. Qed.

Lemma basis_antichain_nodup : forall K,
  Forall full K -> basis_antichain K -> NoDup K.
Proof.
  intros K HF HA. revert HF. induction HA as [|a K HK IH Hhead]; intro HF; [constructor|].
  apply Forall_cons_iff in HF. destruct HF as [Hfull Htail]. constructor.
  - intros Hin. apply (proj1 (Forall_forall _ _) Hhead) in Hin.
    exact (proj1 Hin (sequent_embedding_refl a Hfull)).
  - now apply IH.
Qed.

Corollary minimize_basis_nodup : forall K,
  Forall full K -> NoDup (minimize_basis K).
Proof.
  intros K HF. apply basis_antichain_nodup;
    auto using minimize_basis_full, minimize_basis_antichain.
Qed.

Lemma insert_basis_length : forall C K, length (insert_basis C K) <= S (length K).
Proof.
  intros C K. unfold insert_basis. destruct (basis_coversb K C); cbn; [lia|].
  apply le_n_S, filter_length_le.
Qed.

Corollary minimize_basis_length : forall K, length (minimize_basis K) <= length K.
Proof.
  induction K as [|C K IH]; cbn; [lia|].
  pose proof (insert_basis_length C (minimize_basis K)). lia.
Qed.

(** Inclusion of represented upward closures reduces to finitely many
    coverage tests. Fullness is needed only to use each generator as its
    own covered sequent in the converse direction. *)
Definition basis_included (K L : list tree) : Prop :=
  forall C, basis_covers K C -> basis_covers L C.

Definition basis_includedb (K L : list tree) : bool :=
  forallb (basis_coversb L) K.

Lemma basis_includedb_members : forall K L,
  basis_includedb K L = true <-> Forall (basis_covers L) K.
Proof.
  intros K L. unfold basis_includedb. rewrite forallb_forall, Forall_forall.
  split; intros H B HB; apply basis_coversb_spec; now apply H.
Qed.

Theorem basis_includedb_spec : forall K L,
  Forall full K ->
  (basis_includedb K L = true <-> basis_included K L).
Proof.
  intros K L HK. rewrite basis_includedb_members. split.
  - intros H C HC. eapply basis_covers_trans; [|exact HC].
    exact (proj1 (Forall_forall _ _) H).
  - intros H. apply Forall_forall. intros B HB.
    apply H, basis_covers_member; [|exact HB].
    exact (proj1 (Forall_forall _ _) HK B HB).
Qed.

Definition basis_equivalent (K L : list tree) : Prop :=
  forall C, basis_covers K C <-> basis_covers L C.

Definition basis_equivalentb (K L : list tree) : bool :=
  basis_includedb K L && basis_includedb L K.

Theorem basis_equivalentb_spec : forall K L,
  Forall full K -> Forall full L ->
  (basis_equivalentb K L = true <-> basis_equivalent K L).
Proof.
  intros K L HK HL. unfold basis_equivalentb.
  rewrite andb_true_iff, (basis_includedb_spec K L HK), (basis_includedb_spec L K HL).
  unfold basis_equivalent, basis_included. split.
  - intros [HKL HLK] C. split; [apply HKL|apply HLK].
  - intro H. split; intros C HC.
    + exact (proj1 (H C) HC).
    + exact (proj2 (H C) HC).
Qed.

Corollary minimize_basis_equivalentb : forall K,
  Forall full K -> basis_equivalentb (minimize_basis K) K = true.
Proof.
  intros K HK. apply basis_equivalentb_spec; auto using minimize_basis_full.
  intro C. apply minimize_basis_covers.
Qed.

Theorem minimize_basis_coversb : forall K C,
  basis_coversb (minimize_basis K) C = basis_coversb K C.
Proof.
  intros K C. destruct (basis_coversb (minimize_basis K) C) eqn:HM,
    (basis_coversb K C) eqn:HK; auto.
  - apply basis_coversb_spec in HM. apply basis_coversb_false in HK.
    exfalso. exact (HK (proj1 (minimize_basis_covers K C) HM)).
  - apply basis_coversb_spec in HK. apply basis_coversb_false in HM.
    exfalso. exact (HM (proj2 (minimize_basis_covers K C) HK)).
Qed.
