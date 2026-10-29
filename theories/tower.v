(** * Abstract theory of coinduction via the final chain and tower induction *)

From PartialOrders Require Import lattice.
From Coinduction Require Import lattice.

Set Implicit Arguments.

Section s.

 Context {X: PO.type}.
  
 (* (** inf-closed predicates *) *)
 (* Definition inf_closed (P: X -> Prop) := forall T, T <= P -> P (inf T). *)

 Lemma inf_closed_cap (P Q: X -> Prop): inf_closed P -> inf_closed Q -> inf_closed (cap P Q).
 Proof.
   move=>HP HQ T /cap_spec[TP TQ].
   split=>/=. exact/(HP T). exact/(HQ T).
 Qed.
 Lemma inf_closed_all A (P: A -> X -> Prop): (forall a, inf_closed (P a)) -> inf_closed (fun x => forall a, P a x).
 Proof.
   move=>HP T TP x Tx a. apply/(HP a T)=>//. by rewrite TP=>y Hy. 
 Qed.
 Lemma inf_closed_impl (P Q: X -> Prop): Proper (leq ==> leq) P -> inf_closed Q -> inf_closed (fun x => P x -> Q x).
 Abort.                         (* already in PartialOrders *)
 Lemma inf_closed_leq (f: X-mon->X): inf_closed (fun x => f x <= x).
 Abort.                         (* already in PartialOrders *)

End s.


(* TODO: is there a way to turn [elem] into a coercion? *)
(** notation protected in a module so that the library stays compatible with [Program],
    where "`" is declared at level 10
 *)
Definition Celem {X: PO.type} {b: mon X} (x: Chain' b): X := sval x.
Module Import CoindNotations.
Notation "` R" := (Celem R) (at level 2, R at level 1, format "` R").
Abbreviation Chain := Chain'.   
End CoindNotations.

Section s.

 Context {X: chain_gfpPO.type}.
 Variable b: X-mon->X.
 Abbreviation Chain := (Chain b).
 Abbreviation gfp := (gfp b).
 Implicit Type x: Chain.

 (** the gfp belongs to the chain *)
 Lemma Chain_gfp: C' b gfp.
 Admitted.
 
 Corollary gfp_prop (P: X -> Prop): (forall x, P `x) -> P gfp.
 Proof. move=>H. exact: (H (exist _ _ Chain_gfp)). Qed.
 
 (** tower induction principle (just a rephrasing of induction on the Chain predicate *)
 Proposition tower (P: X -> Prop):
   inf_closed P ->
   (forall x, P `x -> P (b `x)) ->
   (forall x, P `x).
 Proof.
   intros Hinf Hb [x Cx]; cbn.
   induction Cx as [x Cx IH|Q QC QP x Qx].
   - exact/(Hb (exist _ _ Cx)).
   - apply: Hinf. exact/QP. exact/Qx.
 Qed.

 (** elements of the chain are closed under [b] *)
 Lemma b_chain: forall x, b `x <= `x.
 Proof. exact: chain_prefixpoint. Qed.
 
 (** [gfp] is below all elements of the chain (by definition) *)
 Lemma gfp_chain x: gfp <= `x.
   (* Proof. apply: geq_inf. x, x. Qed. *)
 Admitted.

 Lemma pfp_gfp: b gfp <= gfp.
 (* Proof. apply b_chain. Qed. *)
 Admitted.
 
 (** [gfp] is indeed a fixpoint  *)
 Theorem gfp_fp: b gfp ≡ gfp.
 Proof. exact: gfp_fixpoint. Qed.

 (** and indeed the largest (post)-fixpoint *)
 Theorem leq_gfp x: `x <= b `x -> `x <= gfp.
 Proof. exact: gfp_ind. Qed.
 
 (** relativised tower induction *)
 Proposition ptower (Q P: X -> Prop):
   Proper (leq ==> leq) Q ->
   inf_closed P ->
   (forall x, Q `x -> P `x -> P (b `x)) ->
   (forall x, Q `x -> P `x).
 Proof.
   intros Qleq Pinf Pb. apply (tower (P:=fun x: X => Q x -> P x)). 
   - now apply inf_closed_impl.
   - intros x I H. cut (Q `x); auto. now rewrite <-b_chain. 
 Qed.

 Definition compat f := f ° b <= b ° f.
 Lemma compat_chain x: forall f, compat f -> f `x <= `x.
 Proof.
   intros f Hf. revert x. apply (tower (inf_closed_leq _)). 
   intros x fx. setoid_rewrite (Hf `x). now apply b. 
 Qed.

 (** an instance of [gfp_chain] which is useful in some concrete use cases *)
 Lemma gfp_bchain x: gfp <= b `x.
   (* Proof. apply: gfp_chain. Qed. *)
 Proof. by rewrite -gfp_chain gfp_fp. Qed.

End s.

(* TMP/unused
(** if [f<=g] then the final chain of [f] is covered by the final chain of [g] *)
Lemma C_leq {X} {L: CompleteLattice X} (f g: mon X) (fg: f <= g): forall x, C f x -> exists y, C g y /\ x <= y.
Proof.
  induction 1 as [x Cfx [y [Cgy xy]]| F FC _ ].
  - exists (g y); split. now apply Cb. now rewrite xy; apply fg.
  - exists (inf (fun y => C g y /\ exists x, F x /\ x <= y)); split.
    apply Cinf. now intros y [Cgy _].
    apply inf_spec; intros y [Cgy [x [Fx xy]]].
    rewrite <-xy. now apply leq_infx.
Qed.
(** if [f==g] then the final chain of [f] is equivalent to that of [g] *)
Lemma C_weq {X} {L: CompleteLattice X} (f g: mon X) (fg: f == g): forall x, C f x -> exists y, C g y /\ x == y.
Proof.
  induction 1 as [x Cfx [y [Cgy xy]]| F FC IH ].
  - exists (g y); split. now apply Cb. now rewrite xy; apply fg.
  - exists (inf (fun y => C g y /\ exists x, F x /\ x == y)); split.
    apply Cinf. now intros y [Cgy _]. apply antisym. 
    -- apply inf_spec; intros y [Cgy [x [Fx <-]]].
       now apply leq_infx.
    -- apply inf_spec; intros x Fx.
       destruct (IH x Fx) as [y [Cgy xy]].
       rewrite xy. apply leq_infx; split; trivial.
       now exists x.
Qed.
*)

(** * Symmetry arguments *)

Section symmetry.
  
 (** when the function [b] is derived from a function [s] and an involution, we get symmetry arguments *)
 Context {X: CompleteLattice.type} {i b s: mon X} {I: Involution i}.
  
 Class Symmetrical := symmetrical: b ≡ cap s (i ° s ° i).
 Context {H: Symmetrical}.

 (** [i] is compatible  *)
 Lemma invol_compat: i ° b <= b ° i.
 Proof.
   (* TODO: proof was much nicer before (pointfree) *)
   rewrite symmetrical mcap_o cap_spec. split.
   rewrite cap_r !compA. apply: eqv_leq=>x. exact/invol.
   rewrite cap_l=>x. apply i, s. apply: eqv_geq. exact/invol. 
 Qed.

 (** thus fixes all elements in the chain *)
 Lemma invol_chain (x: Chain b): i `x ≡ `x.
 Proof. exact/invol_fixed/compat_chain/invol_compat. Qed.

 (** whence a simpler definition of [b] on the chain *)
 Lemma symmetrical_chain {x: Chain b}: b `x ≡ cap (s `x) (i (s `x)).
 Proof.
   rewrite (symmetrical `x).
 (*   apply:cap_eqv=>//. *)
 (*   cbn. now rewrite invol_chain. *)
 (* Qed. *)
 Admitted.
 
 (** reasoning by symmetry on plain post-fixpoints *)
 Proposition symmetric_pfp x: i x <= x -> x <= s x -> x <= b x.
 Proof.
   intros ix sx. rewrite (symmetrical x).
 (*   apply cap_spec. split. assumption. *)
 (*   cbn. apply switch. rewrite ix at 1. apply switch in ix. now rewrite <-ix.  *)
   (* Qed.  *)
 Admitted.

End symmetry.
Arguments Symmetrical {_}.

(** obvious instance of [Sym_from] (default) *)
#[export] Instance symmetrical_from_def {X: CompleteLattice.type} {i s: mon X}:
  Symmetrical i (cap s (i ° s ° i)) s.
Proof. done. Qed.
