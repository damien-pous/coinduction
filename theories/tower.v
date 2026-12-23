(** * Abstract theory of coinduction via the final chain and tower induction *)

From PartialOrders Require Import lattice.
From Coinduction Require Import lattice.

Set Implicit Arguments.

(* TODO: is there a way to turn [elem] into a coercion? *)
(** notation protected in a module so that the library stays compatible with [Program],
    where "`" is declared at level 10
 *)
Module Import CoindNotations.
Notation "` R" := (Chain'_elem R) (at level 2, R at level 1, format "` R").
Abbreviation Chain := Chain'.   
End CoindNotations.

Section s.

 Context {X: chain_gfpPO.type}.
 Variable b: X-mon->X.
 Abbreviation Chain := (Chain b).
 Abbreviation gfp := (gfp b).
 Implicit Type x: Chain.
 
 Corollary gfp_prop (P: X -> Prop): (forall x, P `x) -> P gfp.
 Proof. exact. Qed.
 
 (** tower induction principle (just a rephrasing of induction on the Chain predicate)
     we do not use [tower'] from PartialOrders because we do not need to restrict to the chain *)
 Proposition tower (P: X -> Prop):
   inf_closed P ->
   (forall x, P `x -> P (b `x)) ->
   (forall x, P `x).
 Proof.
   intros Hinf Hb [x Cx]; cbn.
   induction Cx as [x Cx IH|Q QC QP x Qx].
   - exact: (Hb (chn' Cx)).
   - apply: Hinf. exact/QP. exact/Qx.
 Qed.

 (** elements of the chain are closed under [b] *)
 Lemma b_chain: forall x, b `x <= `x.
 Proof. exact: chain_prefixpoint. Qed.
 
 (** [gfp] is below all elements of the chain (by definition) *)
 Lemma gfp_chain x: gfp <= `x.
 Proof. exact: gfp_leq_chain. Qed.

 (** an instance of [gfp_chain] which is useful in some concrete use cases *)
 Lemma gfp_bchain x: gfp <= b `x.
 Proof. exact/gfp_chain. Qed.

 Lemma pfp_gfp: b gfp <= gfp.
 Proof. by rewrite gfp_fixpoint. Qed.
 
 (** [gfp] is indeed a fixpoint  *)
 #[deprecated(note="use gfp_fixpoint from PartialOrders")]
 Definition gfp_fp := @gfp_fixpoint.

 (** and indeed the largest (post)-fixpoint *)
 #[deprecated(note="use gfp_ind from PartialOrders")]
 Definition leq_gfp := @gfp_ind.
 
 (** relativised tower induction *)
 Proposition ptower (Q P: X -> Prop):
   Proper (leq ==> leq) Q ->
   inf_closed P ->
   (forall x, Q `x -> P `x -> P (b `x)) ->
   (forall x, Q `x -> P `x).
 Proof.
   move=>Qleq Pinf Pb. apply: (tower (P:=fun x: X => Q x -> P x)). 
   - exact: inf_closed_impl.
   - move=>x I H. cut (Q `x); auto. by rewrite -b_chain. 
 Qed.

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
 Context {X: CompleteLattice.type} {i b s: mon X} {I: Involution i} {H: Symmetrical i b s}.

 (** thus fixes all elements in the chain *)
 Lemma invol_chain (x: Chain b): i `x ≡ `x.
 Proof. exact/invol_fixed/compat_chain/invol_compat. Qed.

 (** whence a simpler definition of [b] on the chain *)
 Lemma symmetrical_chain {x: Chain b}: b `x ≡ cap (s `x) (i (s `x)).
 Proof.
   rewrite (symmetrical _) mcap.
   apply:cap_eqv=>//=. by rewrite invol_chain.
 Qed.

End symmetry.
