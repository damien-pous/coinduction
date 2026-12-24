(** * complements to PartialOrders.lattice *)
(* (to be moved there, eventually) *)


From PartialOrders Require Import lattice.

Set Implicit Arguments.

Abbreviation mon X := (X -mon-> X).

(** * compatibility *)

Abbreviation compat b f := (f ∘ b <= b ∘ f).

Section compatibility.
    
 Context {X: PO.type} (b f: mon X).

 Lemma compat_chain (Hf: compat b f): forall x: Chain' b, f x <= x.
 Proof.
   suff L: forall x, C' b x -> f x <= x.
   move=>x. apply: L. exact/Celem'.
   move=>?; elim=>[x??|Q _]. rewrite ->(Hf x). by apply b.
   exact: inf_closed_leq. 
 Qed.

End compatibility.


(** * monotone involutions *)

Section involutions.
    
 Context {X: PO.type} {i: mon X}.
  
 Class Involution := invol: i ∘ i ≡ types_id.
 
 Context {I: Involution}.
 
 Lemma invol' x: i (i x) ≡ x.
 Proof. apply: invol. Qed.
 
 Lemma switch x y: i x <= y <-> x <= i y.
 Proof. split; (intro H; apply i in H; now rw invol' in H). Qed.

 Lemma Switch (f g: mon X): i ∘ f <= g <-> f <=[X->X] i ∘ g.
 Proof. split; (intros H x; exact/switch/H). Qed.
 
 Lemma invol_fixed x: i x <= x <-> i x ≡ x.
 Proof.
   split=>H. apply/antisym'=>//. apply switch. exact/eqv_leq. 
 Qed.

 Lemma compat_if_fi (f: mon X): compat i f -> compat f i.
 Proof. move=>H. apply/Switch. by rewrite compA -H -compA invol. Qed.

End involutions.
Arguments Involution {_} _.

(* TODO: should follow from general adjoint theory since [i -| i] *)
Lemma invol_cup {X: joinSemiLattice.type} {i: mon X} {I: Involution i} x y: i (cup x y) ≡ cup (i x) (i y).
Proof. apply: from_above=>z. by rw switch 2!cup_spec 2!switch. Qed.
Lemma invol_sup {X: supCL.type} {i: mon X} {I: Involution i} A (f: A -> X) P: i (isup P f) ≡ isup P (fun x => i (f x)).
Proof. apply: from_above=>z. rw switch 2!isup_spec. by setoid_rewrite switch. Qed.
Lemma invol_cap {X: meetSemiLattice.type} {i: mon X} {I: Involution i} x y: i (cap x y) ≡ cap (i x) (i y).
Proof. apply: from_below=>z. by rw -switch 2!cap_spec -2!switch. Qed.


(** converse function (an involution) *)
Section s.
Context {A: Type}.
Definition converse (R: relation A): relation A := fun a b => R b a.
Lemma converse_leq: Proper (leq ==> leq) converse.
Proof. cbv; firstorder. Qed.
HB.instance Definition _ := isMonotone.Build _ _ converse converse_leq.
Definition mconverse: mon (relation A) := converse.

#[export] Instance Involution_converse: Involution converse.
Proof. done. Qed.

Lemma converse_sup {I} (f: I -> relation A) P: converse (isup P f) ≡ isup P (fun i => converse (f i)). 
Proof. exact/invol_sup. Qed.

Lemma converse_cup (R R': relation A):
  converse (cup R R') ≡ cup (converse R) (converse R').
Proof. exact/invol_cup. Qed.
End s.
Arguments converse {_} _ _ _/.

(** ** Symmetry arguments *)

Section symmetry.
  
 (** when the function [b] is derived from a function [s] and an involution, we get symmetry arguments *)
 Context {X: meetSemiLattice.type} {i b s: mon X} {I: Involution i}.  
 Hypothesis H: b ≡ cap s (i ∘ s ∘ i).

 (** [i] is compatible  *)
 Lemma invol_compat: compat b i.
 Proof.
   rewrite H.
   rewrite o_mcap 2!compA invol.
   rewrite mcap_o -2!compA invol.
   by rewrite capC. 
 Qed.
 
 (** reasoning by symmetry on plain post-fixpoints *)
 Proposition symmetric_pfp x: i x <= x -> x <= s x -> x <= b x.
 Proof.
   intros ix sx. rewrite (H _) mcap. apply: leq_cap=>//=. 
   apply/switch. rewrite {1}ix. apply switch in ix. by rewrite -ix. 
 Qed.

End symmetry.

Class Symmetrical {A} (b s: relation A -> relation A) :=
  symmetrical: b ≡ cap s (converse ∘ s ∘ converse).
Hint Mode Symmetrical + + -: typeclass_instances.

(** obvious instance of [Symmetrical] (default) *)
Definition symmetrise {A} (s: relation A -> relation A): relation A -> relation A :=
  cap s (converse ∘ s ∘ converse).
#[export] Instance symmetrical_from_def {A} s: @Symmetrical A (symmetrise s) s.
Proof. done. Qed.
(* TOREPORT(HB): below, {setoid_morphism,po_morphism}.on should suffice but fail,
   and using the following two variants results in super long Require Import later on *)
(* HB.instance Definition _ A (s: relation A -eqv-> relation A) := setoid_morphism.copy (symmetrise s)  (cap s (converse ∘ s ∘ converse)). *)
(* HB.instance Definition _ A (s: relation A -mon-> relation A) := po_morphism.copy (symmetrise s)  (cap s (converse ∘ s ∘ converse)). *)
Lemma symmetrise_eqv {A} (s: relation A -eqv-> relation A): Proper (eqv ==> eqv) (symmetrise s).
Proof. move=>R S H x y. apply: cap_eqv. exact: (extensional s H). exact: (extensional s (extensional mconverse H)). Qed.
HB.instance Definition _ A (s: relation A -eqv-> relation A) := isExtensional.Build _ _ (symmetrise s)  (symmetrise_eqv s).
Lemma symmetrise_leq {A} (s: relation A -mon-> relation A): Proper (leq ==> leq) (symmetrise s).
Proof. move=>R S H x y. apply: cap_leq. exact: (monotone s H). exact: (monotone s (monotone mconverse H)). Qed.
HB.instance Definition _ A (s: relation A -mon-> relation A) := isMonotone.Build _ _ (symmetrise s)  (symmetrise_leq s).


(** ** squaring function *)
Definition square {A}: relation A -> relation A :=
  fun R => fun x y => exists2 z, R x z & R z y.
Lemma square_leq {A}: Proper (leq ==> leq) (@square A).
Proof. cbv. firstorder. Qed.
HB.instance Definition _ A := isMonotone.Build _ _ (@square A) square_leq.
Definition msquare {A}: mon (relation A) := square. 

Lemma converse_square S (R: relation S):
  converse (square R) ≡ square (converse R).
Proof. cbv. firstorder. Qed.
