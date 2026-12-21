(** * complements to PartialOrders.lattice *)
(* (to be moved there, eventually) *)


From PartialOrders Require Import lattice.

Set Implicit Arguments.

Abbreviation mon X := (X -mon-> X).

Lemma mcap_o {X: meetSemiLattice.type} (f g h: mon X): (cap f g) ∘ h ≡ cap (f ∘ h) (g ∘ h).
Proof. done. Qed.

Lemma mcap_o' {X: meetSemiLattice.type} (f g h: mon X): (cap f g) ° h ≡ cap (f ° h) (g ° h).
Proof. 
  by change (forall x, cap (f (h x)) (g (h x)) ≡ cap (f (h x)) (g (h x))).
  (* TOFIX: [by cbn] gives a super long QED *)
Qed.

Lemma compA {X: PO.type} (f g h: mon X): f ∘ (g ∘ h) = (f ∘ g) ∘ h.
Proof. done. Qed.

Lemma compA' {X: PO.type} (f g h: mon X): f ° (g ° h) = (f ° g) ° h.
Proof. done. Qed.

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
Program Definition converse {A}: mon (A -> A -> Prop) :=
  mk_mon (fun R x y => R y x) _.
Next Obligation. cbv. firstorder. Qed. 

#[export] Instance Involution_converse {A}: Involution (@converse A).
Proof. now intros ? ?. Qed.

Lemma converse_sup {A I} (f: I -> A -> A -> Prop) P: converse (isup P f) ≡ isup P (fun i => converse (f i)). 
Proof. exact/invol_sup. Qed.

Lemma converse_cup S (R R': relation S):
  converse (cup R R') ≡ cup (converse R) (converse R').
Proof. exact/invol_cup. Qed.

(** squaring function *)
Program Definition square {A}: mon (A -> A -> Prop) := 
  mk_mon (fun R x y => exists2 z, R x z & R z y) _.
Next Obligation. cbv. firstorder. Qed. 

Lemma converse_square S (R: relation S):
  converse (square R) ≡ square (converse R).
Proof. cbv. firstorder. Qed.
