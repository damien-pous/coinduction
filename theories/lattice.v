(** * complements to PartialOrders.lattice *)

From PartialOrders Require Import lattice.

(* TOMOVE/FIX in PartialOrders.lattice.v *)
HB.instance Definition _ I (X: I -> CompleteLattice.type) := dCPO_gfp.Build (forall i, X i).
HB.instance Definition _ := dCPO_gfp.Build Prop.

Set Implicit Arguments.

Abbreviation mon X := (X -mon-> X).

Lemma inf_closed_CL (X: infCL.type) (P: X -> Prop) (HP: Proper (eqv ==> leq) P):
  (forall T, T <= P -> P (inf T)) -> inf_closed P.
Proof.
  move=>/=I T TP x Tx. move:(I T TP). apply: HP.
  apply: is_inf_unique=>//. exact/inf_spec. 
Qed.

Lemma inf_closed_CL' (X: infCL.type) (P: X -> Prop):
  inf_closed P -> forall T, T <= P -> P (inf T).
Proof. move=>I T TP. exact/(I T TP)/inf_spec. Qed.


Section mon. 
 Context {X: CompleteLattice.type}.
 Implicit Types x y z: X.
 Implicit Types f g h: mon X.

 (** trivial properties of composition *)
 Lemma compA f g h: f ° (g ° h) = (f ° g) ° h.
 Proof. done. Qed.
 Lemma compIx f: types_id ° f = f.
 Proof. by case: f. Qed. 
 Lemma compxI f: f ° types_id = f.
 Proof. by case: f. Qed. 

 (** monotone functions applied to infs/sups *)
 Lemma mon_sup I (g: I -> X) f P: isup P (fun i => f (g i)) <= f (isup P g).
 Proof. apply/isup_spec. intros. apply f. exact: leq_isup. Qed.
 Lemma mon_cup f x y: cup (f x) (f y) <= f (cup x y).
 Proof. apply/cup_spec; split; apply f. exact: cup_l. exact: cup_r. Qed.
 Lemma mon_inf I (g: I -> X) f P: f (iinf P g) <= iinf P (fun i => f (g i)).
 Proof. apply/iinf_spec. intros. apply f. exact: geq_iinf. Qed.
 Lemma mon_cap f x y: f (cap x y) <= cap (f x) (f y).
 Proof. apply/cap_spec; split; apply f. exact: cap_l. exact: cap_r. Qed.

 (** operations on [mon X] behave as expected on the left of compositions *)
 Lemma msup_o I (f: I -> mon X) P h: isup P f ° h ≡ isup P (fun i => f i ° h).
 (* Proof. by cbn. Qed.            (* SUPER LONG QED *) *)
 Admitted.
 Lemma mcup_o f g h: (cup f g) ° h ≡ cup (f ° h) (g ° h). 
 (* Proof. by cbn. Qed.            (* SUPER LONG QED *) *)
 Admitted.
 Lemma mbot_o f: bot ° f ≡ @bot (mon X).
 Proof. by cbn. Qed.
 Lemma minf_o I (f: I -> mon X) P h: iinf P f ° h ≡ iinf P (fun i => f i ° h).
 (* Proof. by cbn. Qed.            (* SUPER LONG QED *) *)
 Admitted.
 Lemma mcap_o f g h: (cap f g) ° h ≡ cap (f ° h) (g ° h).
 (* Proof. by cbn. Qed.            (* SUPER LONG QED *) *)
 Admitted.
 Lemma mtop_o f: top ° f ≡ @top (mon X).
 (* Proof. by cbn. Qed.            (* SUPER LONG QED *) *)
 Admitted.

 (** instead, only one inclusion holds in general when they are on the left *)
 Lemma o_msup I (f: I -> mon X) P h: isup P (fun i => h ° f i) <= h ° isup P f.
 Proof. apply/isup_spec=>i Pi. apply: po_comp_leq=>//. exact/leq_isup. Qed.
 Lemma o_mcup h f g: cup (h ° f) (h ° g) <= h ° (cup f g).
 Proof. intro. exact:(mon_cup h). Qed.
 Lemma o_minf I (f: I -> mon X) P h: h ° iinf P f <= iinf P (fun i => h ° f i).
 Proof. apply/iinf_spec=>i Pi. apply: po_comp_leq=>//. exact/geq_iinf. Qed.
 Lemma o_mcap h f g: h ° (cap f g) <= cap (h ° f) (h ° g).
 Proof. apply/cap_spec; split; apply: po_comp_leq=>//. exact: cap_l. exact: cap_r. Qed.

End mon.


(** * monotone involutions *)

Section involutions.
    
 Context {X: PO.type} {i: mon X}.
  
 Class Involution := invol: i ∘ i ≡ types_id.
 
 Context {I: Involution}.
 
 Lemma invol' x: i (i x) ≡ x.
 Proof. apply: invol. Qed.
 
 Lemma switch x y: i x <= y <-> x <= i y.
 Proof. split; (intro H; apply i in H; now rewrite invol' in H). Qed.

 Lemma Switch (f g: mon X): i ∘ f <= g <-> f <= i ∘ g.
 Proof. split; (intros H x; exact/switch/H). Qed.
 
 Lemma invol_fixed x: i x <= x <-> i x ≡ x.
 Proof.
   split=>H. apply/antisym'=>//. apply switch. exact/eqv_leq. 
 Qed.

End involutions.
Arguments Involution {_} _.

(* TODO: should follow from general adjoint theory since [i -| i] *)
Lemma invol_bot {X: botPO.type} {i: mon X} {I: Involution i}: i bot ≡ bot.
Proof. apply: leq_bot. apply switch. exact/geq_bot. Qed.
Lemma invol_cup {X: joinSemiLattice.type} {i: mon X} {I: Involution i} x y: i (cup x y) ≡ cup (i x) (i y).
Proof. apply: from_above=>z. by rewrite switch 2!cup_spec 2!switch. Qed.
Lemma invol_sup {X: supCL.type} {i: mon X} {I: Involution i} A (f: A -> X) P: i (isup P f) ≡ isup P (fun x => i (f x)).
Proof. apply: from_above=>z. rewrite switch 2!isup_spec. by setoid_rewrite switch. Qed.
Lemma invol_top {X: topPO.type} {i: mon X} {I: Involution i}: i top ≡ top.
Proof. apply: geq_top. apply switch. exact/leq_top. Qed.
Lemma invol_cap {X: meetSemiLattice.type} {i: mon X} {I: Involution i} x y: i (cap x y) ≡ cap (i x) (i y).
Proof. apply: from_below=>z. by rewrite -switch 2!cap_spec -2!switch. Qed.
Lemma invol_inf {X: infCL.type} {i: mon X} {I: Involution i} A (f: A -> X) P: i (iinf P f) ≡ iinf P (fun x => i (f x)).
Proof. apply: from_below=>z. rewrite -switch 2!iinf_spec. by setoid_rewrite <-switch. Qed.
