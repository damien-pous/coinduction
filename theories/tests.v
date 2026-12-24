
(** * tests for the exported tactics *)

From Coinduction Require Import all.
Import CoindNotations.

Section s.

  (** on binary relations on natural numbers *)
  Variables b c s: mon (nat -> nat -> Prop).
  Infix "~" := (gfp b) (at level 70).
  Notation "x [≡] y" := (b ` _ x y) (at level 70, only printing).
  Goal 5 ~ 6.
  Proof.
    coinduction R H.
    Restart.
  Proof.
    coinduction R _.
  Abort.
  Goal (5 ~ 6) /\ (7 ~ 8).
  Proof.
    coinduction R H.
    Restart.
  Proof.
    coinduction R [H H'].
  Abort.
  Goal forall n, n+n ~ n+n.
  Proof.
    coinduction R H.
  Abort.
  Goal forall n m (k: n=m), n+n ~ m+m.
  Proof.
    coinduction R H.
  Abort.
  Goal forall n m (k: n=m), (n+n ~ m+m) /\ forall k, n+k ~ k+m.
  Proof.
    coinduction R H.
  Abort.
  Goal gfp b 5 6 /\ gfp c 7 8.
  Proof.
    Fail coinduction R H.       (* duly failing: several gfps *)
  Abort.
  
  Goal 5 ~ 6.
  Proof.
    coinduction R H.
    cut (`R 4 5). admit.
    accumulate as H'.
    cut (`R 3 2). admit.
    accumulate as H''. 
    cut ((forall x, `R x 1) /\ `R 0 18). admit.
    accumulate as [H''' H''''].
  Abort.

  Abbreviation b' := (symmetrise s).
  Goal forall n m, gfp b' n m.
  Proof.
    coinduction R H.
    symmetric.
  Abort.  
  Goal forall n m, gfp b' (n+m) (m+n).
  Proof.
    coinduction R H.
    symmetric. 
  Abort.  
  Goal forall n m, gfp b' (n+m) (m+m).
  Proof.
    Fail symmetric.
    coinduction R H.
    Fail symmetric.
    symmetric using idtac. 
    Fail default_sym_tac.
  Abort.  
  Goal forall n m, (forall a, gfp b' (n+a) (a+m)) /\ (forall k, gfp b' (k+m) (n+k)).
  Proof.
    coinduction R H.
    symmetric. 
  Abort.

  Goal forall n m, gfp s n m.
  Proof.
    coinduction R H.
    Fail symmetric.             (* duly failing: s is not a symmetric function *)
  Abort.  

  Program Let b'' := mfun R => fun x y => s R x y /\ s (converse R) y x.
  Next Obligation. change (Proper (leq ==> leq) b'). typeclasses eauto. Qed.
  Goal forall n m, gfp b'' n m.
  Proof.
    coinduction R H.
    Fail symmetric.
    have S: Symmetrical b'' s by [].
    symmetric. 
  Abort.  
  
End s.

(** [symmetric] states the symmetry requirement in a user-friendly way:
    with the user's bound names, and a plain relation type *)
Section sym_names.
  Variable s : mon (nat -> nat -> Prop).
  Let b' := (symmetrise s).
  Goal forall n m, gfp b' (n+m) (m+n).
  Proof.
    coinduction R H.
    symmetric using idtac.
    intro R.
    (* only up to reversible coercions... *)
    (* lazymatch type of R with nat -> nat -> Prop => idtac end. *)
    intros H n m; now apply (H m n).
  Abort.
End sym_names.

(** support for heterogeneous relations of arbitrary arity *)
Section h.
  Variable b: mon (nat -> bool -> nat+bool -> unit -> Prop).

  Goal gfp b 4 true (inl 5) tt.
  Proof.
    coinduction R H.
    cut (forall c, `R 3 c (inr c) tt). admit.
    accumulate as H'.
    cut (forall n, `R n false (inl n) tt). admit.
    accumulate as H''.
  Abort.
End h.

(** even dependent arities *)
Section h.
  Variable T: nat -> Type.
  Variable f: forall n, T n.
  Variable b: mon (forall n, T n -> T (n+n) -> Prop).

  Goal gfp b _ (f 2) (f 4).
  Proof.
    coinduction R H.
    cut (forall n x, `R _ (f n) x). admit.
    accumulate as H'. 
  Abort.
End h.

(** step/unstep  *)
Section u.

Variable X : Type.
Variable b : mon (X -> Prop).

Goal forall x, gfp b x -> gfp b x.
Proof.
  intros.
  step.
  unstep.
  step in H.
  unstep in H.
  easy.
Qed.

Goal forall (R : Chain b) x, `R x -> `R x.
Proof.
  intros.
  step.
  (* Note: we cannot unstep, we cannot step in the hypothesis *)
  Fail unstep.                  (* duly failing *)
Abort.

End u.


(** gfp in hypotheses  *)
Section u.

Variable X : Type.
Variable b c: mon (X -> Prop).

Goal forall x, gfp b x -> gfp b x.
Proof.
  coinduction P H.    (* note how the gfp is kept in the hypothesis *)
Abort.

Goal forall x, gfp b x -> gfp c x.
Proof.
  coinduction P H.  
Abort.

End u.

(** named gfps  *)
Section m.

Variable X : Type.
Variable b c: mon (X -> Prop).
Let gfpb := gfp b: X -> Prop.
Goal forall x, gfpb x.
Proof.
  coinduction P H.
Abort.

Goal forall x, gfp b x /\ gfpb x.
Proof.
  coinduction P H.
Abort.

Goal forall x, gfpb x /\ gfp c x.
Proof.
  intro.
  Fail coinduction P H.         (* duly failing: two gfps *)
Abort.

Goal forall x, gfpb x /\ True.
Proof.
  intro.
  Fail coinduction P H.         (* duly failing: True is not a gfp *)
Abort.

End m.

(** parametric named gfps *)
Section s.  
  Variable W : Type -> Type.
  Variable b : forall {X}, mon (W X -> W X -> Prop).  
  Let bisim {X} := gfp (@b X): W X -> W X -> Prop.
  Variable X: Type.

  Goal forall t u, @bisim X t u.
  Proof.
    coinduction r cih.
  Abort.
End s.

(** dependent+parametric+named *)
Section s.  
  Variable T: nat -> Type.
  Variable f: forall n, T n.
  Variable b: forall {X}, mon (forall n, list X -> T n -> T (n+n) -> Prop).
  Let bisim {X} := gfp (@b X): forall n, list X -> T n -> T (n+n) -> Prop.
  Variable X: Type.

  Goal forall n l t u, @bisim X n l t u.
  Proof.
    coinduction r cih.
  Abort.
End s.

(** indexed *)
Section i.
  Variable T : Type.
  (* The endo itself depends on a value
     Use case in itrees: flags enable/disable rules so that strong, weak and expansions are defined at once.
   *)
  Variable b : bool -> mon (T -> T -> Prop).
  Definition bisim flag := gfp (b flag).
  Definition sbisim := bisim false.
  Definition wbisim := bisim true.

  Goal forall t u, bisim true t u.
  Proof.
    coinduction r cih.
  Abort.

  Goal forall t u, wbisim t u.
  Proof.
    coinduction r cih.
  Abort.

  Goal forall flag t u, bisim flag t u.
  Proof.
    Fail coinduction r cih.     (* duly failing: flag should be fixed and introduced first *)
    intro flag.
    coinduction r cih.
  Abort.
End i.

(** Naming relations *)
Section n.

  Variable T : Type.
  Definition prop := Prop.
  Definition pred B := B -> prop.
  Definition rel A B := A -> pred B.

  Variable b : mon (rel T T).

  Goal forall t u, gfp b t u.
  Proof.
    coinduction r cih.
  Abort.
    
End n.

(** bad arities *)
(* TMP: no longer that easy to illustrate bad arities
Section n.

  Variables (L: CompleteLattice.type).
  Variable b : mon (nat -> L).

  Goal forall n: nat, gfp b n.
  Proof.
    Fail coinduction r cih.
  Abort.
    
End n.
 *)

(** hypotheses shadowing a section variable (e.g., after [specialize]) are
    kept in the new goals, rather than replaced by the section variable *)
Section shadow.

  Variable b : mon (nat -> Prop).
  Variable s : mon (nat -> nat -> Prop).
  Hypothesis HP : forall n : nat, n = n.
  Hypothesis Hb : forall (R : Chain b) n, b `R n.

  Goal forall n, gfp b n.
  Proof.
    specialize (HP 0).
    coinduction R H.
    (* Check HP: 0 = 0. *)
    Fail pose proof (HP 1).     (* duly failing (the specialize was wrongly cancelled before)*)
  Abort.

  Goal forall R : Chain b, `R 0.
  Proof.
    intro R. specialize (HP 0).
    accumulate as H.
    Fail pose proof (HP 1).     (* duly failing (idem) *)
    apply Hb.
  Qed.

  Abbreviation b' := (symmetrise s).
  Goal forall n m, gfp b' n m.
  Proof.
    specialize (HP 0).
    coinduction R H.
    symmetric.
    Fail pose proof (HP 1).     (* duly failing (idem) *)
  Abort.

End shadow.
