(** * reification tools for tactics on coinductive n-ary relations *)


Require Import lattice tower rel.
Import CoindNotations.
Set Implicit Arguments.

(** simple lemma to abstract the [gfp b] into an arbitrary element of the chain of [b] *)
Lemma abstract_gfp {X} (L: CompleteLattice X) (b: mon X) (P: X -> Prop):
  (forall x: Chain b, P `x) -> P (gfp b). 
Proof. intro H. apply H. Qed.

(** * Arities and relations *)

(** we call 'relations' elements whose type is of the shape
    - [X1 -> X2 -> ... -> Xn -> Prop]
    - or more generally, [forall x1: X1, forall x2: X2, ..., Xn -> Prop]
    those are reified via the definition [REL] below, using "arities" of the shape
    - [ABS X1 (fun _ => ABS X2 (fun _ => ... (ABS Xn (fun _ => PRP))))]
    - [ABS X1 (fun x1 => ABS X2 (fun x2 => ... (ABS Xn (fun _ => PRP))))]
 *)

(** (dependent) arities *)
Inductive Arity :=
| PRP
| ABS(B: Type)(Q: B -> Arity).
Arguments ABS _ _: clear implicits.
(** non-dependent case *)
Abbreviation ABS' B Q := (ABS B (fun _ => Q)).

(** Rocq corresponding relation types,
    the [K] argument of [REL'] is mostly instantiated with [Prop], as in [REL] below *)
Fixpoint REL' A K :=
  match A with
  | PRP => K
  | ABS B Q => forall b, REL' (Q b) K
  end.
Abbreviation REL A := (REL' A Prop).

(** corresponding complete lattice structure *)
#[local] Instance CompleteLatticeREL A: CompleteLattice (REL A).
Proof.
  revert A. fix f 1; destruct A; simpl.
  apply CompleteLattice_Prop. 
  apply CompleteLattice_dfun; auto.
Defined.

(** (dependent) product type corresponding to the given arity, for curried operations *)
Fixpoint Tuple A: Type :=
  match A with
  | PRP => unit
  | ABS B Q => sigT (fun b => Tuple (Q b))
  end.

(** currying *)
Fixpoint curry [A K]: REL' A K -> Tuple A -> K :=
  match A with
  | PRP => fun R _ => R
  | ABS B Q => fun R x => let (b,q) := x in curry (R b) q
  end.

(** uncurrying *)
Fixpoint uncurry [A K]: (Tuple A -> K) -> REL' A K :=
  match A with
  | PRP => fun k => k tt
  | ABS B Q => fun k x => uncurry (fun p => k (existT _ x p))
  end.

(* note: the two lemmas below could be generalised to [REL'] *)
Lemma curryK [A] (R: REL A): uncurry (curry R) == R.
Proof.
  induction A; cbn.
  - reflexivity. 
  - intro b. apply H. 
Qed.

Lemma uncurry_leq [A] (h k: Tuple A -> Prop): uncurry h <= uncurry k <-> h <= k.
Proof.
  induction A; cbn.
  - split. now intros ? []. now eauto.
  - split.
    -- intros H' [b q]. 
       apply (H b (fun q => h (existT _ b q)) (fun q => k (existT _ b q))). apply H'.
    -- intros H' b. apply H. intro q. refine (H' _). 
Qed.

(** helper for reification: [tuple A] produces tuples for arity [A] *)
Definition tuple A: REL' A (Tuple A) := uncurry (fun x => x).

(** singleton relation *)
Definition EQ {A} (p: Tuple A): REL A := uncurry (eq p). 

Lemma EQ_spec A (T: REL A) x: EQ x <= T <-> curry T x.
Proof.
  unfold EQ. 
  rewrite <-(curryK T) at 1.
  rewrite uncurry_leq. split.
  intros H. now apply H.
  now intros ? ? <-.
Qed.



(**

Below we isolate two subclasses of predicates on relations:

phi0 := hol0 xs | phi0 /\ phi0 | forall x, phi0                     [/\phi0 <-> phi0/\ ]
phi1 := phi0    | phi1 /\ phi1 | forall x, phi1 | phi0 -> phi1      [/\phi1 -> phi1/\ (i.e., phi1 inf-closed)]

Transitive, Proper belong to phi1

abstract_gfp:
  phi1 (gfp b) :- forall R, phi1 `R

chain_induction:
  forall R, phi1 `R :- forall R, phi1 `R -> phi1 (b `R)
  [because phi1 inf-closed]

chain_pinduction:
  forall R, phi1 `R :- forall R, phi1' `R (`R -> b `R)

where [phi1' R S] is [phi1 R] with occurrences of [phi0 R] replaced by [phi0 R -> phi0 S] 

(by calling chain_induction and then using 
  S <= R /\ phi1 R (R -> S)  ->  phi1 R  ->  phi1 S
  with S = b R)

ex. with phi1 = hol0 x -> hol1 y
chain_pinduction:
  forall R, `R x -> `R y :- forall R, `R x -> `R y -> b `R y  

by_symmetry:
  phi0 (b `R) :- phi0 (s `R)
  provided phi0 is symmetric, i.e., [forall R, phi0 R -> phi0 (converse R)]

*)


(** * reification tools to transform propositions in the language of
      gallina into relation containments, e.g.,

      [forall x y: X, R (x+y) (y+x+x)]
      becomes 
      [{(x+y, y+x+x) | x,y\in X } <= R]

      [forall x y: X, R (x+y) y /\ R x y]
      becomes 
      [{(x+y, y) | x,y: X } \cup {(x, y) | x,y: X } <= R]

*)

(** syntax for predicates phi0 (cf. above) *)
Inductive T0 A :=
| hol0(x: Tuple A)
| abs0(B: Type)(P: B -> T0 A)
| cnj0(P Q: T0 A).
Arguments hol0 [_] _. 

(** evaluation of these predicates *)
Fixpoint eval0 [A] (P: T0 A) (R: REL A): Prop :=
  match P with
  | hol0 x => curry R x
  | abs0 P => forall b, eval0 (P b) R
  | cnj0 P Q => eval0 P R /\ eval0 Q R
  end.
Coercion eval0: T0 >-> Funclass.

(** relation associated to such a predicate *)
Fixpoint rel0 A (P: T0 A): REL A :=
  match P with
  | hol0 x => EQ x
  | abs0 P => sup' top (fun b => rel0 (P b))
  | cnj0 P Q => cup (rel0 P) (rel0 Q)
  end.

(** key property of the above functions *)  
Proposition eval_rel0 A (P: T0 A) R: P R <-> rel0 P <= R.
Proof.
  induction P; cbn; symmetry.
  - apply EQ_spec.
  - setoid_rewrite H. rewrite sup_spec. firstorder. 
  - rewrite IHP1, IHP2. apply cup_spec.
Qed. 

(** T0 formula distribute over infima (UNUSED) *)
Lemma eval0_inf A (P: T0 A): forall T: REL A -> Prop, T <= P <-> P (inf T).
Proof.
  intro T. 
  rewrite eval_rel0, inf_spec.
  now setoid_rewrite <-eval_rel0. 
Qed.

(** in particular, T0 predicates are inf-closed
    (UNUSED - inlined in the proof that T1 predicates are inf-closed) *)
Corollary inf_closed_eval0 A (P: T0 A): inf_closed (eval0 P).
Proof. intro. apply eval0_inf. Qed.

(** and monotone *)
Lemma eval0_leq A (P: T0 A): Proper (leq ==> leq) (eval0 P).
Proof. intros R S RS. rewrite eval_rel0. cbn. now rewrite RS, <-eval_rel0. Qed.



(** syntax for predicates phi1 (cf. above) *)
Inductive T1 A :=
| t0t1(P: T0 A)
| abs1(B: Type)(P: B -> T1 A)
| cnj1(P Q: T1 A)
| imp1(P: T0 A) (Q: T1 A).
Coercion t0t1: T0 >-> T1.

(** evaluation of these predicates *)
Fixpoint eval1 [A] (P: T1 A) (R: REL A): Prop :=
  match P with
  | t0t1 P => eval0 P R
  | abs1 P => forall b, eval1 (P b) R
  | cnj1 P Q => eval1 P R /\ eval1 Q R
  | imp1 P Q => eval0 P R -> eval1 Q R
  end.
Coercion eval1: T1 >-> Funclass.

(** evaluation function for accumulation rule *)
Fixpoint eval1' [A] (P: T1 A) (R S: REL A): Prop :=
  match P with
  | t0t1 P => P R -> P S
  | abs1 P => forall b, eval1' (P b) R S
  | cnj1 P Q => eval1' P R S /\ eval1' Q R S
  | imp1 P Q => eval0 P R -> eval1' Q R S
  end.


(** guarding a relation with a proposition *)
Fixpoint guard {A} (P: Prop): REL A -> REL A :=
  match A return REL A -> REL A with
  | PRP => and P
  | ABS B A => fun Q b => guard P (Q b)
  end.
Lemma guard_spec {A} (P: Prop) (R S: REL A): guard P R <= S <-> (P -> R <= S).
Proof.
  induction A; cbn.
  - firstorder.
  - setoid_rewrite H. firstorder.
Qed.

(** relation associated to predicates in phi1 *)
Fixpoint rel1 A (P: T1 A) R: REL A :=
  match P with
  | t0t1 P => rel0 P
  | abs1 P => sup' top (fun b => rel1 (P b) R)
  | cnj1 P Q => cup (rel1 P R) (rel1 Q R)
  | imp1 P Q => guard (P R) (rel1 Q R)
  end.

(** key property of the above functions *)
Proposition eval_rel1 A (P: T1 A) R: P R <-> rel1 P R <= R.
Proof.
  induction P; cbn; symmetry.
  - symmetry; apply eval_rel0.
  - setoid_rewrite H. rewrite sup_spec. firstorder.
  - rewrite IHP1, IHP2. apply cup_spec.
  - rewrite IHP. apply guard_spec. 
Qed.

Lemma guard1_leq A: Proper (leq ==> leq ==> leq) (@guard A).
Proof.
  induction A; cbn; intros P P' p R R' r.
  - firstorder. 
  - intro. now apply H.
Qed.

Lemma rel1_leq A (P: T1 A): Proper (leq ==> leq) (rel1 P).
Proof.
  induction P; cbn; intros R S RS.
  - reflexivity.
  - apply sup_leq; trivial. intro. now apply H.
  - apply cup_leq; now auto.
  - apply guard1_leq. now apply eval0_leq. now apply IHP.
Qed.

(** T1 predicates are inf-closed *)
Theorem inf_closed_eval1 A (P: T1 A): inf_closed (eval1 P).
Proof.
  intros T HT. rewrite eval_rel1.
  apply inf_spec. intros R TR.
  specialize (HT _ TR). rewrite eval_rel1 in HT.
  rewrite <-HT. apply rel1_leq. now apply leq_infx. 
Qed.

(** T1 predicates support accumulation *)
Proposition eval1_accumulate A (P: T1 A) R S:
  S <= R -> eval1' P R S -> P R -> P S.
Proof.
  intro SR. induction P; cbn.
  - tauto. 
  - firstorder.
  - firstorder.
  - intros ?? PS.
    assert (PR: P R) by (revert PS; now apply eval0_leq).
    now auto. 
Qed.


(** ** tools for the [coinduction] and [accumulate] tactics *)

Proposition chain_induction A (b: mon (REL A)) (P: T1 A):
  (forall R: Chain b, P `R -> P (b `R)) -> 
  forall R: Chain b, P `R.
Proof. exact (tower (inf_closed_eval1 _)). Qed.

Proposition chain_pinduction A (b: mon (REL A)) (P: T1 A):
  (forall R: Chain b, eval1' P `R (b `R)) ->
  forall R: Chain b, P `R.
Proof.
  intro H. apply chain_induction. intro R.
  apply eval1_accumulate. apply b_chain. apply H.
Qed.


(* examples on how to use T0/eval0 and T1/eval1 and the above lemmas *)
(*
Goal forall R: relation nat, forall x y, R (x+y) (y+x+x).
  intro R.
  change (let A := (ABS' nat (ABS' nat PRP)) in eval0
              (abs0 (fun x => abs0 (fun y => hol0 (tuple A (x+y) (y+x+x))))) R).
Abort.

Goal forall R: relation nat, forall x y, R (x+y) y /\ R x y.
  intro R.
  change (let A := (ABS' nat (ABS' nat PRP)) in eval0
              (abs0 (fun x => abs0 (fun y => cnj0
                (hol0 (tuple A (x+y) y)) (hol0 (tuple A x y))))) R).
Abort.

Goal forall (b: mon (relation nat)) (R: Chain b) x y, `R (x+y) y /\ `R x y.
  intros b. 
  set (A := ABS' nat (ABS' nat PRP)).
  apply (chain_induction 
              (abs1 (fun x => abs1 (fun y => cnj1
                                         (hol0 (tuple A (x+y) y)) (hol0 (tuple A x y)))))).
  cbn. 
Abort.

Goal forall (b: mon (relation nat)) (R: Chain b), forall x y, `R (x+y) y -> `R x y.
  intros b.
  set (A := ABS' nat (ABS' nat PRP)).
  apply (chain_pinduction (abs1 (fun x => abs1 (fun y => imp1
           (hol0 (tuple A (x+y) y)) (hol0 (tuple A x y)))))). 
  cbn. 
Abort.

Goal forall (b: mon (relation nat)) (R: Chain b), Transitive `R.
  intros b.
  set (A := ABS' nat (ABS' nat PRP)).
  apply (chain_induction (abs1 (fun x => abs1 (fun y => abs1 (fun z => imp1
           (hol0 (tuple A x y)) (imp1 (hol0 (tuple A y z)) (hol0 (tuple A x z)))))))). 
  change (forall R: Chain b, Transitive `R -> Transitive (b `R)).
Abort.
*)

(** ** tools for the [symmetric] tactic *)

Section sym.
  Variable A: Type.
  Let A2 := ABS A (fun _ => ABS A (fun _ => PRP)).

  Fixpoint converse0 (P: T0 A2): T0 A2 :=
    match P with
    | hol0 (existT _ x (existT _ y _)) => hol0 (tuple A2 y x)
    | abs0 P => abs0 (fun b => converse0 (P b))
    | cnj0 P Q => cnj0 (converse0 P) (converse0 Q)
    end.

  Lemma existT_nodep_eq (a b: A) T (x y: T):
    existT (fun _ => T) a x = existT (fun _ => T) b y <->  a = b /\ x = y.
  Proof. split. intro H. inversion H. tauto. intuition congruence. Qed.

  Lemma eval_converse0 (P: T0 A2): converse (rel0 P) == rel0 (converse0 P).
  Proof.
    induction P; simpl rel0.
    - intros a b. destruct x as (x,(y,[])). cbn.
      rewrite 4existT_nodep_eq. tauto.
    - intros a b. etransitivity. apply converse_sup. refine (sup_weq _ _).
      reflexivity. intros c. apply H.
    - now rewrite converse_cup, IHP1, IHP2.
  Qed.
  
  Proposition by_symmetry (P: T0 A2) {b s: mon (A -> A -> Prop)} {S: Symmetrical converse b s}
    (C: eval0 P <= eval0 (converse0 P)) (R: Chain b): P (s `R) -> P (b `R).
  Proof.
    intro H. rewrite eval_rel0. 
    rewrite symmetrical_chain.
    apply cap_spec. split. now rewrite <-eval_rel0. 
    apply switch. setoid_rewrite eval_converse0. rewrite <-eval_rel0. now apply C. 
  Qed.
End sym.
