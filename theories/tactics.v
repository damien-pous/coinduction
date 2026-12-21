(** * Tactics for coinductive n-ary relations *)

(**
we provide three main tactics:
- [coinduction R H] to start a proof by coinduction 
  [R] is a name for the bisimulation candidate,
  [H] is an introduction pattern for the properties of the candidate
- [accumulate H] to accumulate new pairs in the bisimulation candidate
  [H] is an introduction pattern, as above
- [symmetric] to reason by symmetry when the coinductive (binary) relation is defined by a symmetric function.
  this tactics makes it possible to play only half of the coinductive game, provided it manages to prove automatically that the candidate is symmetric.
  A tactic [tac] for solving the symmetry requirement may be passed as follows:
  [symmetric using tac]
  (by default, we use solve[clear;firstorder])

and two auxiliary tactics:
- [chain_induction], to perform proofs by induction on the chain
  (on universal statements about that chain)
- [inf_closed], to show that a given property of relations is inf_closed
*)

(** in this file the tactics are defined using elpi,
    see [ocaml_tactics.v] for the former version, with a dedicated ocaml plugin *)

From PartialOrders Require Import lattice.
From Coinduction Require Import lattice tower reification.
From elpi Require Import elpi.
From Coinduction Extra Dependency "coinduction.elpi" as coinduction.
Import CoindNotations.

Set Implicit Arguments.

(* the two tactics below are used from elpi to circumvent a bad interaction between elpi's refine and specialize on sectino hypotheses *)
(* This is a workaround until https://github.com/LPCIC/coq-elpi/issues/1136 is fixed. *)
Ltac refine_cast x t := refine (x (_: t)).
Ltac refine_cast2 x t t' := refine (x (_: t) (_: t')).
Ltac clear_dep x := clear dependent x.

(** loading elpi code ; to enable debugging messages, use [Set Coinduction_verbose] *)
Elpi Tactic coinduction.
Elpi Query lp:{{coq.option.add ["Coinduction_verbose"] (coq.option.bool ff) ff}}.
Elpi Accumulate File coinduction.

(* Section tests. *)
(*   Variable b: mon (nat -> nat -> Prop). *)
(*   Infix "~" := (gfp b) (at level 80). *)
(*   Goal 5 ~ 6. *)
(*   Proof. *)
(*     elpi coinduction abstract_gfp. *)
(*     elpi coinduction chain_induction. *)
(*   Abort. *)
(*   Goal (3 ~ 4) /\ 5 ~ 6. *)
(*   Proof. *)
(*     elpi coinduction abstract_gfp. *)
(*     elpi coinduction chain_induction. *)
(*   Abort. *)
(*   Goal forall n m, n+n ~ m+m. *)
(*   Proof. *)
(*     elpi coinduction abstract_gfp. *)
(*     elpi coinduction chain_induction. *)
(*   Abort. *)
(*   Goal forall n m (k: n=m), (n+n ~ m+m) /\ forall k, n+k ~ k+m. *)
(*   Proof. *)
(*     elpi coinduction abstract_gfp. *)
(*     elpi coinduction chain_induction. *)
(*   Abort. *)
(*   Goal forall R: Chain b, forall n m, `R n m -> `R (n+n) (n+m). *)
(*   Proof. *)
(*     elpi coinduction chain_pinduction. *)
(*   Abort. *)
(*   Goal forall R: Chain b, forall n m, `R n m /\ `R m n -> `R (n+n) (n+m). *)
(*   Proof. *)
(*     elpi coinduction chain_pinduction. *)
(*   Abort. *)
(*   Goal forall R: Chain b, forall n m, (`R n m -> `R n n) /\ forall k, `R k k -> `R (n+n) (n+m). *)
(*   Proof. *)
(*     elpi coinduction chain_pinduction. *)
(*   Abort. *)
(*   Goal forall R: Chain b, forall n m, `R n m /\ `R n m. *)
(*   Proof. *)
(*     elpi coinduction chain_pinduction. *)
(*   Abort. *)
(* End tests. *)


(** tactic to discharge goals of the shape [inf_closed P] when P is a phi1 predicate
    (cf. reification.v for the syntax; essentially a Horn clause with conjuncions and universal quantifiers) *)
Ltac inf_closed := elpi coinduction inf_closed.

(* Section test. *)
(*   Goal inf_closed (@Symmetric nat). *)
(*   Proof. inf_closed. Qed. *)
(*   Goal inf_closed (@Transitive nat). *)
(*   Proof. inf_closed. Qed. *)
(* End test. *)


(** tactic to to proofs by induction on the chain, i.e., prove goal of the shape

    forall R: Chain' b, P `R

    where P is a phi1 predicate, by moving to the goal

    forall R: Chain' b, P `R -> P (b `R)
 *)
Ltac chain_induction := elpi coinduction chain_induction.

(** ** starting a proof by (enhanced) coinduction *)
(** when the goal is of the shape

    [forall x y..., gfp b u v /\ forall z, P -> gfp b s t]

    where x,y... may appear in u, v, P, s, t and z may appear in P, s ,t
    (more complex alternations of quantifiers/conjunctions/implications being allowed)
    and [b] is the function for the considered coinductive relation

    [coinduction R H] moves to a goal

    R: Chain b
    H: forall x y..., `R u v /\ forall z, P -> `R s t
    -------------------------------------------------------
    forall x y..., b `R u v /\ forall z, P -> b `R s t

    [R] should be understood as the bisimulation up-to candidate.
    [H] expresses the pairs [R] is assumed to contain.
    Note the move to [b `R] in the conclusion: now we should play at least one step of the coinductive game for all pairs inserted in the candidate.
    Also note that [H] maybe an introduction pattern.
 *)

Ltac coinduction := elpi coinduction abstract_gfp; chain_induction.
Tactic Notation "coinduction" ident(R) simple_intropattern(H) :=
  coinduction; intros R H.

(* Section test. *)
(*   Variables b c : mon (nat -> nat -> Prop). *)
(*   Goal gfp b 2 3. *)
(*   Proof. *)
(*     coinduction R H. *)
(*   Abort. *)
(* End test. *)

(** ** accumulating knowledge in a proof by enhanced coinduction *)

(** when the goal is of the following shape,
    typically obtained after starting a proof by coinduction and performing one step of the coinductive game:

    R: Chain b
    H: forall x y, `R u v
    H': forall x y z, P -> `R s t
    --------------------------------
    forall i j, `R p q

    (more complex alternations of quantifiers/conjunctions/implications being allowed in both hypotheses and conclusion)

    [accumulate as H''] moves to a goal

    R: Chain b
    H: forall x y, `R u v
    H': forall x y z, P -> `R s t
    H'': forall i j, `R p q
    --------------------------------
    forall i j, b `R p q

    The conclusion has been saved as an hypothesis [H''],
    and a [b] has been inserted in the conclusion, so that we have to play at least one step of the coinductive game on the added pairs

    [R] can be specified explicitly; like for [coinduction], [H''] maybe an introduction pattern.
 *)
Ltac accumulate_inplace := elpi coinduction chain_pinduction.
Ltac xaccumulate R :=
  lazymatch goal with
  | H: context[R] |- _ => revert H; xaccumulate R; intro H
  | _ => revert R; accumulate_inplace; intro R
  end.

Tactic Notation "accumulate" hyp(R) :=
  xaccumulate R.

Tactic Notation "accumulate" hyp(R) "as" simple_intropattern(H) :=
  xaccumulate R; intros H.

Tactic Notation "accumulate" "as" simple_intropattern(H) :=
  lazymatch goal with
  | R: Chain _ |- _ => xaccumulate R; intros H
  | _ => fail "could not find the coinductive candidate"
  end.

Tactic Notation "accumulate" :=
  lazymatch goal with
  | R: Chain _ |- _ => xaccumulate R
  | _ => fail "could not find the coinductive candidate"
  end.


(* Section test. *)
(*   Variables b : mon (nat -> nat -> Prop). *)
(*   Goal gfp b 2 3. *)
(*   Proof. *)
(*     coinduction R H. *)
(*     cut (`R 4 5). admit. *)
(*     accumulate as H'. *)
(*     cut (`R 5 6). admit. *)
(*     accumulate R as H''. *)
(*     cut (`R 6 7 /\ `R 7 8). admit. *)
(*     accumulate R as H'''. split. admit.  *)
(*     cut (`R 8 9). admit. *)
(*     revert R H H' H'' H'''. *)
(*     accumulate_inplace. *)
(*   Abort. *)
(* End test. *)


(** performing a single step 
    (equivalent to [accumulate _], except that we do not deal with composite candidates and the coinductive proof need not be started) *)
Ltac step :=
match goal with
| |- context [gfp ?b] => apply: (pfp_gfp b)
| |- context [` ?R] => apply: (b_chain _ R)
end.

Ltac step_in h :=
match type of h with
| context [gfp ?b] => apply (gfp_pfp b) in h
end.

Tactic Notation "step" "in" ident(h) := step_in h.

Ltac unstep :=
match goal with
| |- context [gfp ?b] => apply: (gfp_pfp b)
end.

Ltac unstep_in h :=
match type of h with
| context [gfp ?b] => apply (pfp_gfp b) in h
end.

Tactic Notation "unstep" "in" ident(h) := unstep_in h.


(** reasoning on symmetric candidates with symmetric functions *)

(** this tactic makes it possible to play only half of the coinductive game in cases where both the game and the current goal are symmetric:
    - that the game is symmetric is inferred using the typeclasse [Symmetrical]
    - that the goal is symmetric is proven using the given tactic (by default, [firstorder])
    the goal should be of the form
    [forall x y..., b `R u v] 
    it moves to a goal of the form
    [forall x y..., s `R u v] 
    (where [R: Chain b] with [b] the function for the coinductive game, and [s] the function for the `half of [b]')
    conjunctions are also allowed, like in the other tactics)
 *)
Ltac default_sym_tac := solve[clear;firstorder] || fail "could not get symmetry automatically".
Tactic Notation "symmetric" hyp(R) "using" tactic(tac) :=
  (elpi coinduction by_symmetry (R)); [tac|].
Tactic Notation "symmetric" hyp(R) :=
  symmetric R using default_sym_tac.
Tactic Notation "symmetric" "using" tactic(tac) :=
  lazymatch goal with
  | R: Chain _ |- _ => symmetric R using tac
  | _ => fail "could not find the coinductive candidate"
  end.
Tactic Notation "symmetric" :=
  lazymatch goal with
  | R: Chain _ |- _ => symmetric R
  | _ => fail "could not find the coinductive candidate"
  end.

(* Section test. *)
(*   Variables s: mon (nat -> nat -> Prop). *)
(*   Abbreviation b := (cap s (converse ° s ° converse)). *)
(*   Goal forall n m, gfp b n m. *)
(*   Proof. *)
(*     coinduction R H. *)
(*     symmetric. *)
(*   Abort. *)
(* End test. *)
