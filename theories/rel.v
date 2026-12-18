(** * Utilities for working with binary relations  *)

From PartialOrders Require Import lattice.
From Coinduction Require Import lattice tower reification.
Import CoindNotations.

Set Implicit Arguments.

(** * Generic definitions and results about relations *)

Section s.
  Context {A: Type}.
  Let AR := ABS A (fun _ => ABS A (fun _ => PRP)). 
          
  (** helpers for proving reflexivity/symmetry/transitivity of chain elements *)
  Lemma inf_closed_reflexive: inf_closed (@Reflexive A).
  Proof.
    (* TODO: inf_closed tactic *)
    exact: (inf_closed_eval1 
            (abs1 (fun x => t0t1 (hol0 (tuple AR x x))))).
  Qed.
  Lemma inf_closed_symmetric: inf_closed (@Symmetric A).
  Proof.
    exact: (inf_closed_eval1 
            (abs1 (fun x => abs1 (fun y => 
            imp1 (hol0 (tuple AR x y)) (t0t1 (hol0 (tuple AR y x))))))).
  Qed.
  Lemma inf_closed_transitive: inf_closed (@Transitive A).
  Proof.
    exact: (inf_closed_eval1 
            (abs1 (fun x => abs1 (fun y => abs1 (fun z =>
            imp1 (hol0 (tuple AR x y)) (imp1 (hol0 (tuple AR y z)) (t0t1 (hol0 (tuple AR x z))))))))).
  Qed.
  Lemma preorder_reflexive_transitive: @PreOrder A ≡ cap Reflexive Transitive.
  Proof. split. by case. by case; split. Qed.
  Lemma inf_closed_preorder: inf_closed (@PreOrder A).
  Proof.
    apply: inf_closed_eqv. by rewrite preorder_reflexive_transitive.
    apply: inf_closed_cap. exact: inf_closed_reflexive. exact: inf_closed_transitive.
  Qed.
  Lemma equivalence_symmetric_preorder: @Equivalence A ≡ cap Symmetric PreOrder.
  Proof. split. by case. cbn. by move=>[?[??]]; split. Qed.
  Lemma inf_closed_equivalence: inf_closed (@Equivalence A).
  Proof.
    apply: inf_closed_eqv. by rewrite equivalence_symmetric_preorder.
    apply: inf_closed_cap. exact: inf_closed_symmetric. exact: inf_closed_preorder.
  Qed.

  Context {b: mon (relation A)}.

  (** for chain elements [R], [gfp b] and [b R] are always subrelations of [R] *)
  #[export] Instance sub_bChain (R: Chain b): subrelation (b `R) `R.
  Proof. exact/(chain_prefixpoint b). Qed.
  #[export] Instance sub_gfp_Chain (R: Chain b): subrelation (gfp b) `R.
  Proof. exact/(gfp_chain b). Qed.
  
  Proposition Reflexive_chain: (forall R: Chain b, Reflexive `R -> Reflexive (b `R)) -> forall R: Chain b, Reflexive `R.
  Proof. apply: tower inf_closed_reflexive. Qed.  
  Proposition Symmetric_chain: (forall R: Chain b, Symmetric `R -> Symmetric (b `R)) -> forall R: Chain b, Symmetric `R.
  Proof. apply: tower inf_closed_symmetric. Qed.  
  Proposition Transitive_chain: (forall R: Chain b, Transitive `R -> Transitive (b `R)) -> forall R: Chain b, Transitive `R.
  Proof. apply: tower inf_closed_transitive. Qed.  
  Proposition PreOrder_chain: (forall R: Chain b, PreOrder `R -> PreOrder (b `R)) -> forall R: Chain b, PreOrder `R.
  Proof. apply: tower inf_closed_preorder. Qed.
  Proposition Equivalence_chain: (forall R: Chain b, Equivalence `R -> Equivalence (b `R)) -> forall R: Chain b, Equivalence `R.
  Proof. apply: tower inf_closed_equivalence. Qed.

  (** helpers for proving that n-ary functions preserve chain elements *)
  Fixpoint nfun n :=
    match n with
    | 0 => A
    | S n => A -> nfun n
    end.
  Fixpoint respectful_iter n R S: relation (nfun n) :=
    match n with
    | 0 => S
    | S n => respectful R (respectful_iter n R S)
    end.
  Lemma inf_closed_respectful n f g: inf_closed (fun R => respectful_iter n R R f g).
  Proof.
    induction n=>/=. 
    - exact: (inf_closed_eval1 (t0t1 (hol0 (tuple AR f g)))).
    - apply: inf_closed_all=>/=a. 
      apply: inf_closed_all=>/=a'. 
      apply: inf_closed_impl. cbn. clear=>f g fg; exact: fg.
      exact: IHn. 
  Qed.
  Corollary inf_closed_proper n f: inf_closed (fun R => Proper (respectful_iter n R R) f).
  Proof. apply inf_closed_respectful. Qed.

  Proposition Proper_chain n f:
    (forall R: Chain b, Proper (respectful_iter n `R `R) f -> Proper (respectful_iter n (b `R) (b `R)) f) ->
    forall R: Chain b, Proper (respectful_iter n `R `R) f.
  Proof. exact (tower _ (inf_closed_proper n f)). Qed.

  Definition Proper1_chain f:
    (forall R: Chain b, Proper (`R ==> `R) f -> Proper (b `R ==> b `R) f) ->
    forall R: Chain b, Proper (`R ==> `R) f := Proper_chain 1 f.

  Definition Proper2_chain f:
    (forall R: Chain b, Proper (`R ==> `R ==> `R) f -> Proper (b `R ==> b `R ==> b `R) f) ->
    forall R: Chain b, Proper (`R ==> `R ==> `R) f := Proper_chain 2 f.

  (** symmetry arguments *)

  Section sym.
    
   Context {s} {I: Symmetrical converse b s}.

   Section s.
    Variable R: Chain b.
  
    Lemma Sym_converse: converse `R ≡ `R.
    Proof. exact: invol_chain. Qed.
  
    Lemma Sym_biff x y: b `R x y <-> s `R x y /\ s `R y x.
    Proof. exact (symmetrical_chain (x:=R) x y). Qed.
  
    Lemma Sym_Reflexive_chain: Reflexive (s `R) -> Reflexive (b `R).
    Proof. intros H x. now apply Sym_biff; split. Qed.
  
    Lemma Sym_Transitive_chain: Transitive (s `R) -> Transitive (b `R).
    Proof.
      move=>H x y z /Sym_biff xy /Sym_biff yz. apply/Sym_biff.
      intuition; etransitivity; eauto.
    Qed.
  
    Lemma Sym_respectful_chain n f g:
      respectful_iter n (b `R) (s `R) f g ->
      respectful_iter n (b `R) (s `R) g f ->
      respectful_iter n (b `R) (b `R) f g.
    Proof.
      induction n; cbn; intros H H'.
      - now apply Sym_biff. 
      - intros x y xy. apply IHn. apply H, xy.
        apply H'. apply/Sym_biff. move:xy=>/Sym_biff. tauto.
    Qed.
    
    Corollary Sym_Proper_chain n f: Proper (respectful_iter n (b `R) (s `R)) f -> Proper (respectful_iter n (b `R) (b `R)) f.
    Proof. intro. now apply Sym_respectful_chain. Qed.

   End s.
   
   Proposition Reflexive_symchain:
     (forall R: Chain b, Reflexive `R -> Reflexive (s `R)) ->
     forall R: Chain b, Reflexive `R.
   Proof. intro. apply Reflexive_chain. intros. apply Sym_Reflexive_chain; auto. Qed.  
    
   Proposition Symmetric_symchain:
     (** this one is granted *)
     forall R: Chain b, Symmetric `R.
   Proof. intros. change (`R <= converse `R). now rewrite Sym_converse. Qed.

   Proposition Transitive_symchain:
     (forall R: Chain b, Transitive `R -> Transitive (s `R)) ->
     forall R: Chain b, Transitive `R.
   Proof. intro. apply Transitive_chain. intros. apply Sym_Transitive_chain; auto. Qed.

   Proposition Proper_symchain n f:
     (forall R: Chain b, Proper (respectful_iter n `R `R) f -> Proper (respectful_iter n (b `R) (s `R)) f) ->
     forall R: Chain b, Proper (respectful_iter n `R `R) f.
   Proof. intro. apply Proper_chain. intros. apply Sym_Proper_chain; auto. Qed.
  End sym.

End s.
