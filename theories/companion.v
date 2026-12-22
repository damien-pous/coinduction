(** * Abstract theory of coinduction 

  See
  Coinduction All the Way Up. Damien Pous. In Proc. LICS, 2016.
  http://dx.doi.org/10.1145/2933575.2934564
  https://hal.archives-ouvertes.fr/hal-01259622/document

*)

From PartialOrders Require Export lattice.
Require Export lattice.
Require tower.          (* for the alternative definition of the companion *)
From Stdlib Require Classical.      (* only for distributivity of the companion *)
Set Implicit Arguments.

(** * Knaster-Tarski and compatibility  *)

(** ** compatible functions *)
Abbreviation compat b f := (f ∘ b <= b ∘ f) (only parsing).

Section s1.
 Context {X: supCL.type}.
 
 Variable b: mon X.
 Implicit Types f g: mon X.
 
 (** compositionality properties of compatibility *)
 Lemma compat_id: compat b types_id.
 Proof. done. Qed.
 
 Lemma compat_comp f g: compat b f -> compat b g -> compat b (f ∘ g).
 Proof.
   intros Hf Hg.
   rewrite -compA Hg.
   rewrite compA Hf.
   by rewrite compA. 
 Qed.

 Lemma compat_b: compat b b.
 Proof. done. Qed.

 Lemma compat_const y: y <= b y -> compat b (const y).
 Proof. by move=>??. Qed. 
 
 Lemma compat_sup (P: mon X -> Prop):
   (forall f, P f -> compat b f) -> compat b (sup P).
 Proof.
   intros H x.
   change (isup P (fun f => f (b x)) <= b (isup P (fun f => f x))).
   rewrite isup_spec=>f Pf/=. 
   rewrite ->(H _ Pf x). apply b.
   etransitivity. 2: apply: leq_isup.
   by rewrite/=/types_id. done.
 Qed.

 (** ** companion *)

 (** the companion is the largest compatible function *)
 Definition t: mon X := locked (sup (fun f => compat b f)).

 Lemma leq_t f: compat b f -> f <= t.
 Proof. intro. unlock t. exact/leq_sup. Qed.

 Lemma compat_t: compat b t.
 Proof. unlock t. exact/compat_sup. Qed.
 
 
 (** ** Knaster Tarski *)

 (** we will show that [t bot] is the greatest fixpoint of [b] (Theorem 3.3), 
     whence the following definition *)
 Definition gfp := t bot. 

 (** [gfp] is a post-fixpoint *)
 Proposition gfp_pfp: gfp <= b gfp.
 Proof.
   transitivity (t (b bot)).
   apply: monotone. exact: geq_bot. exact:compat_t.
 Qed.
   
 (** and actually the greatest one *)
 Proposition leq_gfp y: y <= b y -> y <= gfp.
 Proof.
   move=>H. suff: (const y: mon X) <= t. exact. 
   apply: leq_t. exact/compat_const.
 Qed.

 (** thus a fixpoint, as in Knaster-Tarski's proof *)
 Theorem gfp_fp: gfp ≡ b gfp.
 Proof.
   rewrite is_gfp_fixpoint//.
   split. exact/gfp_pfp. exact/leq_gfp.
 Qed.

 (** more properties about [t] (Lemma 3.2) *)
 Lemma id_t: @types_id X <= t.
 Proof. apply leq_t, compat_id. Qed.

 Lemma b_t: b <= t.
 Proof. apply leq_t, compat_b. Qed.
 
 Lemma tt_t: t ∘ t <= t.
 Proof. apply leq_t, compat_comp; apply compat_t. Qed.
 
 Lemma ft_t f: f <= t -> f ∘ t <= t.
 Proof. move=>->. exact/tt_t. Qed.

 Lemma t_idem: t ∘ t ≡ t.
 Proof. apply: antisym. exact/tt_t. by rewrite -{2}id_t. Qed.

 (** 'guarded companion', convenient later for expressing the [coinduction] and [accumulate] rules *)
 Definition bt: mon X := b ∘ t.

 Lemma bt_t: bt <= t.
 Proof. apply ft_t, b_t. Qed.

 Lemma fbt_bt {f}: f <= t -> f∘bt <= bt.
 Proof. intro H. rewrite H compA. rewrite ->compat_t. by rewrite -compA tt_t. Qed.
   
 (** to sum up: [gfp = t bot = t gfp <= t x] *)
 (** Corollary 3.4 *)
 Corollary t_gfp: t gfp ≡ gfp.
 Proof. apply: t_idem. Qed.

 Corollary gfp_t x: gfp <= t x.
 Proof. apply t. exact/geq_bot. Qed.

 Corollary gfp_bt x: gfp <= bt x.
 Proof. by rewrite gfp_pfp (gfp_t x). Qed.

 Lemma leq_f_ft f: f <=_(X->X) f ∘ t.
 Proof. by rewrite <-id_t. Qed.
 Lemma leq_f_tf f: f <=_(X->X) t ∘ f.
 Proof. by rewrite <-id_t. Qed.
 
End s1.

Section s2.
 Context {X: supCL.type}.

 (** [gfp] is monotone, as a function from [mon X] to [X] *)
 Instance gfp_leq: Proper (leq ==> leq) (gfp (X := X)).
 Proof. intros b b' Hb. apply leq_gfp. rewrite {1}gfp_fp. exact: Hb. Qed.
 Instance gfp_eqv: Proper (eqv ==> eqv) (gfp (X := X)) := op_leq_eqv_1.
 (** [t] respects equality as a function from [mon X] to [mon X] 
     (be careful: [t] is not monotone from [mon X] to [mon X]) *)
 Instance t_eqv: Proper (eqv ==> eqv) (t (X:=X)).
 Proof.
   assert (E: Proper (eqv ==> leq) (t (X:=X))). 
   { intros f g fg. apply leq_t. rewrite <-fg. apply compat_t. }
   intros f g fg. apply antisym; apply E. apply fg. symmetry. apply fg.
 Qed.
 
 Variable b: mon X.

 (** [t] is intended to be used as an up-to technique, to play with 
     [b' = b ° t] rather than just [b].
    The following proposition (Equation 11) shows that we would not get
    anything new by iterating this idea. *)
 Abbreviation bt := (bt b).
 Abbreviation t' := (t bt).
 Abbreviation t := (t b).
 Proposition stagnate_t: t ≡ t'.
 Proof.
   apply: antisym'. apply leq_t. by rewrite compA compat_t. 
   intro E. apply leq_t.
   rewrite /bt{2}(leq_f_ft b b) compat_t -compA.
   by rewrite {1}E tt_t.
 Qed.

 (** as a corollary, [b'] is a valid enhancement of [b] (Theorem 3.6) *)
 Corollary enhanced_gfp: gfp b ≡ gfp bt.
 Proof. exact/stagnate_t. Qed.

 (** and we get a unique enhanced coinduction principle *)
 Corollary coinduction x: x <= bt x -> x <= gfp b.
 Proof. intro. rewrite enhanced_gfp. exact/leq_gfp. Qed. 

End s2.
 
(** * Compatibility up-to: second order reasoning *)

Section s3.
 Context {X: supCL.type}.
 Variable b: mon X.
 Implicit Types f g: mon X.
 
 (** a function whose post-fixpoints are the compatible functions (Definition 6.1) *)
 Program Definition B: mon (mon X) :=
   locked (mfun g => sup (fun f => f ∘ b <= b ∘ g)).
 Next Obligation. move=>g g' Hg. apply: sup_leq=>//f Hf. by rewrite Hf Hg. Qed.

 (** Lemma 6.2 *)
 Lemma B_spec f g: f <= B g <-> f ∘ b <= b ∘ g.
 Proof.
   unlock B. 
   split=>H. rewrite H=>x/=. rewrite isup_spec=>h Hh.
   apply: Hh. exact/leq_sup. 
 Qed.                           (* TOFIX: super long Qed *)
 Lemma Bfb f: B f ∘ b <= b ∘ f.
 Proof. exact/B_spec. Qed.

 (** the companion of [b] is the greatest fixpoint of [B] *)
 Theorem companion_gfp: t b ≡ gfp B.
 Proof.
  apply: antisym.
   apply: leq_gfp. rewrite B_spec. exact/compat_t.
   apply: leq_t. rewrite -B_spec. exact/gfp_pfp.
 Qed.

 (** [T] is the companion of [B] *)
 Definition T := t B.
 Definition bT f := b ∘ T f.
 Abbreviation t := (t b).
 Abbreviation bt := (bt b).

 (** corresponding second-order coinduction principle *)
 Corollary Coinduction f: f ∘ b <= bT f -> f <= t.
 Proof. unfold bT. rewrite -B_spec companion_gfp. exact/coinduction. Qed.

 
 (** ** properties of the second order companion (Proposition 6.4) *)
 
 (** the squaring function is compatible for [B] (Lemma 6.3) *)
 Program Definition csquare: mon (mon X) := mfun f: mon X => f ∘ f: mon X.
 Next Obligation. intros ???. exact/types_comp_leq. Qed.
 Lemma compat_csquare: compat B csquare.
 Proof.
   intro f. apply B_spec. change (B f ∘ B f ∘ b <= b ∘ f ∘ f).
   rewrite -compA Bfb. 
   by rewrite compA Bfb.
 Qed.

 (** so is the constant-to-identity function *)
 Lemma compat_constid: @const (mon X) _ (@types_id X) ∘ B <= B ∘ @const (mon X) _ (@types_id X).
 Proof. intro f. now apply B_spec. Qed.
 
 (** thus [T f] is always an idempotent function  *)
 Proposition TT_T f: T f ∘ T f <= T f.
 Proof. exact: (ft_t _ (leq_t _ _ compat_csquare)). Qed.
 Proposition id_T f: @types_id X <= T f.
 Proof. exact: (ft_t _ (leq_t _ _ compat_constid)). Qed.
 Corollary T_idem f: T f ∘ T f ≡ T f.
 Proof. apply: antisym. apply: TT_T. by rewrite -{2}id_T. Qed.

 (** [T f] always contains [f], [t], [b], and [gfp b] *)
 Lemma f_Tf f: f <= T f.
 Proof. exact/id_t. Qed.
 Lemma t_T f: t <= T f.
 Proof. rewrite companion_gfp. exact/gfp_t. Qed.
 Lemma bt_bT f: bt <=_(X->X) bT f.
 Proof. rewrite /bt/bT. apply: types_comp_leq=>//. exact/t_T. Qed.
 Lemma b_T f: b <= T f.
 Proof. rewrite (b_t b). exact/t_T. Qed.
 Lemma bT_T f: bT f <= T f.
 Proof. rewrite /bT (b_T f). exact/TT_T. Qed.
 Lemma bt_T f: bt <= T f.
 Proof. rewrite bt_t. exact/t_T. Qed.
 
 Lemma gfp_bT f x: gfp b <= bT f x.
 Proof. rewrite -(bt_bT f _). exact/gfp_bt. Qed.
 Lemma gfp_T f x: gfp b <= T f x.
 Proof. rewrite -t_T. exact/gfp_t. Qed.

 (** helpers, to extract components out of [T]  *)
 Lemma fT_T_ f g: f <= T g -> f ∘ T g <= T g.
 Proof. move=>->. exact/TT_T. Qed.
 Lemma fTf_Tf f: f ∘ T f <= T f.
 Proof. apply fT_T_, f_Tf. Qed.
 Lemma fT_T f: f <= t -> forall g, f ∘ T g <= T g.
 Proof. intros H g. apply fT_T_. rewrite H. apply t_T. Qed.
 Lemma Tf_T f g: f <= T g -> T g ∘ f <= T g.
 Proof. intros ->. apply TT_T. Qed.
 Lemma Cancel f g x y: f <= T g -> x <= T g y -> f x <= T g y.
 Proof. intros Hf ->. exact/fT_T_. Qed.

 Lemma fbT_bT {f}: f <= t -> forall g, f∘bT g <= bT g.
 Proof. intros H g. rewrite /bT H. by rewrite compA compat_t -compA fT_T. Qed.

 (** [T f R] is always of the shape [t _] *)
 Lemma T_tT f: T f ≡_(X->X) t ∘ T f.
 Proof.
   apply: antisym.
   - intro. exact/id_t.
   - rewrite t_T. exact/TT_T. 
 Qed.
 (** [bt R] is always of the shape [t _] *)
 Lemma bt_tbt: bt ≡_(X->X) t ∘ bt.
 Proof.
   apply: antisym.
   - intro. exact/id_t.
   - exact/fbt_bt.
 Qed.

 (** we can thus transfer universal properties of [t] to [bt], [T], and [bT] 
     (not used yet)
  *)
 Lemma Pt_PTf (P: X -> Prop) (H: forall R, P (t R)) (H': Proper (eqv ==> leq) P): forall f R, P (T f R).
 Proof. intros f R. rewrite (T_tT f _). exact/H. Qed.
 Lemma Pt_Pbt (P: X -> Prop) (H: forall R, P (t R)) (H': Proper (eqv ==> leq) P): forall R, P (bt R).
 Proof. intros R. rewrite (bt_tbt _). exact/H. Qed.
 Lemma Pt_PbTf (P: X -> Prop) (H: forall R, P (t R)) (H': Proper (eqv ==> leq) P): forall f R, P (bT f R).
 Proof. intros f R. rewrite /bT/= (T_tT f _). exact/(Pt_Pbt H H' _). Qed.
 (* TOTHINK: 
    in fact, universal properties of [t] are universal properties of elements of [chain.S] below
  *)

 (** * Parametric coinduction: the accumulation rule  *)
 
 Program Definition xaccumulate y x: mon X :=
   mfun z => isup (fun _:unit => x <= z) (fun _:unit => y).
 Next Obligation.
   move=>z z' Hz. apply: isup_leq=>//.
   by move=>_ ->.
 Qed.

 (** Theorem 10.2 *)
 Theorem accumulate y x: y <= bt (cup x y) -> y <= t x.
 Proof.
   intro H. set (f:=xaccumulate y x).
   have E: y <= f x. exact: leq_isup. 
   suff F: f <= t. by rewrite E.
   apply: Coinduction=>z. rewrite isup_spec=>_ Hxz.
   rewrite H. apply b. apply: Cancel. exact/t_T.
   apply: geq_cup. 
   rewrite Hxz. exact/b_T. 
   rewrite E Hxz. apply: Cancel. exact/f_Tf. exact/b_T.
 Qed.
 
End s3. 

(** * Symmetry arguments *)

Section symmetry.
 (** we use a class to record the involution: this makes it possible to
     find the appropriate involution automativally in concrete examples  *)
 Context {X: CompleteLattice.type} {i: mon X}.
 Implicit Types f g: mon X.
  
 Class Involution := invol: i ∘ i ≡ id.
 Context {I: Involution}.
 
 Lemma invol' x: i (i x) ≡ x.
 Proof. apply: invol. Qed.
 
 Lemma switch x y: i x <= y <-> x <= i y.
 Proof. split; (intro H; apply i in H; now rewrite invol' in H). Qed.

 Lemma Switch f g: i ∘ f <= g <-> f <=_(X->X) i ∘ g.
 Proof. split; (intros H x; apply switch; exact: H). Qed.

 Lemma compat_if_fi (f: mon X): compat i f -> compat f i.
 Proof. intro H; apply Switch. by rewrite compA -H -compA invol. Qed.
  
 (** [b] is assumed to be of the shape [s /\ i s i]  
     we use a class to record such a fact, so that the end-user may use syntactically different definitions and yet be able to declare a function as being of this shape.
  *)

 Context {b s: mon X}.
 Class Sym_from := sym_from: b ≡ cap s (i ∘ s ∘ i).
 Context {H: Sym_from}.
 Abbreviation B := (B b).
 Abbreviation T := (T b).
 Abbreviation t := (t b).
 Abbreviation bt := (bt b).
 Abbreviation bT := (bT b).

 (** [i] is compatible  *)
 Lemma compat_invol: compat b i.
 Proof.
   rewrite sym_from. 
   rewrite o_mcap 2!compA invol.
   rewrite mcap_o -2!compA invol.
   by rewrite capC. 
 Qed.

 (** thus below [t]  *)
 Lemma invol_t: i <= t.
 Proof. apply: leq_t. exact/compat_invol. Qed.

 (** reasoning by symmetry on plain post-fixpoints *)
 Proposition symmetric_pfp x: i x <= x -> x <= s x -> x <= b x.
 Proof.
   intros ix sx. rewrite (sym_from _) mcap. apply: leq_cap=>//. 
   apply switch. rewrite {1}ix. apply switch in ix. by rewrite -ix. 
 Qed. 

 (** reasoning by symmetry at the first level *)
 Proposition by_symmetry x y: i x <= x -> x <= s (t y) -> x <= bt y.
 Proof.
   assert(it: i ∘ t ≡ t). apply: antisym'. 2: by apply Switch.
   apply: ft_t. exact/invol_t. 
   intros Hx Hxy. rewrite ->(sym_from (t y)). rewrite mcap. apply: leq_cap=>//.
   apply switch. rewrite Hx Hxy. by rewrite -> (it y).
 Qed. 

 (** reasoning by symmetry at the second level *)
 Proposition by_Symmetry f g: compat i f -> f ∘ b <= s ∘ (T g) -> f ∘ b <= bT g.
 Proof.
   intros Hf Hfg. apply compat_if_fi in Hf.
   rewrite /bT {2}sym_from.
   rewrite mcap_o. apply: leq_cap=>//.
   change (f ∘ b <= i ∘ (s ∘ i ∘ T g)). apply/Switch=>/=.
   rewrite compA Hf.
   rewrite -compA compat_invol. 
   rewrite compA Hfg. 
   have iT: i <= T g. rewrite {1}invol_t; exact/t_T.
   rewrite {1}iT. rewrite -compA TT_T.
   intro. apply s. apply/switch. exact:(fT_T_ _ _ iT). 
 Qed.

End symmetry.
Arguments Involution {_} _.
Arguments Sym_from {_} _ _ _.

(** obvious instance of [Sym_from] (default) *)
#[export] Instance sym_from_def {X: CompleteLattice.type} {i s: mon X}: Sym_from i (cap s (i ∘ s ∘ i)) s.
Proof. done. Qed.


(** * Proof system *)

Section proof_system.
 Context {X: CompleteLattice.type}.
 
 Variable b: mon X.
 Abbreviation B := (B b).
 Abbreviation T := (T b).
 Abbreviation t := (t b).
 Abbreviation bt := (bt b).

 Lemma rule_init y: y <= t bot -> y <= gfp b.
 Proof. done. Qed.

 Lemma rule_done y x: y <= x -> y <= t x.
 Proof. by rewrite -(id_t _ _). Qed.
 
 Lemma rule_upto f y x: f <= t -> y <= f (t x) -> y <= t x.
 Proof. intros Hf Hy. by rewrite -(ft_t _ Hf _). Qed.
 
 Lemma rule_coind y x: y <= bt (cup x y) -> y <= t x.
 Proof. exact/accumulate. Qed.

End proof_system.


(** * Coincidence of the greatest respectful and the greatest compatible *)

Module respectful.
Section s.
 Context {X: CompleteLattice.type}.

 Variable b: mon X. 
 Abbreviation b' := (cap b types_id).
 Abbreviation t' := (t b').
 Abbreviation B' := (B b').
 Abbreviation T' := (T b').
 Abbreviation B := (B b).
 Abbreviation T := (T b).
 Abbreviation t := (t b).
 
 Lemma b_b't: b <=_(X->X) b' ∘ t.
 Proof. 
   rewrite mcap_o. apply: leq_cap. 
   by rewrite -id_t. exact/b_t.  
 Qed.

 (** Proposition 9.1  *)
 Proposition t_t': t ≡ t'.
 Proof.
   apply: antisym'. 
    apply leq_t. rewrite {1}cap_l. 
    rewrite compat_t. rewrite {1}b_b't. rewrite <-compA. by rewrite tt_t.
   intro E. apply: leq_t. rewrite {1}b_b't. 
   rewrite compA compat_t.
   rewrite E. rewrite -compA tt_t. 
   by rewrite {1}cap_l. 
 Qed.
 
 Proposition bt_b't: b ∘ t ≡ b' ∘ t.
 Proof.
   apply: antisym.
    rewrite {1}b_b't. rewrite <-compA. by rewrite tt_t.
    by rewrite cap_l.
 Qed.

 Lemma B'S_BS: forall S, S=T \/ S=T' -> B' ∘ S ≡ B ∘ S.
 Proof.
   intros S HS g.
   assert (tS: t ∘ S g <= S g). destruct HS as [->| ->].
    exact/fT_T.
    rewrite t_t'. exact/fT_T. 
   assert (St: S g ∘ t <= S g). destruct HS as [->| ->].
    apply Tf_T, t_T. 
    rewrite t_t'. apply Tf_T, t_T. 
   apply from_below. intro f.
   change (f <= B' (S g) <-> f <= B (S g)). rewrite 2!B_spec.
   split; intro H.
   rewrite {1}b_b't. rewrite compA H. rewrite <-compA, St.
   by rewrite cap_l. 
   rewrite {1}cap_l. rewrite H. rewrite {1}b_b't.
   by rewrite -{2}tS. 
 Qed.
                                          
 (** Proposition 9.2  *)
 Proposition T'_T: T' ≡ T.
 Proof.
   apply antisym; apply leq_t.
   transitivity (T' ∘ B ∘ T'). by rewrite -{3}id_t.
   rewrite -compA. rewrite -B'S_BS. by right. 
   rewrite compA. rewrite compat_t. 
   by rewrite -compA tt_t. 
   transitivity (T ∘ B' ∘ T). by rewrite -{3}id_t.
   rewrite -compA. rewrite B'S_BS. by left.
   rewrite compA. rewrite compat_t. 
   by rewrite -compA tt_t. 
 Qed.

 Proposition B'T'_BT: B' ∘ T' ≡ B ∘ T.
 Proof. rewrite T'_T. apply B'S_BS. tauto. Qed.
 
 (* note that B≠B' in general *)

End s.
End respectful.



(** * Characterisation of Hur et al.' function G using the companion *)

Module paco.
Section s.

 Context {X: CompleteLattice.type}. 

 Program Definition g (b: mon X) x: mon X := mfun y => b (cup x y).
 Next Obligation. by move=>??->. Qed.

 Program Definition G b: mon X := mfun x => gfp (g b x).
 Next Obligation.
   move=>?? H. apply: gfp_leq.
   move=>?/=. by rewrite H.
 Qed.

 Variable b: mon X.
 Abbreviation t := (t b).
 Abbreviation bt := (bt b).
 Abbreviation G' := (G bt).
 
 (** Theorem 10.1 *)
 Theorem G_bt: G' ≡ bt.
 Proof.
   apply antisym.
    have E: G' <= t.
     intro x. apply rule_coind. simpl. by rewrite {1}gfp_fp. 
    intro x. simpl. rewrite gfp_fp. simpl. apply b.
    rewrite ->(E x). rewrite -{2}(tt_t b x). apply t.
    apply: geq_cup=>//. exact/id_t. 
   intro. simpl. apply: leq_gfp. simpl. apply b, t. exact/cup_l.
 Qed. 

 Proposition G_upto: G' ≡_(X->X) t ∘ G'. (* i.e., bt = tbt *)
 Proof.
   rewrite G_bt. apply: antisym. intro. exact/id_t.
   by rewrite /bt compA compat_t -compA tt_t.
 Qed.
 
 (* note: tb < bt = tbt < t *)
End s.
End paco.


(** * properties of the companion w.r.t. the final chain *)
Module chain.
Import gfp tower.
Section s.
 Context {X: CompleteLattice.type}. 
 Variable b: mon X.
 Abbreviation t := (t b). 
 Abbreviation C := (C' b).
 Abbreviation Chain := (Chain' b).
 Notation "` x" := (Chain'_elem x) (at level 2).

 (** the greatest fixpoints as defined here and in PartialOrders necessarily coincide *)
 Lemma gfp_tower: companion.gfp b ≡ gfp b.
 Proof.
   apply antisym.
   - apply: gfp_ind. exact/companion.gfp_pfp.
   - apply: companion.leq_gfp. exact/gfp_pfp.
 Qed.

 (** the companion preserves all elements of the final chain  *)
 Lemma t_chain (x: Chain): t `x <= `x.
 Proof. apply: compat_chain. exact/compat_t. Qed.

 (** characterisation of the companion via the final chain *)
 Definition C_ x s := C s /\ x <= s.
 Definition t'_ x := inf (C_ x).
 Lemma t'_mon: Proper (leq ==> leq) t'_.
 Proof.
   intros x y H. apply/iinf_spec=>s [Cs E]. apply:geq_inf.   
   split. assumption. by rewrite H. 
 Qed.
 Definition t' := mk_mon _ t'_mon. 
 Lemma id_t' x: x <= t' x.
 Proof. by apply/iinf_spec=>s [_ ?]. Qed.
 Lemma Ct' x: C (t' x).
 Proof. apply:Cinf. 2: exact/iinf_spec. by move=>//?[]. Qed.
 Lemma compat_t': t' ∘ b <= b ∘ t'.
 Proof.
   move=>x/=. apply: geq_inf. split. 
   apply: Cf'. exact/Ct'. apply b. exact/id_t'. 
 Qed.
 Theorem tt': t ≡ t'.
 Proof.
   apply antisym.
   intro x. rewrite {1}(id_t' x).
   exact/(t_chain (chn' (Ct' x))).
   by apply leq_t, compat_t'.
 Qed.

 (** characterisation of the functions below the companion, via the final chain *)
 Corollary leq_t' f: f <= t <-> forall x: Chain, f `x <= `x.
 Proof.
   split.
   intros E x. rewrite E. exact/t_chain.
   intros H x. rewrite {1}(id_t' x). rewrite (tt' _). exact/(H (chn' (Ct' x))).
 Qed.
 
 Lemma Ct x: C (t x).
 Abort.
 Lemma Ct x: exists tx, C tx /\ tx ≡ t x.
 Proof. exists (t' x). split. apply Ct'. by rewrite (tt' _). Qed.

 Lemma Cflat c: C c -> exists T, T<=C /\ c ≡ iinf T b.
 Proof.
   induction 1 as [c Hc IH|T HT IH].
   exists (eq c). split. now intros ? <-.
   apply antisym. apply: leq_iinf. by intros ? <-.
   by rewrite iinf_eq.
   (* exists (fun t => exists a (A: T a), match IH a A return Prop with ex_intro _ U _ => U t end). *)
 Abort.
 
 Lemma Cflat c: C c -> c ≡ iinf (fun d => C d /\ c <= b d) b.
 Proof.
   intro E. apply antisym. by apply: leq_iinf=>t [_ T].
   induction E as [c Hc IH|T HT IH].
   exact: geq_iinf. 
   apply/H=> c Hc.
   rewrite -(IH c Hc). apply: iinf_leq=>//=. 
   intros d [Hd sbd]. split. assumption.
   rewrite -sbd. by apply H.
 Qed.

 (** * additivity of the companion (assuming classical logic) *)
 
 Import Classical. 
 Lemma choose (P A B: X -> Prop): (forall x, P x -> A x \/ B x) -> (exists x, P x /\ B x) \/ (forall x, P x -> A x).
 Proof.
   intro H. classical_right. intros x Px.
   destruct (H _ Px). assumption. exfalso; eauto. 
 Qed.

 Lemma C_linear x y: C x -> C y -> x <= y \/ y <= x.
 Proof.
   intro Cx. revert y. induction Cx as [x Hx IH|T HT IH]; intros y Hy.
   - pose proof (Cflat Hy) as E.
     set (T t := C t /\ y <= b t) in E. 
     assert (IH': forall y, T y -> x <= y \/ y <= x). intros t Tt. apply IH, Tt. 
     destruct (choose _ _ _ IH') as [[s [Ss sx]]|F].
     right. rewrite E -sx. exact: geq_iinf. 
     left. rewrite E. apply: leq_iinf=> s Ts. by apply b, F.
   - assert (IH': forall a, T a -> y <= a \/ a <= y). intros a' A. specialize (IH _ A _ Hy). tauto. 
     destruct (choose _ _ _ IH') as [[s [Ss sx]]|F].
     left. rewrite -sx. by apply H.
     right. apply/H=>t Tt. by apply F. 
 Qed.

 Lemma tcup x y: t (cup x y) ≡ cup (t x) (t y).
 Proof.
   apply antisym.
   transitivity (t (cup (t' x) (t' y))).
   apply t. apply: cup_leq; exact/id_t'. 
   destruct (C_linear (Ct' x) (Ct' y)) as [xy|yx].
   transitivity (t (t' y)). apply t. exact/cup_spec. 
   rewrite <-(tt' _), (tt_t b y). exact/cup_r. 
   transitivity (t (t' x)). apply t. exact/cup_spec.
   rewrite <-(tt' _), (tt_t b x). exact/cup_l.
   apply: geq_cup; apply t. exact/cup_l. exact/cup_r. 
 Qed.

End s.
End chain.
