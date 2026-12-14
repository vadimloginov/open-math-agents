import OMAStatements.S_mo_269569
import Mathlib

-- Problem: mo-269569
-- Upstream: https://mathoverflow.net/questions/269569
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_269569
open TopologicalSpace Path.Homotopic
noncomputable section

theorem small (n : ℕ) (U : Set (Fin n → ℝ)) (h : IsOpen U) (x : U) :
    Countable (FundamentalGroup U x) := by
  let : SecondCountableTopology (Path x x) :=
    secondCountableTopology_induced _ _ (fun p : Path x x => p.toContinuousMap)
  obtain ⟨s, hs, hd⟩ := SeparableSpace.exists_countable_dense (α := Path x x)
  let := hs.to_subtype
  change Countable (Path.Homotopic.Quotient x x)
  apply Function.Surjective.countable (f := fun p : s => Path.Homotopic.Quotient.mk p.val)
  intro a
  induction a using Path.Homotopic.Quotient.ind with
  | mk p =>
    let F := fun z : Path x x × (unitInterval × unitInterval) =>
      (1 - (z.2.1 : ℝ)) • (p z.2.2).val + (z.2.1 : ℝ) • (z.1 z.2.2).val
    have hc : Continuous F := by unfold F; fun_prop
    have ho := (isClosedMap_fst_of_compactSpace _ (h.isClosed_compl.preimage hc)).isOpen_compl
    have hp : p ∈ (Prod.fst '' (F ⁻¹' Uᶜ))ᶜ := by
      rintro ⟨⟨q,t,u⟩, hn, rfl⟩
      apply hn
      change (1 - (t : ℝ)) • (q u).val + (t : ℝ) • (q u).val ∈ U
      rw [← add_smul, sub_add_cancel, one_smul]
      exact (q u).property
    obtain ⟨q, hq, hqs⟩ := hd.inter_open_nonempty _ ho ⟨p,hp⟩
    refine ⟨⟨q,hqs⟩, Eq.symm (Path.Homotopic.Quotient.eq.mpr ?_)⟩
    have hm (z : unitInterval × unitInterval) : F (q,z) ∈ U := by
      by_contra hn
      exact hq ⟨(q,z),hn,rfl⟩
    refine ⟨{ toFun := fun z => ⟨F (q,z),hm z⟩
              continuous_toFun := (hc.comp (continuous_const.prodMk continuous_id)).subtype_mk _
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · intro u; apply Subtype.ext; simp [F]
    · intro u; apply Subtype.ext; simp [F]
    · intro t u hu
      apply Subtype.ext
      change (1 - (t : ℝ)) • (p u).val + (t : ℝ) • (q u).val = (p u).val
      rcases hu with rfl | hu
      · simp [← add_smul]
      · change u = 1 at hu
        subst u
        simp [← add_smul]

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def pair (x : X) (y : Y) :
    FundamentalGroup X x × FundamentalGroup Y y ≃* FundamentalGroup (X × Y) (x,y) where
  toFun p := prod p.1 p.2
  invFun p := (projLeft p, projRight p)
  left_inv _ := Prod.ext (projLeft_prod _ _) (projRight_prod _ _)
  right_inv p := prod_projLeft_projRight p
  map_mul' p q := (comp_prod_eq_prod_comp q.1 q.2 p.1 p.2).symm

theorem back (f : C(X,Y)) (g : C(Y,X)) (h : Function.LeftInverse g f)
    (x : X) (y : Y) (a : f x = y) (b : g y = x) (p : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq g b (FundamentalGroup.mapOfEq f a p) = p := by
  rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply,
    Path.Homotopic.Quotient.map_cast, Path.Homotopic.Quotient.cast_cast,
    ← Path.Homotopic.Quotient.map_comp]
  change (p.toPath.map (g.comp f)).cast (h x).symm (h x).symm = p.toPath
  generalize he : p.toPath = q
  induction q using Path.Homotopic.Quotient.ind with
  | mk r =>
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    congr 1
    ext t
    exact h (r t)

def transport (e : X ≃ₜ Y) (x : X) : FundamentalGroup X x ≃* FundamentalGroup Y (e x) :=
  let f : C(X,Y) := ⟨e,e.continuous⟩
  let g : C(Y,X) := ⟨e.symm,e.symm.continuous⟩
  MonoidHom.toMulEquiv (FundamentalGroup.mapOfEq f (rfl : f x = e x))
    (FundamentalGroup.mapOfEq g (show g (e x) = x from e.symm_apply_apply x))
    (MonoidHom.ext (back f g e.left_inv x (e x) rfl (e.symm_apply_apply x)))
    (MonoidHom.ext (back g f e.right_inv (e x) x (e.symm_apply_apply x) rfl))

abbrev R (n : ℕ) := Fin n → ℝ

theorem product (m k : ℕ) (U : Set (R m)) (V : Set (R k))
    (hu : IsOpen U) (hv : IsOpen V) (x : U) (y : V) :
    ∃ W : Set (R (m+k)), IsOpen W ∧ ∃ w : W,
      Nonempty (FundamentalGroup W w ≃* FundamentalGroup U x × FundamentalGroup V y) := by
  let e : R m × R k ≃ₜ R (m+k) :=
    Homeomorph.sumArrowHomeomorphProdArrow.symm.trans
      (Homeomorph.piCongrLeft (Y := fun _ => ℝ) finSumFinEquiv)
  let d := (Homeomorph.Set.prod U V).symm.trans (e.image (U ×ˢ V))
  exact ⟨_, e.isOpenMap _ (hu.prod hv), d (x,y),
    ⟨((pair x y).trans (transport d (x,y))).symm⟩⟩

theorem trivialSpace (n : ℕ) : ∃ U : Set (R n), IsOpen U ∧ ∃ x : U,
    Subsingleton (FundamentalGroup U x) := by
  let e := (Homeomorph.Set.univ (R n)).symm
  exact ⟨_, isOpen_univ, e 0, (transport e 0).symm.injective.subsingleton⟩

theorem grow (n : ℕ) (U : Set (R n)) (hu : IsOpen U) (x : U) :
    ∃ V : Set (R (n+1)), IsOpen V ∧ ∃ y : V,
      Nonempty (FundamentalGroup U x ≃* FundamentalGroup V y) := by
  obtain ⟨T,ht,t,hs⟩ := trivialSpace 1
  obtain ⟨V,hv,y,⟨d⟩⟩ := product n 1 U T hu ht x t
  let _ : Unique (FundamentalGroup T t) := ⟨⟨1⟩, fun _ => Subsingleton.elim _ _⟩
  exact ⟨V,hv,y,⟨(d.trans MulEquiv.prodUnique).symm⟩⟩

theorem cyclic : ∃ U : Set (R 2), IsOpen U ∧ ∃ x : U,
    Nonempty (FundamentalGroup U x ≃* Multiplicative ℤ) := by
  obtain ⟨l⟩ : Nonempty (ℂ ≃L[ℝ] R 2) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp [R])
  let e := l.toHomeomorph
  let U := {z : ℂ | z ≠ 0}
  let x : U := ⟨Complex.exp 0, Complex.exp_ne_zero _⟩
  let a := 2 * (Real.pi : ℂ) * Complex.I
  have ha : a ≠ 0 := by simp [a, Real.pi_ne_zero, Complex.I_ne_zero]
  have hi : Infinite (AddSubgroup.zmultiples a) := by
    exact Infinite.of_injective (fun n : ℤ => (⟨n • a, (AddSubgroup.zmultiples a).zsmul_mem (AddSubgroup.mem_zmultiples a) n⟩ :
      AddSubgroup.zmultiples a)) (fun _ _ h =>
        (smul_left_injective ℤ ha) (congrArg Subtype.val h))
  let d : ℤ ≃+ AddSubgroup.zmultiples a := intCyclicAddEquiv
  let c := Complex.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv (x := x) ⟨0,rfl⟩
  refine ⟨_, e.isOpenMap U (isOpen_ne_fun continuous_id continuous_const),
    e.image U x, ⟨(transport (e.image U) x).symm.trans ?_⟩⟩
  exact c.trans (MulOpposite.opMulEquiv.symm.trans (AddEquiv.toMultiplicative d.symm))

end
end OMA.Aux_mo_269569

open OMA.Aux_mo_269569

theorem OMA.solution : type_of% @OMA.S_mo_269569.main := by
  refine ⟨small, ?_, grow, product, trivialSpace 3, ?_, ?_⟩
  · intro U hu x
    have := small 4 U hu x
    exact ⟨fun e => not_countable (α := ℝ) (e.surjective.countable)⟩
  · obtain ⟨U,hu,x,⟨c⟩⟩ := cyclic
    obtain ⟨V,hv,y,⟨d⟩⟩ := grow 2 U hu x
    exact ⟨V,hv,y,⟨d.symm.trans c⟩⟩
  · obtain ⟨U,hu,x,⟨c⟩⟩ := cyclic
    obtain ⟨W,hw,w,⟨d⟩⟩ := product 2 2 U U hu hu x x
    exact ⟨W,hw,w,⟨d.trans (MulEquiv.prodCongr c c)⟩⟩
