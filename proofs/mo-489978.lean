import OMAStatements.S_mo_489978
import Mathlib

-- Problem: mo-489978
-- Upstream: https://mathoverflow.net/questions/489978
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory Limits
namespace OMA.Aux_mo_489978

noncomputable def post {C : Type*} [Category C] [Preadditive C]
    (X : C) {Y Z : C} (e : Y ≅ Z) : (X ⟶ Y) ≃+ (X ⟶ Z) where
  toFun f := f ≫ e.hom
  invFun f := f ≫ e.inv
  left_inv f := by simp
  right_inv f := by simp
  map_add' f g := Preadditive.add_comp _ _ _ _ _ _

noncomputable def combine {C : Type*} [Category C] [HasShift C ℤ]
    (X : C) (a i : ℤ) : X⟦a⟧⟦-i⟧ ≅ X⟦a - i⟧ :=
  (shiftFunctorAdd' C a (-i) (a - i) (sub_eq_add_neg a i).symm).symm.app X

noncomputable def cancelShift {C : Type*} [Category C] [HasShift C ℤ]
    (X : C) (a : ℤ) : X⟦a - a⟧ ≅ X :=
  (shiftFunctorZero' C (a - a) (sub_self a)).app X

open DerivedCategory

lemma vanish {k : Type*} [CommRing k] [HasDerivedCategory (ModuleCat k)]
    (C : CochainComplex (ModuleCat k) ℤ) [C.IsStrictlyGE 0]
    (a i : ℤ) (hi : a < i)
    (f : (singleFunctor (ModuleCat k) 0).obj (ModuleCat.of k k) ⟶
      (Q.obj C)⟦a⟧⟦-i⟧) : f = 0 := by
  have := TStructure.t.isGE_shift (Q.obj C) 0 a (-a) (by omega)
  have := TStructure.t.isGE_shift ((Q.obj C)⟦a⟧) (-a) (-i) (i - a) (by omega)
  exact TStructure.t.zero f 0 (i - a) (by omega)

end OMA.Aux_mo_489978

open OMA.Aux_mo_489978

theorem OMA.solution : type_of% @OMA.S_mo_489978.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S X _ _ _ _ _ _ F G H adj _ _ L g h
    obtain ⟨e⟩ := h
    let a := -(2 * (g : ℤ))
    have := adj.left_adjoint_additive
    let E := fun i : ℤ =>
      (adj.homAddEquiv L ((H.obj L)⟦-i⟧)).trans
        (post L (G.mapIso ((shiftFunctor X (-i)).mapIso e ≪≫ combine (F.obj L) a i) ≪≫
          (G.commShiftIso (a - i)).app (F.obj L)))
    refine ⟨fun i => ⟨E i⟩, ⟨(E a).trans (post L (cancelShift _ a))⟩, ?_⟩
    intro hz i hi f
    apply (E i).injective
    rw [map_zero]
    exact hz (a - i) (sub_neg.mpr hi) _
  · intro k _ _ C _ g
    let a := -(2 * (g : ℤ))
    refine ⟨fun i => ⟨post _ (combine _ a i)⟩, fun i hi =>
      ⟨vanish C a i hi, DerivedCategory.isZero_of_isGE _ 0 _ (sub_neg.mpr hi)⟩,
      ⟨post _ (combine _ a a ≪≫ cancelShift _ a)⟩, ?_⟩
    rw [sub_self]
    exact ⟨(DerivedCategory.homologyFunctorFactors _ 0).app C⟩
  · intro k _ _ G _ g
    let A := Rep.trivial k G k
    let K := groupCohomology.inhomogeneousCochains A
    refine ⟨fun i hi => vanish (K.extend ComplexShape.embeddingUpNat) _ i hi, ?_⟩
    rw [sub_self]
    exact ⟨(DerivedCategory.homologyFunctorFactors _ 0).app _ ≪≫
      K.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) rfl ≪≫
      groupCohomology.H0IsoOfIsTrivial A⟩
  · intro g r hr
    dsimp only
    refine ⟨by omega, by omega, ?_⟩
    let A := Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)
    let x := Multiplicative.ofAdd (1 : ZMod 2)
    have hx : ∀ y, y ∈ Subgroup.zpowers x := by
      intro y
      have h : y = 1 ∨ y = x := by revert y; decide
      rcases h with rfl | rfl
      · exact Subgroup.one_mem _
      · exact Subgroup.mem_zpowers _
    have : NeZero (2 * r) := ⟨by omega⟩
    let S := Rep.FiniteCyclicGroup.normHomCompSub A x
    have hf : S.f = 0 := by
      ext
      simp [S, Rep.FiniteCyclicGroup.normHomCompSub, Rep.norm, Representation.norm, A]
      decide
    have hg : S.g = 0 := by
      ext
      simp [S, Rep.FiniteCyclicGroup.normHomCompSub, Rep.sub_hom, Rep.applyAsHom, A]
    let e : groupCohomology A (2 * r) ≅ ModuleCat.of (ZMod 2) (ZMod 2) :=
      Rep.FiniteCyclicGroup.groupCohomologyIsoEven A x hx _ (even_two_mul r) ≪≫
        (ShortComplex.LeftHomologyData.ofZeros S hf hg).homologyIso
    refine ⟨⟨e⟩, fun hz => ?_⟩
    have h := hz.of_iso e.symm
    exact (not_subsingleton (ZMod 2)) (ModuleCat.isZero_iff_subsingleton.mp h)
