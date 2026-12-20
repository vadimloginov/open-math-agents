import OMAStatements.S_mo_440051
import Mathlib

-- Problem: mo-440051
-- Upstream: https://mathoverflow.net/questions/440051
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_440051
open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable def dual {C : Type*} [Category C] [MonoidalCategory C]
    [Preadditive C] [MonoidalPreadditive C] {U Z Y B T : C}
    (u : U ≅ 𝟙_ C) [ExactPairing Y B] (s : Z ⊗ B ≅ T) :
    (Y ⟶ Z) ≃+ (U ⟶ T) where
  toFun f := u.hom ≫ η_ Y B ≫ f ▷ B ≫ s.hom
  invFun g := (λ_ Y).inv ≫ (tensorRightHomEquiv (𝟙_ C) Y B Z).symm
    (u.inv ≫ g ≫ s.inv)
  left_inv f := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id,
      tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight]
  right_inv g := by
    let e := tensorRightHomEquiv (𝟙_ C) Y B Z
    let k := u.inv ≫ g ≫ s.inv
    have h : η_ Y B ≫ ((λ_ Y).inv ≫ e.symm k) ▷ B = k := by
      apply e.symm.injective
      rw [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight, Iso.hom_inv_id_assoc]
    dsimp only
    rw [← Category.assoc (η_ Y B), h]
    simp [k]
  map_add' f g := by simp [Preadditive.comp_add, Preadditive.add_comp]

end OMA.Aux_mo_440051

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Abelian
open OMA.S_mo_440051 OMA.Aux_mo_440051

theorem OMA.solution : type_of% @OMA.S_mo_440051.main := by
  intro A ca ab ex dc mc mp U u D pair n s
  refine ⟨fun M => Ext.homAddEquiv.trans
    ((dual (Y := (heart A).obj M) (B := (heart A).obj (D M))
      (Z := ((heart A).obj U)⟦(n : ℤ)⟧) u (s.app _)).trans Ext.homAddEquiv.symm), ?_⟩
  intro M N f g h y
  apply Ext.ext
  simp only [AddEquiv.trans_apply, ← Ext.homAddEquiv_apply, AddEquiv.apply_symm_apply]
  simp only [Ext.homAddEquiv_apply, Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp,
    ShiftedHom.comp_mk₀]
  simp only [← Ext.homAddEquiv_apply, AddEquiv.apply_symm_apply]
  dsimp only [dual, AddEquiv.coe_mk, Equiv.coe_fn_mk, Iso.app]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← Category.assoc (η_ _ _), ← h,
    Category.assoc (η_ _ _), whisker_exchange_assoc, ← s.hom.naturality]
  rfl
