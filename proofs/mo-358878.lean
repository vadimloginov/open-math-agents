import OMAStatements.S_mo_358878
import Mathlib

-- Problem: mo-358878
-- Upstream: https://mathoverflow.net/questions/358878
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_358878

open CategoryTheory CategoryTheory.Functor OMA.S_mo_358878

variable {C D : Type*} [Category C] [Category D] {U V : C}

theorem liftMap (q : Over V ⥤ Over U) (i : Over.forget V ≅ q ⋙ Over.forget U) :
    ∃ h : V ⟶ U, Nonempty (Over.map h ≅ q) := by
  let t := Over.mk (𝟙 V)
  let h : V ⟶ U := i.hom.app t ≫ (q.obj t).hom
  have w (a : Over V) : i.hom.app a ≫ (q.obj a).hom = a.hom ≫ h := by
    let k : a ⟶ t := Over.homMk a.hom (Category.comp_id _)
    have n : a.hom ≫ i.hom.app t = i.hom.app a ≫ (q.map k).left :=
      i.hom.naturality k
    exact (congrArg (fun z => i.hom.app a ≫ z) (Over.w (q.map k)).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫ (q.obj t).hom) n.symm).trans
        (Category.assoc _ _ _)))
  refine ⟨h, ⟨NatIso.ofComponents (fun a => Over.isoMk (i.app a) (w a)) ?_⟩⟩
  intro a b f
  apply Over.OverMorphism.ext
  exact i.hom.naturality f

theorem compareSlices (p : D ⥤ Over U) :
    RepresentableOver p ↔ RepresentableOver (p ⋙ Over.forget U) := by
  constructor
  · rintro ⟨a, e, ⟨i⟩⟩
    exact ⟨a.left, e.trans (Over.iteratedSliceEquiv a), ⟨isoWhiskerRight i (Over.forget U)⟩⟩
  · rintro ⟨v, e, ⟨i⟩⟩
    let j : Over.forget v ≅ (e.inverse ⋙ p) ⋙ Over.forget U :=
      isoWhiskerRight e.counitIso.symm (Over.forget v) ≪≫ isoWhiskerLeft e.inverse i
    obtain ⟨h, ⟨k⟩⟩ := liftMap (e.inverse ⋙ p) j
    exact ⟨Over.mk h, e.trans (Over.iteratedSliceEquiv (Over.mk h)).symm,
      ⟨isoWhiskerLeft e.functor k ≪≫ isoWhiskerRight e.unitIso.symm p⟩⟩

end OMA.Aux_mo_358878

theorem OMA.solution : type_of% @OMA.S_mo_358878.main := by
  intro S X Y _ _ _ _ f
  constructor
  · intro h U y
    exact (OMA.Aux_mo_358878.compareSlices _).mp (h U y)
  · intro h U y
    exact (OMA.Aux_mo_358878.compareSlices _).mpr (h U y)
