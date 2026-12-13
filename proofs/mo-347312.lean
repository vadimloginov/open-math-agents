import OMAStatements.S_mo_347312
import Mathlib

-- Problem: mo-347312
-- Upstream: https://mathoverflow.net/questions/347312
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory OMA.S_mo_347312

namespace OMA.Aux_mo_347312

variable (k A : Type) [CommRing k] [CommRing A] [Algebra k A]

noncomputable abbrev pa : SmallCategory (PAObj k A) where
  Hom := PAHom
  id X := ⟨AlgHom.id k _, rfl⟩
  comp f g := ⟨g.hom.comp f.hom, by
    rw [← AlgHom.comp_assoc, g.comm, f.comm]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

noncomputable abbrev cu : SmallCategory (CUObj k A) where
  Hom := CUHom
  id X := ⟨⟨AlgHom.id k _, rfl⟩, rfl⟩
  comp f g := ⟨⟨g.toPA.hom.comp f.toPA.hom, by
    rw [← AlgHom.comp_assoc, g.toPA.comm, f.toPA.comm]⟩, by
    exact (congrArg g.toPA.hom f.map_elem).trans g.map_elem⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end OMA.Aux_mo_347312

open OMA.Aux_mo_347312

theorem OMA.solution : type_of% @OMA.S_mo_347312.main := by
  intro k _ A _ _
  constructor
  · let _ := pa k A
    let _ := cu k A
    let F : CUObj k A ⥤ PAObj k A :=
      { obj := CUObj.base
        map := fun f => CUHom.toPA f
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    refine ⟨pa k A, cu k A, F, fun _ => rfl, ?_⟩
    intro X Y f g h
    change CUHom X Y at f g
    change f.toPA = g.toPA at h
    cases f
    cases g
    cases h
    rfl
  · intro X Y f
    rw [← f.map_elem]
    exact DFunLike.congr_fun f.toPA.comm X.elem
