import OMAStatements.S_mo_28636
import Mathlib

-- Problem: mo-28636
-- Upstream: https://mathoverflow.net/questions/28636
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_28636.main := by
  intro D _ d
  let F : (yoneda.obj d).Elementsᵒᵖ ⥤ Over d :=
    { obj := fun X => Over.mk (X.unop.2 : X.unop.1.unop ⟶ d)
      map := fun f => Over.homMk f.unop.val.unop f.unop.property
      map_id := by intro X; rfl
      map_comp := by intros; rfl }
  let G : Over d ⥤ (yoneda.obj d).Elementsᵒᵖ :=
    { obj := fun X => Opposite.op ((yoneda.obj d).elementsMk (Opposite.op X.left) X.hom)
      map := fun f => (CategoryOfElements.homMk _ _ f.left.op (Over.w f)).op
      map_id := by intro X; rfl
      map_comp := by intros; rfl }
  let e : (yoneda.obj d).Elementsᵒᵖ ≌ Over d :=
    { functor := F
      inverse := G
      unitIso := Iso.refl _
      counitIso := Iso.refl _
      functor_unitIso_comp := by intro X; exact Category.id_comp _ }
  exact ⟨e, ⟨Iso.refl _⟩⟩
