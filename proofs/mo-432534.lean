import OMAStatements.S_mo_432534
import Mathlib

-- Problem: mo-432534
-- Upstream: https://mathoverflow.net/questions/432534
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory


namespace OMA.Aux_mo_432534

theorem over_eq {C : Type} [SmallCategory C] {d : C} (U V : Over d)
    (e : U.left = V.left) (w : U.hom = eqToHom e ≫ V.hom) : U = V := by
  obtain ⟨x, ⟨⟨⟩⟩, f⟩ := U
  obtain ⟨y, ⟨⟨⟩⟩, g⟩ := V
  change x = y at e
  subst y
  change f = 𝟙 x ≫ g at w
  rw [Category.id_comp] at w
  subst g
  rfl

end OMA.Aux_mo_432534

theorem OMA.solution : type_of% @OMA.S_mo_432534.main := by
  intro C inst c d
  let T := Over.mk (𝟙 c)
  let inv : _ → (c ⟶ d) := fun H : {H : Over c ⥤ Over d // H ⋙ Over.forget d = Over.forget c} =>
    eqToHom (Functor.congr_obj H.property T).symm ≫ (H.val.obj T).hom
  constructor
  · apply Function.LeftInverse.injective (g := inv)
    intro f
    change 𝟙 c ≫ 𝟙 c ≫ f = f
    simp
  · rintro ⟨H, h⟩
    refine ⟨inv ⟨H, h⟩, Subtype.ext ?_⟩
    symm
    refine CategoryTheory.Functor.ext ?_ ?_
    · intro X
      apply OMA.Aux_mo_432534.over_eq _ _ (Functor.congr_obj h X)
      let a : X ⟶ T := Over.homMk X.hom (Category.comp_id _)
      have p := Over.w (H.map a)
      have q : (H.map a).left = eqToHom (Functor.congr_obj h X) ≫
          X.hom ≫ eqToHom (Functor.congr_obj h T).symm := Functor.congr_hom h a
      erw [q, Category.assoc, Category.assoc] at p
      exact p.symm
    · intro X Y a
      apply Over.OverMorphism.ext
      simp only [Over.comp_left, Over.eqToHom_left]
      exact Functor.congr_hom h a
