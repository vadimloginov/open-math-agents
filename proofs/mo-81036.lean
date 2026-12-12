import OMAStatements.S_mo_81036
import Mathlib

-- Problem: mo-81036
-- Upstream: https://mathoverflow.net/questions/81036
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory


namespace OMA.Aux_mo_81036

variable (C : Type) [Category.{0} C]

abbrev Gen := Σ X Y : C, X ⟶ Y

inductive Rel : FreeMonoid (Gen C) → FreeMonoid (Gen C) → Prop
  | unit (X : C) : Rel (FreeMonoid.of ⟨X, X, 𝟙 X⟩) 1
  | comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
      Rel (FreeMonoid.of ⟨X, Z, f ≫ g⟩)
        (FreeMonoid.of ⟨Y, Z, g⟩ * FreeMonoid.of ⟨X, Y, f⟩)

def eta : C ⥤ SingleObj (PresentedMonoid (Rel C)) where
  obj _ := SingleObj.star _
  map {X Y} f := PresentedMonoid.of (Rel C) ⟨X, Y, f⟩
  map_id X := by
    have h := PresentedMonoid.mk_eq_mk_of_rel (Rel.unit X)
    rw [map_one] at h
    exact h
  map_comp f g := by
    have h := PresentedMonoid.mk_eq_mk_of_rel (Rel.comp f g)
    rw [map_mul] at h
    exact h

end OMA.Aux_mo_81036

open OMA.Aux_mo_81036

theorem OMA.solution : type_of% @OMA.S_mo_81036.main := by
  intro C inst
  refine ⟨PresentedMonoid (Rel C), inferInstance, eta C, ?_⟩
  intro M m F
  let v : Gen C → M := fun a => F.map a.2.2
  have h : ∀ a b, Rel C a b → FreeMonoid.lift v a = FreeMonoid.lift v b := by
    intro a b r
    cases r with
    | unit X =>
      rw [map_one]
      exact F.map_id X
    | comp f g =>
      rw [map_mul]
      exact F.map_comp f g
  refine ⟨PresentedMonoid.lift v h, ?_, ?_⟩
  · intro X Y f
    rfl
  · intro φ hφ
    apply PresentedMonoid.ext (Rel C)
    rintro ⟨X, Y, f⟩
    exact hφ f
