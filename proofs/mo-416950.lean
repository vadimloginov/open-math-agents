import OMAStatements.S_mo_416950
import Mathlib

-- Problem: mo-416950
-- Upstream: https://mathoverflow.net/questions/416950
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory


theorem OMA.solution : type_of% @OMA.S_mo_416950.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C inst x u y f
    refine ⟨⟨Over.mk (f ≫ u.hom), Over.homMk f rfl, rfl, (Category.id_comp f).symm⟩,
      trivial, ?_⟩
    rintro ⟨v, φ, h, hφ⟩ _
    obtain ⟨z, g, rfl⟩ := Over.mk_surjective v
    change z = y at h
    subst y
    rw [eqToHom_refl, Category.id_comp] at hφ
    have hg : f ≫ u.hom = g := by rw [← hφ] ; exact Over.w φ
    subst g
    have he : φ = Over.homMk f rfl := by ext ; exact hφ
    subst φ
    rfl
  · intro C inst x
    exact ⟨yoneda.obj x, fun _ => Equiv.refl _, fun _ _ => rfl⟩
  · intro G inst
    refine ⟨Groupoid.invEquivalence G, fun _ => rfl, ?_⟩
    intro a b f
    change 𝟙 _ ≫ (Groupoid.inv f).op ≫ 𝟙 _ = _
    simp
