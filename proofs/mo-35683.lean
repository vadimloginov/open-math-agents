import OMAStatements.S_mo_35683
import Mathlib

-- Problem: mo-35683
-- Upstream: https://mathoverflow.net/questions/35683
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_35683.main := by
  intro C inst F X c f Y φ
  refine ⟨rfl, ?_⟩
  intro Z u h e
  have p : (F.map h).toFunctor.obj Y.fiber = (F.map u.base).toFunctor.obj X.fiber := by
    rw [← e, F.map_comp]
    rfl
  refine ⟨⟨h, eqToHom p ≫ u.fiber⟩, ⟨rfl, ?_⟩, ?_⟩
  · apply Grothendieck.ext _ _ e
    simp [φ, Y]
    erw [eqToHom_trans_assoc, eqToHom_trans_assoc]
    simp
  · rintro v ⟨hv, he⟩
    change v.base = h at hv
    subst h
    refine Grothendieck.ext _ _ ?_ ?_
    · rfl
    have q := Grothendieck.congr he.symm
    rw [q]
    simp [φ, Y]
    erw [eqToHom_trans_assoc, eqToHom_trans_assoc]
    simp
