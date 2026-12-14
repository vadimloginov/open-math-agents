import OMAStatements.S_mo_432542
import Mathlib

-- Problem: mo-432542
-- Upstream: https://mathoverflow.net/questions/432542
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_432542.main := by
  intro C _ I h
  obtain ⟨hi⟩ := h
  refine ⟨Limits.IsInitial.ofUniqueHom (fun Y => ⟨hi.to Y.X, hi.hom_ext _ _⟩) ?_⟩
  intro Y f
  exact Idempotents.Karoubi.hom_ext _ _ (hi.hom_ext _ _)
