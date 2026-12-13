import OMAStatements.S_mo_475192
import Mathlib

-- Problem: mo-475192
-- Upstream: https://mathoverflow.net/questions/475192
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_475192.main := by
  intro k A _ _ _ _
  have h : IsArtinianRing A := isArtinian_of_tower k inferInstance
  exact ⟨h, isNoetherianRing_iff.mpr (isNoetherian_of_tower k inferInstance),
    fun _ hP => hP.isMaximal'⟩
