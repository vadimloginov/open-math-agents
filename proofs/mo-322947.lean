import OMAStatements.S_mo_322947
import Mathlib

-- Problem: mo-322947
-- Upstream: https://mathoverflow.net/questions/322947
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_322947.main := by
  intro X _ e x
  exact ⟨e.symm_apply_apply x, dist_triangle _ _ _⟩
