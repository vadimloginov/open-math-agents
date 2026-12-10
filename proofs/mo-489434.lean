import OMAStatements.S_mo_489434
import Mathlib

-- Problem: mo-489434
-- Upstream: https://mathoverflow.net/questions/489434
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_489434.main := by
  intro 𝕜 E _ _ _ x y
  exact norm_inner_le_norm x y
