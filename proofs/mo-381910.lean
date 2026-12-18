import OMAStatements.S_mo_381910
import Mathlib

-- Problem: mo-381910
-- Upstream: https://mathoverflow.net/questions/381910
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_381910.main := by
  intro α E _ _ f g
  exact norm_add_le f g
