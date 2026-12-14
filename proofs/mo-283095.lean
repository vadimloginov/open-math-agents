import OMAStatements.S_mo_283095
import Mathlib

-- Problem: mo-283095
-- Upstream: https://mathoverflow.net/questions/283095
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_283095.main := by
  intro K inst
  exact ⟨inferInstance, inferInstance⟩
