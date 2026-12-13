import OMAStatements.S_mo_420930
import Mathlib

-- Problem: mo-420930
-- Upstream: https://mathoverflow.net/questions/420930
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_420930.main := by
  intro k A B _ _ _ _ _ W
  simp [mul_assoc, mul_add, add_mul]
