import OMAStatements.S_mo_434583
import Mathlib

-- Problem: mo-434583
-- Upstream: https://mathoverflow.net/questions/434583
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_434583.main := by
  intro N _ χ hχ
  exact χ.LFunction_apply_one_ne_zero hχ
