import OMAStatements.S_mo_434864
import Mathlib

-- Problem: mo-434864
-- Upstream: https://mathoverflow.net/questions/434864
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_434864.main := by
  intro N _ χ _ hχ
  exact χ.LFunction_apply_one_ne_zero hχ
