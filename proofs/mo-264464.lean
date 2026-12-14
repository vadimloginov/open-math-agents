import OMAStatements.S_mo_264464
import Mathlib

-- Problem: mo-264464
-- Upstream: https://mathoverflow.net/questions/264464
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_264464.main := by
  intro N _ χ s h hs
  exact χ.LFunction_ne_zero_of_one_le_re h hs
