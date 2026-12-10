import OMAStatements.S_mo_222923
import Mathlib

-- Problem: mo-222923
-- Upstream: https://mathoverflow.net/questions/222923
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_222923.main := by
  intro R _ _
  infer_instance
