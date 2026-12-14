import OMAStatements.S_mo_395689
import Mathlib

-- Problem: mo-395689
-- Upstream: https://mathoverflow.net/questions/395689
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_395689.main := by
  intro K _ _
  infer_instance
