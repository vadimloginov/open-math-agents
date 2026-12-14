import OMAStatements.S_mo_415486
import Mathlib

-- Problem: mo-415486
-- Upstream: https://mathoverflow.net/questions/415486
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_415486.main := by
  intro L inst
  infer_instance
