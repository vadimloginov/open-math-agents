import OMAStatements.S_mo_144130
import Mathlib

-- Problem: mo-144130
-- Upstream: https://mathoverflow.net/questions/144130
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_144130.main := by
  intro k inst
  infer_instance
