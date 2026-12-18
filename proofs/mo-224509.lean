import OMAStatements.S_mo_224509
import Mathlib

-- Problem: mo-224509
-- Upstream: https://mathoverflow.net/questions/224509
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_224509.main := by
  intro X _
  infer_instance
