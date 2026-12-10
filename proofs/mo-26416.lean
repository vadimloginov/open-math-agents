import OMAStatements.S_mo_26416
import Mathlib

-- Problem: mo-26416
-- Upstream: https://mathoverflow.net/questions/26416
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_26416.main := by
  intro ι X _ h
  infer_instance
