import OMAStatements.S_mo_405499
import Mathlib

-- Problem: mo-405499
-- Upstream: https://mathoverflow.net/questions/405499
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_405499.main := by
  intro f hf h
  exact hf.comp (continuous_id.add continuous_const)
