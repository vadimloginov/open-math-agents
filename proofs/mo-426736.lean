import OMAStatements.S_mo_426736
import Mathlib

-- Problem: mo-426736
-- Upstream: https://mathoverflow.net/questions/426736
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_426736.main := by
  intro A _ _ f hf x y
  exact PreconnectedSpace.constant inferInstance hf
