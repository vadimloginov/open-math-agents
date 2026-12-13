import OMAStatements.S_mo_308510
import Mathlib

-- Problem: mo-308510
-- Upstream: https://mathoverflow.net/questions/308510
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_308510.main := by
  intro C _ _ X Y
  exact (inferInstance : Quiver.IsThin C) X Y
