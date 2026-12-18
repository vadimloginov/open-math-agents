import OMAStatements.S_mo_385777
import Mathlib

-- Problem: mo-385777
-- Upstream: https://mathoverflow.net/questions/385777
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_385777.main := by
  intro E _ _ f x
  exact f.le_opNorm x
