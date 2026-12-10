import OMAStatements.S_mo_387047
import Mathlib

-- Problem: mo-387047
-- Upstream: https://mathoverflow.net/questions/387047
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_387047.main := by
  intro d h0 hd
  exact Pell.exists_of_not_isSquare h0 hd
