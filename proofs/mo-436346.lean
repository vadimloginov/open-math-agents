import OMAStatements.S_mo_436346
import Mathlib

-- Problem: mo-436346
-- Upstream: https://mathoverflow.net/questions/436346
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_436346.main := fun R _ _ => Ideal.exists_maximal R
