import OMAStatements.S_mo_232132
import Mathlib

-- Problem: mo-232132
-- Upstream: https://mathoverflow.net/questions/232132
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_232132.main := by
  intro R _ n _ _ A
  exact Matrix.aeval_self_charpoly A
