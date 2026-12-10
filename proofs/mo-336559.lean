import OMAStatements.S_mo_336559
import Mathlib

-- Problem: mo-336559
-- Upstream: https://mathoverflow.net/questions/336559
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_336559.main := by
  intro R M N _ _ _ _ _ _ _ f
  exact f.bijective_or_eq_zero.symm
