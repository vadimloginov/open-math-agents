import OMAStatements.S_mo_418194
import Mathlib

-- Problem: mo-418194
-- Upstream: https://mathoverflow.net/questions/418194
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_418194.main := by
  intro ι s f g p q hpq
  exact Real.inner_le_Lp_mul_Lq s f g hpq
