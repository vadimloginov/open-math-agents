import OMAStatements.S_mo_336494
import Mathlib

-- Problem: mo-336494
-- Upstream: https://mathoverflow.net/questions/336494
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_336494.main := by
  intro a b p q ha hb hpq
  exact Real.young_inequality_of_nonneg ha hb hpq
