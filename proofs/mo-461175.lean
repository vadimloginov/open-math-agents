import OMAStatements.S_mo_461175
import Mathlib

-- Problem: mo-461175
-- Upstream: https://mathoverflow.net/questions/461175
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_461175.main := by
  intro α E _ _ _ μ F f bound hF hb hdom ht
  exact MeasureTheory.tendsto_integral_of_dominated_convergence bound hF hb hdom ht
