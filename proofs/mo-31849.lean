import OMAStatements.S_mo_31849
import Mathlib

-- Problem: mo-31849
-- Upstream: https://mathoverflow.net/questions/31849
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_31849.main := by
  intro a b f f' hderiv hint
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
