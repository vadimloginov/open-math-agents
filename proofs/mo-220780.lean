import OMAStatements.S_mo_220780
import Mathlib

-- Problem: mo-220780
-- Upstream: https://mathoverflow.net/questions/220780
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_220780.main := by
  intro D _ products equalizers
  exact CategoryTheory.Limits.has_limits_of_hasEqualizers_and_products
