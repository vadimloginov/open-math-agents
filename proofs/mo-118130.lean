import OMAStatements.S_mo_118130
import Mathlib

-- Problem: mo-118130
-- Upstream: https://mathoverflow.net/questions/118130
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_118130.main := by
  intro α _ μ f hf hi
  exact MeasureTheory.integral_eq_zero_iff_of_nonneg hf hi
