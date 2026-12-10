import OMAStatements.S_mo_32149
import Mathlib

-- Problem: mo-32149
-- Upstream: https://mathoverflow.net/questions/32149
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_32149.main := by
  intro α _ μ f hf
  exact MeasureTheory.lintegral_liminf_le hf
