import OMAStatements.S_mo_410498
import Mathlib

-- Problem: mo-410498
-- Upstream: https://mathoverflow.net/questions/410498
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_410498.main := by
  intro α _ μ f hf
  exact MeasureTheory.lintegral_liminf_le hf
