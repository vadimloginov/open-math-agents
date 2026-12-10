import OMAStatements.S_mo_67426
import Mathlib

-- Problem: mo-67426
-- Upstream: https://mathoverflow.net/questions/67426
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_67426.main := by
  intro α β _ _ μ ν _ f hf
  exact MeasureTheory.lintegral_prod f hf
