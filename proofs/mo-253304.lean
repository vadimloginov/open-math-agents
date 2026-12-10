import OMAStatements.S_mo_253304
import Mathlib

-- Problem: mo-253304
-- Upstream: https://mathoverflow.net/questions/253304
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_253304.main := by
  intro α f
  exact Function.cantor_surjective f
