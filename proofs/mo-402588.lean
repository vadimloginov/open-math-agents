import OMAStatements.S_mo_402588
import Mathlib

-- Problem: mo-402588
-- Upstream: https://mathoverflow.net/questions/402588
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_402588.main := by
  intro G A _ _ a ha
  exact ha.range_finite
