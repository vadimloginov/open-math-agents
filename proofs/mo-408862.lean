import OMAStatements.S_mo_408862
import Mathlib

-- Problem: mo-408862
-- Upstream: https://mathoverflow.net/questions/408862
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_408862.main := by
  intro R _ n M h
  exact Matrix.isNilpotent_trace_of_isNilpotent h
