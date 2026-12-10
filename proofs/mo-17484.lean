import OMAStatements.S_mo_17484
import Mathlib

-- Problem: mo-17484
-- Upstream: https://mathoverflow.net/questions/17484
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_17484.main := by
  intro ι s w z hw hw1 hz
  exact Real.geom_mean_le_arith_mean_weighted s w z hw hw1 hz
