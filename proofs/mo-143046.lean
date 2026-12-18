import OMAStatements.S_mo_143046
import Mathlib

-- Problem: mo-143046
-- Upstream: https://mathoverflow.net/questions/143046
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_143046.main := by
  intro s
  exact convex_convexHull ℝ s
