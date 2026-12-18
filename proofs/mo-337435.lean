import OMAStatements.S_mo_337435
import Mathlib

-- Problem: mo-337435
-- Upstream: https://mathoverflow.net/questions/337435
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_337435.main := by
  intro f x hx
  apply f.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact hx
