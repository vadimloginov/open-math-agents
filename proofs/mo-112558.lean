import OMAStatements.S_mo_112558
import Mathlib

-- Problem: mo-112558
-- Upstream: https://mathoverflow.net/questions/112558
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_112558.main := by
  intro ι R S _ _ _ A _ i j gi gj hi hj
  exact SetLike.GradedMul.mul_mem hi hj
