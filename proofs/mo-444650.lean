import OMAStatements.S_mo_444650
import Mathlib

-- Problem: mo-444650
-- Upstream: https://mathoverflow.net/questions/444650
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open Polynomial OMA.S_mo_444650 in
theorem OMA.solution : type_of% @OMA.S_mo_444650.main := by
  intro g t x y
  simp only [plq, pl, eval_sub, eval_mul, eval_add, derivative_sub, derivative_mul]
  ring
