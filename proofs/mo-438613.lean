import OMAStatements.S_mo_438613
import Mathlib

-- Problem: mo-438613
-- Upstream: https://mathoverflow.net/questions/438613
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_438613.main := by
  intro a b c
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), add_assoc]
