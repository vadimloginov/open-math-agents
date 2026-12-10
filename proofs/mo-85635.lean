import OMAStatements.S_mo_85635
import Mathlib

-- Problem: mo-85635
-- Upstream: https://mathoverflow.net/questions/85635
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_85635.main := by
  intro a n h
  exact Nat.ModEq.pow_totient h
