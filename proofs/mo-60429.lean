import OMAStatements.S_mo_60429
import Mathlib

-- Problem: mo-60429
-- Upstream: https://mathoverflow.net/questions/60429
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_60429.main := by
  intro a n h
  exact Nat.ModEq.pow_totient h
