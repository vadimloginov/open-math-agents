import OMAStatements.S_mo_365548
import Mathlib

-- Problem: mo-365548
-- Upstream: https://mathoverflow.net/questions/365548
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_365548.main := by
  intro A B _ _ e f g a
  simp
