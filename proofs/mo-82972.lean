import OMAStatements.S_mo_82972
import Mathlib

-- Problem: mo-82972
-- Upstream: https://mathoverflow.net/questions/82972
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_82972.main := by
  intro a b
  exact le_total a b
