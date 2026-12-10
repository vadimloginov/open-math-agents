import OMAStatements.S_mo_21782
import Mathlib

-- Problem: mo-21782
-- Upstream: https://mathoverflow.net/questions/21782
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_21782.main := by
  intro m n h
  exact ⟨ZMod.chineseRemainder h⟩
