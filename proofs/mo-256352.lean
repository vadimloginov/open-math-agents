import OMAStatements.S_mo_256352
import Mathlib

-- Problem: mo-256352
-- Upstream: https://mathoverflow.net/questions/256352
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_256352.main := by
  intro G _ H
  exact H.card_mul_index
