import OMAStatements.S_mo_50033
import Mathlib

-- Problem: mo-50033
-- Upstream: https://mathoverflow.net/questions/50033
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_50033.main := by
  intro G X _ _ _ _ _
  exact MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
