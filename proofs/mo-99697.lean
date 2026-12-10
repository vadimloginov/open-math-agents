import OMAStatements.S_mo_99697
import Mathlib

-- Problem: mo-99697
-- Upstream: https://mathoverflow.net/questions/99697
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_99697.main := by
  intro G hG H
  exact H.card_subgroup_dvd_card
