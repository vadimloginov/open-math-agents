import OMAStatements.S_mo_270497
import Mathlib

-- Problem: mo-270497
-- Upstream: https://mathoverflow.net/questions/270497
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_270497.main := by
  constructor
  · intro G _ _
    apply Group.exponent_dvd_card
  · intro G _ _
    rw [IsCyclic.iff_exponent_eq_card, Nat.card_eq_fintype_card]
