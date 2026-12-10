import OMAStatements.S_mo_34120
import Mathlib

-- Problem: mo-34120
-- Upstream: https://mathoverflow.net/questions/34120
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_34120.main := by
  intro G _ _ p _ n h
  exact Sylow.exists_subgroup_card_pow_prime p (by simpa [Nat.card_eq_fintype_card] using h)
