import OMAStatements.S_mo_13322
import Mathlib

-- Problem: mo-13322
-- Upstream: https://mathoverflow.net/questions/13322
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_13322.main := by
  intro K V _ _ _
  constructor
  · intro h
    by_contra hf
    have hinf : Cardinal.aleph0 ≤ Module.rank K V := by
      rw [← not_lt, ← Module.rank_lt_aleph0_iff] at *
      exact hf
    have := rank_lt_rank_dual hinf
    exact absurd h (ne_of_gt this)
  · intro _
    exact (Module.dual_rank_eq (K := K) (V := V)).trans (Cardinal.lift_id _)
