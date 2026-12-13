import OMAStatements.S_mo_497319
import Mathlib

-- Problem: mo-497319
-- Upstream: https://mathoverflow.net/questions/497319
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_497319.main := by
  intro a
  by_cases ha : ℵ₀ ≤ a
  · simp [ha, Cardinal.add_eq_self ha, Cardinal.power_self_eq ha]
  obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp (lt_of_not_ge ha)
  simp only [ha, or_false, Cardinal.power_natCast]
  norm_cast
  by_cases hn : n = 0
  · simp [hn]
  · rw [pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) hn]
    omega
