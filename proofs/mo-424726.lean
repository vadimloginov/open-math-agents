import OMAStatements.S_mo_424726
import Mathlib

-- Problem: mo-424726
-- Upstream: https://mathoverflow.net/questions/424726
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_424726.main := by
  have strict : ∀ r s : ℝ, 0 ≤ r → r < s →
      OMA.S_mo_424726.EventuallyLt (OMA.S_mo_424726.beattyFn r)
        (OMA.S_mo_424726.beattyFn s) := by
    intro r s hr hrs
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (s - r))
    refine ⟨N, ?_⟩
    intro n hn
    have gap := (div_lt_iff₀ (sub_pos.mpr hrs)).mp
      (hN.trans (show (N : ℝ) < n by exact_mod_cast hn))
    unfold OMA.S_mo_424726.beattyFn
    apply Nat.succ_le_iff.mp
    apply Nat.le_floor
    push_cast
    linarith [Nat.floor_le (mul_nonneg hr (Nat.cast_nonneg n : (0 : ℝ) ≤ n))]
  refine ⟨strict, ?_⟩
  intro r s hr hs he
  rcases lt_trichotomy r s with h | h | h
  · obtain ⟨N, hN⟩ := strict r s hr h
    rw [he] at hN
    exact (lt_irrefl _ (hN (N + 1) (Nat.lt_succ_self N))).elim
  · exact h
  · obtain ⟨N, hN⟩ := strict s r hs h
    rw [he] at hN
    exact (lt_irrefl _ (hN (N + 1) (Nat.lt_succ_self N))).elim
