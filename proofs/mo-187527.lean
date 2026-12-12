import OMAStatements.S_mo_187527
import Mathlib

-- Problem: mo-187527
-- Upstream: https://mathoverflow.net/questions/187527
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_187527

theorem OMA.solution : type_of% @OMA.S_mo_187527.main := by
  intro E _ _ φ h₁ h₀
  have scale (n : ℕ) (x : E) :
      ‖((2 : ℝ) ^ (-(n : ℤ))) • x‖ = ‖x‖ / 2 ^ n := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), zpow_neg,
      zpow_natCast, div_eq_mul_inv, mul_comm]
  have small (n : ℕ) (x : E) (h : ‖x‖ ≤ 2 ^ n) :
      φ (((2 : ℝ) ^ (-(n : ℤ))) • x) = 1 := by
    apply h₁
    rw [scale, div_le_iff₀ (by positivity), one_mul]
    exact h
  have large (n : ℕ) (x : E) (h : (2 : ℝ) ^ (n + 1) ≤ ‖x‖) :
      φ (((2 : ℝ) ^ (-(n : ℤ))) • x) = 0 := by
    apply h₀
    rw [scale, le_div_iff₀ (by positivity), mul_comm]
    rwa [pow_succ] at h
  have vanish (j : ℕ) (x : E)
      (h : ‖x‖ ≤ 2 ^ j ∨ (2 : ℝ) ^ (j + 2) ≤ ‖x‖) :
      dyadicPiece φ (j + 1) x = 0 := by
    rw [dyadicPiece, sub_eq_zero, ← Nat.cast_succ]
    rcases h with h | h
    · exact (small (j+1) x (h.trans (pow_le_pow_right₀ (by norm_num)
        (Nat.le_succ j)))).trans (small j x h).symm
    · exact (large (j+1) x h).trans (large j x
        ((pow_le_pow_right₀ (by norm_num) (Nat.le_succ (j+1))).trans h)).symm
  have telescoping (n : ℕ) (x : E) :
      ∑ k ∈ Finset.range (n + 1), dyadicPiece φ k x =
        φ (((2 : ℝ) ^ (-(n : ℤ))) • x) := by
    induction n with
    | zero => simp [dyadicPiece]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, dyadicPiece, Nat.cast_succ, add_sub_cancel]
  refine ⟨vanish, telescoping, ?_⟩
  intro x
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖x‖ (by norm_num : (1 : ℝ) < 2)
  have hs : HasSum (fun k => dyadicPiece φ k x) 1 := by
    rw [← small n x hn.le, ← telescoping n x]
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    cases k with
    | zero => omega
    | succ j =>
      exact vanish j x (.inl (hn.le.trans
        (pow_le_pow_right₀ (by norm_num) (Nat.le_of_succ_le_succ hk))))
  exact ⟨hs, hs.tsum_eq⟩
