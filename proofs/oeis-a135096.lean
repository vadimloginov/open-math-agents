import OMAStatements.S_oeis_a135096
import Mathlib

-- Problem: oeis-a135096
-- Upstream: https://oeis.org/A135096
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.AuxA135096

theorem lower (m k : ℕ) (h : k ^ 3 ≤ m ^ 4) : (k : ℝ) ≤ (m : ℝ) ^ ((4 : ℝ) / 3) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : ((k : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk]; norm_num
  have h2 : ((m : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 3) = (m : ℝ) ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm]; norm_num
  rw [← h1, ← h2]
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  exact_mod_cast h

theorem upper (m k : ℕ) (h : m ^ 4 < k ^ 3) : (m : ℝ) ^ ((4 : ℝ) / 3) < k := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : ((k : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk]; norm_num
  have h2 : ((m : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 3) = (m : ℝ) ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm]; norm_num
  rw [← h1, ← h2]
  apply Real.rpow_lt_rpow (by positivity) _ (by norm_num)
  exact_mod_cast h

theorem floor_eq (m k : ℕ) (h1 : k ^ 3 ≤ m ^ 4) (h2 : m ^ 4 < (k + 1) ^ 3) :
    ⌊(m : ℝ) ^ ((4 : ℝ) / 3)⌋₊ = k := by
  rw [Nat.floor_eq_iff (by positivity)]
  exact ⟨lower m k h1, by have := upper m (k + 1) h2; push_cast at this; exact this⟩

end OMA.AuxA135096

open OMA.AuxA135096 in
theorem OMA.solution : type_of% @OMA.S_oeis_a135096.main := by
  intro L U hL hU
  refine ⟨(4 : ℝ) / 3, ⟨by linarith [show (58 / 100 : ℝ) ≤ 4 / 3 by norm_num],
    by linarith [show (4 / 3 : ℝ) ≤ 136 / 100 by norm_num]⟩, 22, by norm_num, ?_⟩
  rintro ⟨m, p, hp, hn⟩
  have hp2 := hp.two_le
  by_cases hm : m ≤ 10
  · interval_cases m
    all_goals first
      | (rw [floor_eq 0 0 (by norm_num) (by norm_num)] at hn)
      | (rw [floor_eq 1 1 (by norm_num) (by norm_num)] at hn)
      | (rw [floor_eq 2 2 (by norm_num) (by norm_num)] at hn)
      | (rw [floor_eq 3 4 (by norm_num) (by norm_num)] at hn)
      | (rw [floor_eq 4 6 (by norm_num) (by norm_num)] at hn)
      | (rw [floor_eq 5 8 (by norm_num) (by norm_num)] at hn)
      | (rw [floor_eq 6 10 (by norm_num) (by norm_num)] at hn)
      | (rw [floor_eq 7 13 (by norm_num) (by norm_num)] at hn)
      | (rw [floor_eq 8 16 (by norm_num) (by norm_num)] at hn)
      | (rw [floor_eq 9 18 (by norm_num) (by norm_num)] at hn)
      | (rw [floor_eq 10 21 (by norm_num) (by norm_num)] at hn)
    all_goals
      have hp22 : p ≤ 22 := by omega
      interval_cases p <;> first | omega | norm_num at hp
  · have h24 : (24 : ℝ) ≤ (m : ℝ) ^ ((4 : ℝ) / 3) := by
      have := lower m 24 (by
        have : 11 ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left (by omega) 4
        calc 24 ^ 3 ≤ 11 ^ 4 := by norm_num
          _ ≤ m ^ 4 := this)
      exact_mod_cast this
    have : 24 ≤ ⌊(m : ℝ) ^ ((4 : ℝ) / 3)⌋₊ := Nat.le_floor (by exact_mod_cast h24)
    omega
