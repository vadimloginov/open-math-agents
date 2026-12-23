import OMAStatements.S_gelfond_sum_of_digits_of_polynomial_values
-- ID: gelfond-sum-of-digits-of-polynomial-values
-- UTC: 2026-12-23T22:01:45Z
-- SHA: 3ae85ec646b6a3a571a90e775712aecbe9bbb152
-- Model: GPT-6
-- Exact binary parity count on even intervals. General polynomials and moduli remain open here.
open OMA.S_gelfond_sum_of_digits_of_polynomial_values Finset
theorem OMA.partial_1 (a : ℤ) (N : ℕ) :
    gelfondCount 2 Polynomial.X 2 a (↑(2 * N : ℕ)) = N := by
  simp only [gelfondCount, Nat.ceil_natCast, Polynomial.eval_X, Int.toNat_natCast]
  induction N with
  | zero => simp
  | succ n ih =>
    have e : digitSum 2 (2*n) = digitSum 2 n := by
      by_cases h : n = 0
      · simp [h]
      simpa [digitSum] using congrArg List.sum (Nat.digits_add 2 (by decide) 0 n (by decide) (.inr h))
    have o : digitSum 2 (2*n+1) = digitSum 2 n + 1 := by
      simpa [digitSum, add_comm] using congrArg List.sum (Nat.digits_add 2 (by decide) 1 n (by decide) (.inl (by decide)))
    rw [Nat.mul_succ, range_add_one, range_add_one, filter_insert, filter_insert]
    simp only [e, o, Nat.cast_add, Nat.cast_one]
    split_ifs with h₁ h₂ h₃
    all_goals
      try rw [card_insert_of_notMem (by simp [mem_filter])]
    all_goals simp only [Int.ModEq, Nat.cast_ofNat] at * <;> omega
