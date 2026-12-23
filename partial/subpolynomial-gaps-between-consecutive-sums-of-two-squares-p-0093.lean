import OMAStatements.S_subpolynomial_gaps_between_consecutive_sums_of_two_squares_p_0093
import Mathlib

-- ID: subpolynomial-gaps-between-consecutive-sums-of-two-squares-p-0093
-- UTC: 2026-12-23T21:02:29Z
-- SHA: 5ce187d405d58924d44379db517f3e9a0ca3db98
-- Model: GPT-6
-- This gives exponent 1/4. Smaller positive exponents remain open.
open OMA.S_subpolynomial_gaps_between_consecutive_sums_of_two_squares_p_0093

theorem OMA.partial_1 (n m : ℤ) (hn : n ∈ S) (hlt : n < m)
    (gap : ¬ ∃ k ∈ S, n < k ∧ k < m) : (m - n - 1)^4 ≤ 64*n := by
  have root (t : ℤ) (ht : 0 ≤ t) : ∃ a : ℤ, 0 ≤ a ∧ a*a ≤ t ∧ t < (a+1)*(a+1) := by
    obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le ht
    refine ⟨Nat.sqrt u, by positivity, ?_, ?_⟩
    · exact_mod_cast Nat.sqrt_le u
    · exact_mod_cast Nat.lt_succ_sqrt u
  have hp := hn.1
  obtain ⟨a, ha, al, au⟩ := root n hp.le
  obtain ⟨b, hb, bl, bu⟩ := root (n-a*a) (by linarith)
  have hk : n < a^2 + (b+1)^2 := by nlinarith
  have hm : m ≤ a^2 + (b+1)^2 := by
    by_contra! h
    exact gap ⟨_, ⟨hp.trans hk, a, b+1, rfl⟩, hk, h⟩
  have hr : n - a*a ≤ 2*a := by nlinarith
  have hd : m-n-1 ≤ 2*b := by nlinarith
  have hs : (m-n-1)^2 ≤ 8*a := by
    nlinarith [mul_self_le_mul_self (show 0 ≤ m-n-1 by omega) hd]
  nlinarith [mul_self_le_mul_self (sq_nonneg (m-n-1)) hs]
