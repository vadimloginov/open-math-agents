import OMAStatements.S_mo_264572
import Mathlib
-- ID: mo-264572
-- UTC: 2026-12-26T09:26:17Z
-- SHA: 66cb8143291ca14c4c7aa3485e7df61292ffb015
-- Model: GPT-6
-- Equality occurs arbitrarily late. Excluding infinitely many isolated
-- failures would still be needed for eventual equality.
open Real in
theorem OMA.partial_1 (B : ℕ) : ∃ n : ℕ, B ≤ n ∧
    ⌊π / arctan (1 / (10 : ℝ)^n)⌋ = ⌊π / (1 / (10 : ℝ)^n)⌋ := by
  by_contra! bad
  let x (n : ℕ) := π / (1 / (10 : ℝ)^n)
  let g (n : ℕ) := (⌊x n⌋ : ℝ) + 1 - x n
  have gp (n : ℕ) : 0 < g n := sub_pos.mpr (Int.lt_floor_add_one _)
  have small (n : ℕ) (hn : B + 2 ≤ n) : g n < 1 / 10 := by
    let t := 1 / (10 : ℝ)^n
    have ht : 0 < t := by unfold t; positivity
    have ha := arctan_pos.mpr ht
    have h₁ : arctan t < t := by
      simpa using lt_tan ha (arctan_lt_pi_div_two t)
    have h₂ : t / (1+t^2) ≤ arctan t := by
      have h := sin_le ha.le
      rw [sin_arctan] at h
      exact le_trans (div_le_div_of_nonneg_left ht.le (by positivity)
        (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (t^2)]⟩)) h
    have hu : π / arctan t ≤ x n + π*t := by
      calc
        _ ≤ π / (t / (1+t^2)) := div_le_div_of_nonneg_left pi_pos.le (by positivity) h₂
        _ = π / t + π*t := by field_simp
    have hl : x n ≤ π / arctan t := div_le_div_of_nonneg_left pi_pos.le ha h₁.le
    have hf : ⌊x n⌋ < ⌊π / arctan t⌋ :=
      lt_of_le_of_ne (Int.floor_mono hl) (Ne.symm (bad n (by omega)))
    have hh := Int.le_floor.mp (show ⌊x n⌋ + 1 ≤ ⌊π / arctan t⌋ by omega)
    push_cast at hh
    have ht' : t ≤ 1 / 100 := by
      apply one_div_le_one_div_of_le (by norm_num)
      calc
        (100 : ℝ) = 10^2 := by norm_num
        _ ≤ 10^n := pow_le_pow_right₀ (by norm_num) (by omega)
    unfold g
    nlinarith [mul_lt_mul_of_pos_right pi_lt_four ht]
  have step (n : ℕ) (hn : B + 2 ≤ n) : 10 * g n ≤ g (n+1) := by
    have hx : x (n+1) = 10*x n := by simp [x, pow_succ]; ring
    have hs := small n hn
    unfold g at *
    have h : 10 * ⌊x n⌋ + 9 ≤ ⌊x (n+1)⌋ := by
      apply Int.le_floor.mpr
      push_cast
      linarith
    have h' : (10:ℝ) * ⌊x n⌋ + 9 ≤ ⌊x (n+1)⌋ := by exact_mod_cast h
    linarith
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1 / g (B+2)) (show (1:ℝ) < 10 by norm_num)
  have grow (i : ℕ) : 10^i * g (B+2) ≤ g (B+2+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left ih (by norm_num)) (step _ (by omega))
  linarith [(div_lt_iff₀ (gp _)).mp hk, grow k, small (B+2+k) (by omega)]
