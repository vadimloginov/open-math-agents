import OMAStatements.S_mo_376072
import Mathlib

-- Problem: mo-376072
-- Upstream: https://mathoverflow.net/questions/376072
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_376072

theorem OMA.solution : type_of% @OMA.S_mo_376072.main := by
  constructor
  · rintro p q h t u ht ht' hu hu' ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    change t * p - u * p = (m : ℝ) at hm
    change t * q - u * q = (n : ℝ) at hn
    have bez : (1 : ℝ) = (p : ℝ) * Int.gcdA p q + (q : ℝ) * Int.gcdB p q := by
      have hb := Int.gcd_eq_gcd_ab p q
      rw [h] at hb
      exact_mod_cast hb
    let z := m * Int.gcdA p q + n * Int.gcdB p q
    have hz : t - u = (z : ℝ) := by
      unfold z
      push_cast
      rw [← hm, ← hn]
      linear_combination (t - u) * bez
    have lo : (-1 : ℤ) < z := by exact_mod_cast (show (-1 : ℝ) < z by linarith)
    have hi : z < 1 := by exact_mod_cast (show (z : ℝ) < 1 by linarith)
    rw [show z = 0 by omega, Int.cast_zero] at hz
    exact sub_eq_zero.mp hz
  · intro a b c ha hd
    obtain ⟨N, hN⟩ := exists_nat_gt (-b / a)
    have hpos (x : ℝ) : 0 < a * x ^ 2 + 2 * b * x * 1 + c * 1 ^ 2 := by
      apply pos_of_mul_pos_right _ ha.le
      nlinarith only [hd, sq_nonneg (a * x + b)]
    refine ⟨fun k => ((N : ℤ) + k, 1), ?_, ?_, ?_⟩
    · intro k
      simp
    · intro k
      apply Real.sqrt_pos.mpr
      simp only [Int.cast_one]
      exact hpos _
    · intro k
      simp only [geoLen, Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add,
        Nat.cast_one]
      apply Real.sqrt_lt_sqrt (hpos _).le
      have hb := (div_lt_iff₀ ha).mp hN
      nlinarith only [hb, ha, mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) k)]
