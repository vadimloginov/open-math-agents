import OMAStatements.S_mo_136671
import Mathlib

-- Problem: mo-136671
-- Upstream: https://mathoverflow.net/questions/136671
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux136671
open OMA.S_mo_136671

theorem part1 (a b d : ℝ) : IsPD2 a b d ↔ 0 < a ∧ 0 < a * d - b ^ 2 := by
  constructor
  · intro h
    have ha : 0 < a := by simpa using h 1 0 (Or.inl one_ne_zero)
    refine ⟨ha, ?_⟩
    have := h (-b) a (Or.inr ha.ne')
    have e : a * (-b) ^ 2 + 2 * b * (-b) * a + d * a ^ 2 = a * (a * d - b ^ 2) := by ring
    rw [e] at this
    exact pos_of_mul_pos_right this ha.le
  · rintro ⟨ha, hdet⟩ x y hxy
    have key : a * (a * x ^ 2 + 2 * b * x * y + d * y ^ 2) =
        (a * x + b * y) ^ 2 + (a * d - b ^ 2) * y ^ 2 := by ring
    rcases hxy with hx | hy
    · by_cases hy : y = 0
      · subst hy; simp; positivity
      · have : 0 < a * (a * x ^ 2 + 2 * b * x * y + d * y ^ 2) := by
          rw [key]; have := pow_pos (abs_pos.2 hy) 2; rw [sq_abs] at this; positivity
        exact pos_of_mul_pos_right this ha.le
    · have : 0 < a * (a * x ^ 2 + 2 * b * x * y + d * y ^ 2) := by
        rw [key]; positivity
      exact pos_of_mul_pos_right this ha.le

end OMA.Aux136671

open OMA.Aux136671 OMA.S_mo_136671 in
theorem OMA.solution : type_of% @OMA.S_mo_136671.main := by
  refine ⟨part1, ?_⟩
  intro a b d h
  obtain ⟨ha, hdet⟩ := (part1 a b d).1 h
  refine ⟨sq_nonneg _, sq_nonneg _, sq_nonneg _, (part1 _ _ _).2 ⟨by positivity, ?_⟩⟩
  have e : a ^ 2 * d ^ 2 - (b ^ 2) ^ 2 = (a * d - b ^ 2) * (a * d + b ^ 2) := by ring
  rw [e]
  have : 0 < a * d + b ^ 2 := by nlinarith [sq_nonneg b]
  positivity
