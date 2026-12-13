import OMAStatements.S_mo_491822
import Mathlib

-- Problem: mo-491822
-- Upstream: https://mathoverflow.net/questions/491822
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_491822.main := by
  intro B _ _ _ M q hq _ _ τ hpos him Φ hext hcentral hpositive
  let z := τ ⟨q, hq⟩
  have hz : z ≠ 0 := by
    intro h
    change 0 < z.re at hpos
    simp [h] at hpos
  refine ⟨z⁻¹ • Φ, ?_, ?_, ?_, ?_⟩
  · change z⁻¹ * Φ q = 1
    have hq' : Φ q = z := hext ⟨q, hq⟩
    rw [hq', inv_mul_cancel₀ hz]
  · intro a _ _
    exact congrArg (fun w => z⁻¹ * w) (hext a)
  · intro a ha _ _ T _ _
    exact congrArg (fun w => z⁻¹ * w) (hcentral a ha T)
  · intro T
    obtain ⟨hr, hi⟩ := hpositive T
    change z.im = 0 at him
    change 0 < z.re at hpos
    change 0 ≤ (z⁻¹ * Φ (star T * T)).re ∧ (z⁻¹ * Φ (star T * T)).im = 0
    simp only [Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im,
      him, hi, neg_zero, zero_div, zero_mul, mul_zero, sub_zero, add_zero, and_true]
    exact mul_nonneg (div_nonneg hpos.le (Complex.normSq_nonneg z)) hr
