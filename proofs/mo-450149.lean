import OMAStatements.S_mo_450149
import Mathlib

-- Problem: mo-450149
-- Upstream: https://mathoverflow.net/questions/450149
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_450149.main := by
  intro a ha f
  let g := fun x : ℝ => f x * |x|⁻¹
  have h (x : ℝ) : f (a * x) * |x|⁻¹ = |a| * g (a * x) := by
    dsimp [g]
    rw [abs_mul, mul_inv, mul_left_comm |a|, ← mul_assoc |a|,
      mul_inv_cancel₀ (abs_ne_zero.mpr ha), one_mul]
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_mul_left g a, smul_eq_mul,
    abs_inv, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr ha), one_mul]
