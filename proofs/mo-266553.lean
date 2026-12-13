import OMAStatements.S_mo_266553
import Mathlib

-- Problem: mo-266553
-- Upstream: https://mathoverflow.net/questions/266553
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_266553.main := by
  intro n z hz
  have bound (ξ : EuclideanSpace ℝ (Fin n)) :
      ‖(((‖ξ‖ ^ 2 : ℝ) : ℂ) - z)⁻¹‖ ≤ |z.im|⁻¹ := by
    rw [norm_inv]
    apply inv_anti₀ (abs_pos.mpr hz)
    simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] using Complex.abs_im_le_norm (((‖ξ‖ ^ 2 : ℝ) : ℂ) - z)
  refine ⟨bound, ?_⟩
  intro m b μ f _hf hi
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (hi.const_mul _) ?_
  · filter_upwards with ξ
    positivity
  · filter_upwards with ξ
    simp only [div_eq_mul_inv, norm_mul, mul_pow]
    calc
      _ ≤ ‖ξ‖ ^ 2 * (‖f ξ‖ ^ 2 * (|z.im|⁻¹) ^ 2) := by
        gcongr
        exact bound ξ
      _ = _ := by ring
