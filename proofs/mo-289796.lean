import OMAStatements.S_mo_289796
import Mathlib

-- Problem: mo-289796
-- Upstream: https://mathoverflow.net/questions/289796
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_289796.main := by
  intro M _ μ _ f e K hμ hK hf hf2 hint A c
  have hA : 0 < A := ENNReal.toReal_pos hμ (measure_ne_top μ Set.univ)
  have expand : (fun x => (f x - c)^2) =
      fun x => f x ^ 2 - (2*c) * f x + c^2 := by
    funext x
    ring
  have hi : Integrable (fun x => (f x - c)^2) μ := by
    rw [expand]
    exact (hf2.sub (hf.const_mul (2*c))).add (integrable_const _)
  have hv : (∫ x, (f x - c)^2 ∂μ) =
      (∫ x, f x ^ 2 ∂μ) - (2 * Real.pi * (e : ℝ))^2 / A := by
    rw [expand, integral_add (f := fun x => f x ^ 2 - (2*c) * f x) (hf2.sub (hf.const_mul (2*c))) (integrable_const _),
      integral_sub hf2 (hf.const_mul (2*c)), integral_const_mul, hint, integral_const,
      smul_eq_mul]
    change _ - _ + A * c^2 = _
    dsimp only [c]
    field_simp
    ring
  refine ⟨sub_nonneg.mp (hv ▸ integral_nonneg (μ := μ)
    (f := fun x => (f x - c)^2) (fun x => sq_nonneg _)), ?_, ?_⟩
  · rw [← sub_eq_zero, ← hv, integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hi]
    constructor
    · intro h
      filter_upwards [h] with x hx
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
    · intro h
      filter_upwards [h] with x hx
      change (f x - c)^2 = 0
      rw [hx, sub_self, zero_pow (by decide : 2 ≠ 0)]
  · intro h
    have hc : c = K * (e : ℝ) / 2 := by
      dsimp only [c]
      rw [div_eq_iff hA.ne']
      linear_combination -(e : ℝ) / 2 * h
    rw [hc, abs_eq hK.le]
    constructor
    · rintro (he | he)
      · left
        have : (e : ℝ) = 2 := mul_left_cancel₀ hK.ne' (by linarith)
        exact_mod_cast this
      · right
        have : (e : ℝ) = -2 := mul_left_cancel₀ hK.ne' (by linarith)
        exact_mod_cast this
    · rintro (rfl | rfl) <;> norm_num
      ring_nf
      simp
