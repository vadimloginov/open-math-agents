import OMAStatements.S_mo_480018
import Mathlib

-- Problem: mo-480018
-- Upstream: https://mathoverflow.net/questions/480018
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Real MeasureTheory Set Filter Topology

lemma OMA.Aux480018.eq_sinc (t : ℝ) : Real.sin t ^ 3 / t ^ 2 = Real.sinc t ^ 2 * Real.sin t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [Real.sinc_of_ne_zero ht]; field_simp

lemma OMA.Aux480018.int : IntegrableOn (fun t : ℝ => Real.sin t ^ 3 / t ^ 2) (Ioi 0) := by
  have hc : Continuous (fun t : ℝ => Real.sin t ^ 3 / t ^ 2) := by
    simp_rw [OMA.Aux480018.eq_sinc]; fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine (hc.integrableOn_Ioc).union ?_
  refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) one_pos).mono'
    (hc.aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : (0:ℝ) < t := lt_trans one_pos ht
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_pow, abs_of_pos ht0, Real.rpow_neg ht0.le,
    Real.rpow_two, ← one_div]
  gcongr
  calc |Real.sin t| ^ 3 ≤ 1 ^ 3 := by gcongr; exact Real.abs_sin_le_one t
    _ = 1 := by norm_num

theorem OMA.solution : type_of% @OMA.S_mo_480018.main := by
  have hI := OMA.Aux480018.int
  refine ⟨hI, ?_⟩
  have key : ∀ x ∈ Ioi (0:ℝ), x⁻¹ • (Real.sinc (1 * x) - Real.sinc (3 * x)) =
      (4/3 : ℝ) * (Real.sin x ^ 3 / x ^ 2) := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    rw [smul_eq_mul, one_mul, Real.sinc_of_ne_zero hx0,
      Real.sinc_of_ne_zero (mul_ne_zero three_ne_zero hx0), Real.sin_three_mul]
    field_simp; ring
  have hF := Frullani.integral_Ioi_eq (f := Real.sinc) (a := 1) (b := 3) (L := 1) (R := 0)
    (Real.continuous_sinc.locallyIntegrable.locallyIntegrableOn _) one_pos three_pos
    (by simpa [Real.sinc_zero] using
      (Real.continuous_sinc.tendsto 0).mono_left nhdsWithin_le_nhds)
    (by
      refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [Real.sinc_of_ne_zero hx.ne', Real.norm_eq_abs, abs_div, abs_of_pos hx]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one x) hx.le |>.trans_eq (one_div x))
    (IntegrableOn.congr_fun (hI.const_mul (4/3)) (fun x hx => (key x hx).symm) measurableSet_Ioi)
  rw [setIntegral_congr_fun measurableSet_Ioi key, integral_const_mul] at hF
  rw [div_one, smul_eq_mul, sub_zero, mul_one] at hF
  linarith
