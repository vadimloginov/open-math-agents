import OMAStatements.S_mo_491146
import Mathlib

-- Problem: mo-491146
-- Upstream: https://mathoverflow.net/questions/491146
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_491146
open MeasureTheory Real Set ProbabilityTheory OMA.S_mo_491146
open scoped ENNReal

lemma radial (g : ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioo (0 : ℝ) 1, g u =
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * exp (-(r^2)/2)) * g (exp (-(r^2)/2)) := by
  let f := fun r : ℝ => exp (-(r^2)/2)
  have im : f '' Ioi 0 = Ioo 0 1 := by
    ext u
    constructor
    · rintro ⟨r, hr, rfl⟩
      change 0 < r at hr
      exact ⟨exp_pos _, exp_lt_one_iff.mpr (by nlinarith)⟩
    · rintro ⟨hu, hu'⟩
      have h := log_neg hu hu'
      refine ⟨√(-2 * log u), sqrt_pos.2 (by linarith), ?_⟩
      unfold f
      rw [sq_sqrt (by linarith : 0 ≤ -2 * log u), show -(-2 * log u) / 2 = log u by ring,
        exp_log hu]
  have inj : InjOn f (Ioi 0) := by
    intro x hx y hy h
    change 0 < x at hx
    change 0 < y at hy
    have e := exp_injective h
    nlinarith
  have der : ∀ r ∈ Ioi 0, HasDerivWithinAt f (-(r * exp (-(r^2)/2))) (Ioi 0) r := by
    intro r _
    apply HasDerivAt.hasDerivWithinAt
    unfold f
    convert ((((hasDerivAt_id' r).pow 2).neg.div_const 2).exp) using 1
    all_goals first | rfl | (change -(r * exp (-(r^2)/2)) = exp (-(r^2)/2) * (-(↑(2 : ℕ) * r ^ (2 - 1) * 1) / 2); ring)
  rw [← im, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi der inj]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change 0 < r at hr
  dsimp [f]
  rw [abs_neg, abs_of_pos (by positivity)]

lemma angular (g : ℝ → ℝ≥0∞) :
    ∫⁻ v in Ioo (0 : ℝ) 1, g v =
    ∫⁻ t in Ioo (-π) π, ENNReal.ofReal (2*π)⁻¹ * g ((t+π)/(2*π)) := by
  let f := fun t : ℝ => (t+π)/(2*π)
  have hp : 0 < 2*π := by positivity
  have im : f '' Ioo (-π) π = Ioo 0 1 := by
    ext v
    constructor
    · rintro ⟨t, ⟨ht, ht'⟩, rfl⟩
      exact ⟨div_pos (by linarith) hp, (div_lt_iff₀ hp).2 (by linarith)⟩
    · rintro ⟨hv, hv'⟩
      refine ⟨v*(2*π)-π, ⟨by nlinarith, by nlinarith⟩, ?_⟩
      unfold f
      rw [sub_add_cancel, mul_div_cancel_right₀ _ hp.ne']
  have inj : InjOn f (Ioo (-π) π) := by
    intro x _ y _ h
    exact add_right_cancel ((div_left_inj' hp.ne').mp h)
  have der : ∀ t ∈ Ioo (-π) π, HasDerivWithinAt f ((2*π)⁻¹) (Ioo (-π) π) t := by
    intro t _
    simpa [f, one_div] using (((hasDerivAt_id' t).add_const π).div_const (2*π)).hasDerivWithinAt
      (s := Ioo (-π) π)
  rw [← im, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo der inj,
    abs_of_pos (inv_pos.mpr hp)]

lemma polar (F : ℝ × ℝ → ℝ≥0∞) (hf : Measurable F) :
    ∫⁻ p, F p = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ t in Ioo (-π) π,
      ENNReal.ofReal r * F (-(r * cos t), -(r * sin t)) := by
  have h : ∫⁻ p, F p = ∫⁻ p, F (-p) := by
    have e := lintegral_map hf (measurable_neg (G := ℝ × ℝ)) (μ := volume)
    rw [(Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))).map_eq] at e
    exact e
  rw [h, ← lintegral_comp_polarCoord_symm]
  change (∫⁻ p : ℝ × ℝ, ENNReal.ofReal p.1 * F (-(p.1 * cos p.2), -(p.1 * sin p.2))
    ∂(volume.restrict (Ioi 0 ×ˢ Ioo (-π) π))) = _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
  fun_prop

lemma box_eq (r t : ℝ) (hr : 0 < r) :
    boxMuller (exp (-(r^2)/2), (t+π)/(2*π)) = (-(r*cos t), -(r*sin t)) := by
  simp only [boxMuller, log_exp, show -2 * (-(r^2)/2) = r^2 by ring,
    sqrt_sq hr.le, mul_div_cancel₀ _ (show 2*π ≠ 0 by positivity),
    cos_add_pi, sin_add_pi, mul_neg]

lemma bm : Measurable boxMuller := by unfold boxMuller; fun_prop

lemma joint : (uniform01.prod uniform01).map boxMuller = stdGaussian2D := by
  apply Measure.ext_of_lintegral
  intro F hf
  unfold stdGaussian2D uniform01
  rw [lintegral_map hf bm, lintegral_prod (fun p => F (boxMuller p)) (hf.comp bm).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf, polar _ (by fun_prop), radial]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change 0 < r at hr
  dsimp only
  rw [angular, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t _
  dsimp only [Pi.mul_apply]
  rw [box_eq r t hr, neg_sq, neg_sq, mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq,
    mul_one, ENNReal.ofReal_mul hr.le, ENNReal.ofReal_mul (by positivity)]
  ac_rfl

lemma factor : stdGaussian2D = stdGaussian1D.prod stdGaussian1D := by
  unfold stdGaussian2D stdGaussian1D
  rw [prod_withDensity (by fun_prop) (by fun_prop), Measure.volume_eq_prod]
  congr 1
  funext p
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (by positivity), ← exp_add]
  ring_nf

lemma mass : stdGaussian1D univ = 1 := by
  unfold stdGaussian1D
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  simpa [gaussianPDF, gaussianPDFReal] using
    lintegral_gaussianPDF_eq_one 0 (v := 1) one_ne_zero

end OMA.Aux_mo_491146

open MeasureTheory OMA.S_mo_491146 OMA.Aux_mo_491146

theorem OMA.solution : type_of% @OMA.S_mo_491146.main := by
  refine ⟨joint, ?_⟩
  have : IsProbabilityMeasure stdGaussian1D := ⟨mass⟩
  rw [← Function.comp_def, ← Measure.map_map measurable_snd bm, joint, factor,
    Measure.map_snd_prod, mass, one_smul]
