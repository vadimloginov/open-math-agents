import OMAStatements.S_mo_378927
import Mathlib

-- Problem: mo-378927
-- Upstream: https://mathoverflow.net/questions/378927
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory


namespace OMA.Aux_mo_378927

lemma bound (t : ℝ) (ht : 0 ≤ t) (f g : ℝ → ℝ) (hf : Continuous f)
    (hg : Continuous g) (h : ∀ s, f s ^ 2 ≤ 1) :
    (∫ s in (0 : ℝ)..t, f s * g s) ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, g s ^ 2 := by
  rcases ht.eq_or_lt with rfl | ht'
  · simp
  let a := ∫ s in (0 : ℝ)..t, f s * g s
  have hi : (∫ s in (0 : ℝ)..t, (2*t*a) * (f s * g s)) ≤
      ∫ s in (0 : ℝ)..t, a^2 + t^2 * g s^2 := by
    apply intervalIntegral.integral_mono_on ht
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro s _
    nlinarith [sq_nonneg (a * f s - t * g s), mul_le_mul_of_nonneg_left (h s) (sq_nonneg a)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (continuous_const.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero,
    smul_eq_mul] at hi
  apply le_of_mul_le_mul_left _ ht'
  dsimp [a] at hi
  linarith only [hi]

end OMA.Aux_mo_378927

open OMA.S_mo_378927 OMA.Aux_mo_378927

theorem OMA.solution : type_of% @OMA.S_mo_378927.main := by
  intro l hl g hg
  let w := Real.sqrt l
  have hw : 0 < w := Real.sqrt_pos.2 hl
  have hw2 : w^2 = l := Real.sq_sqrt hl.le
  let A := fun t : ℝ => ∫ s in (0 : ℝ)..t, Real.cos (w*s) * g s
  let B := fun t : ℝ => ∫ s in (0 : ℝ)..t, Real.sin (w*s) * g s
  have hc : Continuous (fun s => Real.cos (w*s) * g s) := by fun_prop
  have hs : Continuous (fun s => Real.sin (w*s) * g s) := by fun_prop
  have hu : duhamelU l g = fun t => (1/w) *
      (Real.sin (w*t) * A t - Real.cos (w*t) * B t) := by
    funext t
    unfold duhamelU
    congr 1
    simp only [mul_sub, Real.sin_sub, sub_mul, mul_assoc]
    rw [intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hv : duhamelV l g = fun t =>
      Real.cos (w*t) * A t + Real.sin (w*t) * B t := by
    funext t
    unfold duhamelV
    simp only [mul_sub, Real.cos_sub, add_mul, mul_assoc]
    rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have dA (t : ℝ) : HasDerivAt A (Real.cos (w*t) * g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have dB (t : ℝ) : HasDerivAt B (Real.sin (w*t) * g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hs.intervalIntegrable _ _)
      (hs.stronglyMeasurableAtFilter _ _) hs.continuousAt
  have dw (t : ℝ) : HasDerivAt (fun x => w*x) w t := by
    simpa using (hasDerivAt_id' t).const_mul w
  refine ⟨by simp [duhamelU], by simp [duhamelV], ?_, ?_, ?_⟩
  · intro t
    rw [hu, hv]
    convert ((((dw t).sin.mul (dA t)).sub ((dw t).cos.mul (dB t))).const_mul (1/w)) using 1
    all_goals try rfl
    try dsimp
    field_simp
    ring
  · intro t
    rw [hu, hv]
    convert (((dw t).cos.mul (dA t)).add ((dw t).sin.mul (dB t))) using 1
    all_goals try rfl
    try dsimp
    rw [← hw2]
    field_simp
    nlinarith only [congrArg (fun x => x * g t) (Real.sin_sq_add_cos_sq (w*t))]
  · intro t ht
    constructor
    · unfold duhamelU
      rw [mul_pow, div_pow, Real.sq_sqrt hl.le, one_pow, one_div, inv_mul_eq_div,
        div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (bound t ht (fun s => Real.sin (w*(t-s))) g (by fun_prop) hg
          (fun _ => Real.sin_sq_le_one _)) hl.le
    · rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (bound t ht (fun s => Real.cos (w*(t-s))) g (by fun_prop) hg
          (fun _ => Real.cos_sq_le_one _)) hl.le
