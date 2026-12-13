import OMAStatements.S_mo_319960
import Mathlib

-- Problem: mo-319960
-- Upstream: https://mathoverflow.net/questions/319960
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory


theorem OMA.solution : type_of% @OMA.S_mo_319960.main := by
  intro X _ μ K f hK hf hK2 hf2 hrows hT
  have bound (x : X) : (∫ y, K x y * f y ∂μ) ^ 2 ≤
      (∫ y, K x y ^ 2 ∂μ) * (∫ y, f y ^ 2 ∂μ) := by
    have hk : MemLp (K x) (ENNReal.ofReal 2) μ := by
      norm_num
      exact (memLp_two_iff_integrable_sq (hK x)).2 (hK2 x)
    have hg : MemLp f (ENNReal.ofReal 2) μ := by
      norm_num
      exact (memLp_two_iff_integrable_sq hf).2 hf2
    have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hk hg
    have hn := norm_integral_le_integral_norm (μ := μ) (fun y => K x y * f y)
    simp only [norm_mul] at hn
    have hs := pow_le_pow_left₀ (norm_nonneg _) (hn.trans h) 2
    rw [mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (integral_nonneg fun _ => by positivity),
      Real.sq_sqrt (integral_nonneg fun _ => by positivity)] at hs
    simpa [Real.norm_eq_abs, Real.rpow_two, sq_abs] using hs
  have hmajor := hrows.mul_const (∫ y, f y ^ 2 ∂μ)
  have hi : Integrable (fun x => (∫ y, K x y * f y ∂μ) ^ 2) μ := by
    apply hmajor.mono' (hT.pow 2)
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, Pi.pow_apply, abs_pow, sq_abs] using bound x
  refine ⟨hi, ?_⟩
  rw [← integral_mul_const]
  exact integral_mono hi hmajor bound
