import OMAStatements.S_mo_188028
import Mathlib

-- Problem: mo-188028
-- Upstream: https://mathoverflow.net/questions/188028
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_188028.main := by
  intro p L T ux uxt ut f hp hL hT hu hv hw hf hd he
  have hp0 : 0 < p := by linarith
  let g := fun t x => |ux t x| ^ (p - 2) * ux t x * uxt t x
  have hc : Continuous (fun x : ℝ => |x| ^ (p - 2) * x) := by
    have H : ContDiff ℝ 1 (fun x : ℝ => |x| ^ p) := by
      simpa only [Real.norm_eq_abs] using (contDiff_norm_rpow (E := ℝ) hp)
    convert (H.continuous_deriv le_rfl).div_const p using 1
    ext x
    rw [(hasDerivAt_abs_rpow x hp).deriv]
    field_simp
  have hg : Continuous g.uncurry := (hc.comp hu).mul hv
  have hi (a : ℝ → ℝ → ℝ) (ha : Continuous a.uncurry) :
      IntervalIntegrable (fun t => ∫ x in (0 : ℝ)..L, a t x) MeasureTheory.volume 0 T :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ha 0 L).intervalIntegrable _ _
  have h1 := hi (fun t x => ut t x ^ 2) (by simpa only [Function.uncurry_def, Pi.pow_def] using hw.pow 2)
  have h2 := hi (fun t x => f t x ^ 2) (by simpa only [Function.uncurry_def, Pi.pow_def] using hf.pow 2)
  have h3 := hi g hg
  have hswap : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, g t x) =
      ∫ x in (0 : ℝ)..L, ∫ t in (0 : ℝ)..T, g t x := by
    apply MeasureTheory.intervalIntegral_intervalIntegral_swap
    exact (hg.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have ft (x : ℝ) : (∫ t in (0 : ℝ)..T, g t x) =
      1 / p * |ux T x| ^ p - 1 / p * |ux 0 x| ^ p := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => 1 / p * |ux t x| ^ p)
    · intro t _
      convert (((hasDerivAt_abs_rpow (ux t x) hp).comp t (hd t x)).const_mul (1 / p)) using 1
      all_goals first | rfl | (unfold g; field_simp)
    · exact (hg.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have en (t : ℝ) : Continuous (fun x => 1 / p * |ux t x| ^ p) := by
    have H : Continuous (fun x => ux t x) := hu.comp (continuous_const.prodMk continuous_id)
    exact continuous_const.mul (H.abs.rpow_const (fun _ => Or.inr hp0.le))
  simp_rw [ft] at hswap
  rw [intervalIntegral.integral_sub ((en T).intervalIntegrable _ _)
    ((en 0).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hswap
  have bound := intervalIntegral.integral_mono_on hT (h1.add h3)
    ((h2.add h1).const_mul (1 / 2 : ℝ)) (by
      intro t _
      change (∫ x in (0 : ℝ)..L, ut t x ^ 2) + (∫ x in (0 : ℝ)..L, g t x) ≤
        1 / 2 * ((∫ x in (0 : ℝ)..L, f t x ^ 2) + (∫ x in (0 : ℝ)..L, ut t x ^ 2))
      have A : Continuous (f t) := hf.comp (continuous_const.prodMk continuous_id)
      have B : Continuous (ut t) := hw.comp (continuous_const.prodMk continuous_id)
      unfold g
      have C : Continuous (fun x => f t x ^ 2) := by fun_prop
      have D : Continuous (fun x => ut t x ^ 2) := by fun_prop
      rw [he, ← intervalIntegral.integral_add (C.intervalIntegrable _ _)
        (D.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hL.le
        ((A.mul B).intervalIntegrable _ _)
        ((continuous_const.mul (C.add D)).intervalIntegrable _ _)
      intro x _
      simp only [Pi.mul_apply, Pi.add_apply]
      nlinarith [sq_nonneg (f t x - ut t x)])
  rw [intervalIntegral.integral_add h1 h3, hswap, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add h2 h1] at bound
  linarith
