import OMAStatements.S_mo_325910
import Mathlib

-- Problem: mo-325910
-- Upstream: https://mathoverflow.net/questions/325910
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory OMA.S_mo_325910

namespace OMA.Aux_mo_325910

lemma densityDeriv (K t : ℝ) (h : K ≤ 0) :
    HasDerivAt (modelDensity K) (Real.cosh (Real.sqrt (-K) * t)) t := by
  change HasDerivAt (fun x => modelDensity K x) _ t
  by_cases e : K = 0
  · subst K
    simpa [modelDensity] using hasDerivAt_id' t
  have hp := Real.sqrt_pos.2 (neg_pos.2 (lt_of_le_of_ne h e))
  simpa [modelDensity, e, mul_div_cancel_right₀ _ hp.ne'] using
    (((hasDerivAt_id' t).const_mul (Real.sqrt (-K))).sinh.div_const (Real.sqrt (-K)))

lemma densityLt (a b t : ℝ) (hab : a < b) (hb : b ≤ 0) (ht : 0 < t) :
    modelDensity b t < modelDensity a t := by
  have hd := fun x => (densityDeriv a x (hab.le.trans hb)).sub (densityDeriv b x hb)
  have hm : StrictMonoOn (fun x => modelDensity a x - modelDensity b x) (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun x _ => (hd x).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    rw [(hd x).deriv, sub_pos]
    exact Real.cosh_strictMonoOn (mul_nonneg (Real.sqrt_nonneg _) hx.le)
      (mul_nonneg (Real.sqrt_nonneg _) hx.le)
      (mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt (neg_nonneg.mpr hb) (neg_lt_neg hab)) hx)
  have hz : ∀ k, modelDensity k 0 = 0 := by intro k; simp [modelDensity]
  simpa only [hz, sub_zero, sub_pos] using hm (Set.mem_Ici.mpr le_rfl) ht.le ht

lemma volumeLt (n : ℕ) (a b r : ℝ) (hn : 2 ≤ n) (hab : a < b) (hb : b ≤ 0)
    (hr : 0 < r) : dirVol n b r < dirVol n a r := by
  have hc (k : ℝ) (hk : k ≤ 0) : Continuous (fun t => modelDensity k t ^ (n - 1)) :=
    (continuous_iff_continuousAt.2 fun t => (densityDeriv k t hk).continuousAt).pow _
  have lt (t : ℝ) (ht : 0 < t) : modelDensity b t ^ (n - 1) < modelDensity a t ^ (n - 1) := by
    apply pow_lt_pow_left₀ (densityLt a b t hab hb ht) _ (by omega)
    unfold modelDensity
    split
    · exact ht.le
    · exact div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg (Real.sqrt_nonneg _) ht.le))
        (Real.sqrt_nonneg _)
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hr
    (hc b hb).continuousOn (hc a (hab.le.trans hb)).continuousOn
    (fun t ht => (lt t ht.1).le) ⟨r, ⟨hr.le, le_rfl⟩, lt r hr⟩

end OMA.Aux_mo_325910

open OMA.Aux_mo_325910

theorem OMA.solution : type_of% @OMA.S_mo_325910.main := by
  refine ⟨densityLt, volumeLt, ?_, ?_⟩
  · intro S _ μ _ n a r K hn hr hK hi hp
    have hc : Integrable (fun _ : S => dirVol n a r) μ := integrable_const _
    have lt (u : S) (hu : a < K u) := volumeLt n a (K u) r hn hu (hK u).2 hr
    have h : 0 < ∫ u, dirVol n a r - dirVol n (K u) r ∂μ := by
      refine (integral_pos_iff_support_of_nonneg ?_ (hc.sub hi)).2 ?_
      · intro u
        apply sub_nonneg.mpr
        rcases (hK u).1.eq_or_lt with e | e
        · rw [e]
        · exact (lt u e).le
      · exact hp.trans_le (measure_mono fun u hu => (sub_pos.mpr (lt u hu)).ne')
    rwa [integral_sub hc hi, integral_const, smul_eq_mul, sub_pos, Measure.real] at h
  · intro X Y _ _ _ _ μ ν _ _ p q r
    suffices h : {x : X × Y | Real.sqrt (dist x.1 p ^ 2 + dist x.2 q ^ 2) < r} ⊆
        Metric.ball p r ×ˢ Metric.ball q r from
      ⟨h, (measure_mono h).trans (Measure.prod_prod_le _ _)⟩
    intro x hx
    change Real.sqrt (dist x.1 p ^ 2 + dist x.2 q ^ 2) < r at hx
    constructor
    · exact Metric.mem_ball.mpr ((Real.sqrt_sq dist_nonneg).symm.le.trans_lt
        ((Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))).trans_lt hx))
    · exact Metric.mem_ball.mpr ((Real.sqrt_sq dist_nonneg).symm.le.trans_lt
        ((Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))).trans_lt hx))
