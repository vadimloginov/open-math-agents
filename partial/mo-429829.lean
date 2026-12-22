import OMAStatements.S_mo_429829
import Mathlib
-- ID: mo-429829
-- UTC: 2026-12-22T17:31:00Z
-- SHA: 8c19e4a5433c79f5d77e1f0b46c990a4004b894a
-- Model: unknown
-- The missing step is to derive area monotonicity from minimality without
-- assuming that the surface is preserved by outward dilations.
open Filter MeasureTheory OMA.S_mo_429829
open scoped Topology Pointwise

theorem OMA.partial_1 (n : ℕ) (M : Set (E (n+1))) (r : ℝ) (hr : 0 < r) :
    areaRatio n M r = Measure.hausdorffMeasure (n : ℝ) (r⁻¹ • (M ∩ Metric.ball 0 r)) := by
  rw [Measure.hausdorffMeasure_smul₀ (by positivity) (inv_ne_zero hr.ne'),
    NNReal.rpow_natCast]
  simp [areaRatio, zpow_neg]
  rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv, NNReal.coe_pow, coe_nnnorm, Real.norm_of_nonneg hr.le]

theorem OMA.partial_2 (n : ℕ) (M : Set (E (n+1)))
    (hout : ∀ t : ℝ, 1 ≤ t → ∀ x ∈ M, t • x ∈ M) :
    MonotoneOn (areaRatio n M) (Set.Ioi 0) := by
  intro r hr R hR h
  change 0 < r at hr
  change 0 < R at hR
  rw [OMA.partial_1 n M r hr, OMA.partial_1 n M R hR]
  apply measure_mono
  rintro _ ⟨x, ⟨hx, hball⟩, rfl⟩
  refine ⟨(R / r) • x, ⟨hout _ ((one_le_div hr).mpr h) x hx, ?_⟩, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [Metric.mem_ball, dist_zero_right] at hball
    calc
      _ < R / r * r := mul_lt_mul_of_pos_left hball (by positivity)
      _ = R := div_mul_cancel₀ _ hr.ne'
  · dsimp only
    rw [smul_smul, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul]

theorem OMA.partial_3 (n : ℕ) (M : Set (E (n+1)))
    (hm : MonotoneOn (areaRatio n M) (Set.Ioi 0))
    (r R : ℕ → ℝ) (hr : ∀ k, 0 < r k) (hR : ∀ k, 0 < R k)
    (h0 : Tendsto r atTop (𝓝 0)) (hi : Tendsto R atTop atTop)
    (a b : ENNReal) (ha : Tendsto (fun k => areaRatio n M (r k)) atTop (𝓝 a))
    (hb : Tendsto (fun k => areaRatio n M (R k)) atTop (𝓝 b)) : a ≤ b := by
  apply le_of_tendsto_of_tendsto ha hb
  filter_upwards [h0.eventually (gt_mem_nhds zero_lt_one), hi.eventually (eventually_ge_atTop 1)]
    with k hk hK using hm (hr k) (hR k) (le_trans (le_of_lt hk) hK)
