import OMAStatements.S_mo_459820
import Mathlib
-- ID: mo-459820
-- UTC: 2026-12-26T10:20:50Z
-- SHA: 3712a2e44f53f031dec46cd9fd199d661ca4bcd8
-- Model: GPT-6
-- A fixed point with positive-volume basin carries a physical measure.
-- Density and the case of general transitive attractors remain open here.
open OMA.S_mo_459820 Filter MeasureTheory Set
open scoped Topology

theorem OMA.partial_1 {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) (φ : ℝ → M → M)
    (hc : Continuous (Function.uncurry φ)) (p : M) (hp : ∀ t, φ t p = p)
    (hb : 0 < μ (basin φ {p})) : HasPhysicalMeasure μ φ {p} := by
  have ct (t : ℝ) : Continuous (φ t) := hc.comp (continuous_const.prodMk continuous_id)
  refine ⟨Measure.dirac p, inferInstance, by simp, fun t => ?_, ?_⟩
  · rw [Measure.map_dirac' (ct t).measurable p, hp]
  refine hb.trans_le (measure_mono ?_)
  intro x hx
  refine ⟨hx, fun f => ?_⟩
  have hxp : Tendsto (fun t => φ t x) atTop (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa [basin, Metric.infDist_singleton] using hx
  have cx : Continuous (fun t => φ t x) := hc.comp (continuous_id.prodMk continuous_const)
  have lim : Tendsto (fun T : ℝ => ∫ s in (0:ℝ)..1, f (φ (T*s) x)) atTop
      (𝓝 (∫ _s in (0:ℝ)..1, f p)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => ‖f‖) (Eventually.of_forall fun T =>
        (f.continuous.comp (cx.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
      (Eventually.of_forall fun T => Eventually.of_forall fun s _ => f.norm_coe_le_norm _)
      intervalIntegrable_const (Eventually.of_forall fun s hs => ?_)
    rw [uIoc_of_le zero_le_one] at hs
    exact (f.continuous.continuousAt.tendsto.comp hxp).comp
      (tendsto_id.atTop_mul_const hs.1)
  rw [integral_dirac]
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  simpa [smul_eq_mul, div_eq_inv_mul] using
    (intervalIntegral.integral_comp_mul_left (fun t => f (φ t x))
      (a := 0) (b := 1) ht.ne')
