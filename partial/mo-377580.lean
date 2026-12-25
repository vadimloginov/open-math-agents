import Mathlib
-- ID: mo-377580
-- UTC: 2026-12-25T22:53:10Z
-- SHA: d838cb0c4501e5abc44c14178a52d403d8a6c466
-- Model: GPT-6
-- Variable-scale mass ratios at density points. Still needed: integrality
-- of k and countable C¹ rectifiability from the density hypothesis.
open Filter MeasureTheory
open scoped Topology MeasureTheory
theorem OMA.partial_1 {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (S : Set M) (x : M) (k L : ℝ) (hL : 0 < L)
    (h : Tendsto (fun r : ℝ => (μH[k] (S ∩ Metric.ball x r)).toReal / r ^ k)
      (𝓝[>] 0) (𝓝 L))
    (a : ℝ → ℝ) (c : ℝ) (hc : 0 < c) (ha : Tendsto a (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun r : ℝ => (μH[k] (S ∩ Metric.ball x (a r * r))).toReal /
      (μH[k] (S ∩ Metric.ball x r)).toReal) (𝓝[>] 0) (𝓝 (c ^ k)) := by
  let m := fun r : ℝ => (μH[k] (S ∩ Metric.ball x r)).toReal
  change Tendsto (fun r => m r / r ^ k) _ _ at h
  have pos := ha.eventually (lt_mem_nhds hc)
  have ht : Tendsto (fun r => a r * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using ha.mul (tendsto_id.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)), ?_⟩
    filter_upwards [pos, self_mem_nhdsWithin] with r hr hr'
    exact mul_pos hr hr'
  have H := ((h.comp ht).div h hL.ne').mul (ha.rpow_const (p := k) (.inl hc.ne'))
  rw [div_self hL.ne', one_mul] at H
  apply H.congr'
  filter_upwards [pos, self_mem_nhdsWithin, h.eventually (lt_mem_nhds hL)] with r hr hr' hm
  change 0 < r at hr'
  change 0 < a r at hr
  change 0 < m r / r ^ k at hm
  change m (a r * r) / (a r * r) ^ k / (m r / r ^ k) * a r ^ k = m (a r * r) / m r
  rw [Real.mul_rpow hr.le hr'.le]
  have hm' := (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hr' k)).mp hm
  field_simp
#print axioms OMA.partial_1
