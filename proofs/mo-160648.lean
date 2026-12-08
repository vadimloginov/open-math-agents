import OMAStatements.S_mo_160648
import Mathlib

-- Problem: mo-160648
-- Upstream: https://mathoverflow.net/questions/160648
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux160648
open MeasureTheory ProbabilityTheory

theorem key (α p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ)
    (h : μ = ENNReal.ofReal (1 - p) • μ.map (fun x : ℝ => x - cdf (gaussianReal 0 1) (α * x)) +
        ENNReal.ofReal p • μ.map (fun x : ℝ => x - cdf (gaussianReal 0 1) (α * x) + 1)) :
    ∫ x, cdf (gaussianReal 0 1) (α * x) ∂μ = p := by
  set F : ℝ → ℝ := fun x => cdf (gaussianReal 0 1) (α * x) with hFdef
  have hFm : Measurable F :=
    (cdf (gaussianReal 0 1)).mono.measurable.comp (measurable_const.mul measurable_id)
  have hFi : Integrable F μ := by
    refine (integrable_const (1:ℝ)).mono' hFm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [cdf_nonneg (gaussianReal 0 1) (α * x), cdf_le_one (gaussianReal 0 1) (α * x)]
  have hg1m : Measurable (fun x : ℝ => x - F x) := measurable_id.sub hFm
  have hg2m : Measurable (fun x : ℝ => x - F x + 1) := hg1m.add_const 1
  have hg1i : Integrable (fun x : ℝ => x - F x) μ := hint.sub hFi
  have hg2i : Integrable (fun x : ℝ => x - F x + 1) μ := hg1i.add (integrable_const 1)
  have hi1 : Integrable (fun x : ℝ => x) (μ.map (fun x : ℝ => x - F x)) :=
    (integrable_map_measure aestronglyMeasurable_id hg1m.aemeasurable).2 hg1i
  have hi2 : Integrable (fun x : ℝ => x) (μ.map (fun x : ℝ => x - F x + 1)) :=
    (integrable_map_measure aestronglyMeasurable_id hg2m.aemeasurable).2 hg2i
  have e := congrArg (fun ν => ∫ x, x ∂ν) h
  rw [integral_add_measure (hi1.smul_measure ENNReal.ofReal_ne_top)
      (hi2.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    integral_map (f := fun y : ℝ => y) hg1m.aemeasurable aestronglyMeasurable_id,
    integral_map (f := fun y : ℝ => y) hg2m.aemeasurable aestronglyMeasurable_id,
    integral_add hg1i (integrable_const 1), integral_sub hint hFi,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hp0] at e
  have hc : ∫ _ : ℝ, (1:ℝ) ∂μ = 1 := by simp
  rw [hc] at e
  rw [smul_eq_mul, smul_eq_mul] at e
  show ∫ x, F x ∂μ = p
  linear_combination e

end OMA.Aux160648

theorem OMA.solution : type_of% @OMA.S_mo_160648.main := by
  intro α p hp0 hp1 μ hμ hint h
  exact OMA.Aux160648.key α p hp0 hp1 μ hint h
