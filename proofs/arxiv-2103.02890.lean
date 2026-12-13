import OMAStatements.S_arxiv_2103_02890
import Mathlib

-- Problem: arxiv-2103.02890
-- Upstream: https://arxiv.org/abs/2103.02890
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory Set Metric
open scoped ENNReal NNReal InnerProductSpace


open OMA.S_arxiv_2103_02890

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2103_02890.main) := by
  intro h
  let μ : Measure (Space 1) := (⊤ : ℝ≥0∞) • Measure.dirac 0
  have hb : areaBounded 0 1 1 1 μ := by
    refine ⟨0, ?_⟩
    intro f _ _
    have ha : area μ 1 f = fun _ => 0 := by
      funext ζ
      have hz : (0 : Space 1) ∉ approach ζ := by simp [approach]
      have hr : μ.restrict (approach ζ) = 0 := by
        apply Measure.restrict_eq_zero.mpr
        simp [μ, Measure.smul_apply, hz]
      simp [area, hr]
    rw [ha]
    simp [inLp, pIntegral]
  obtain ⟨C, hc⟩ := ((h 1 0 1 1 1 1 μ (by norm_num) (by norm_num)
    one_pos one_pos one_pos one_pos).1 le_rfl le_rfl).mp hb
  specialize hc 0 (by simp [OMA.S_arxiv_2103_02890.ball])
  have ht : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr one_pos) (Real.cosh_pos _)
  have hz : (0 : Space 1) ∈ bergmanBall 0 1 := by
    simp [bergmanBall, OMA.S_arxiv_2103_02890.ball, ht]
  have hm : μ (bergmanBall 0 1) = ⊤ := by
    simp [μ, Measure.smul_apply, hz]
  have hv : weightedVolume 1 0 (bergmanBall 0 1) < ⊤ := by
    apply lt_of_le_of_lt (measure_mono (subset_univ _))
    unfold weightedVolume OMA.S_arxiv_2103_02890.normalize
    rw [Measure.smul_apply, smul_eq_mul]
    exact lt_of_le_of_lt (ENNReal.inv_mul_le_one _) ENNReal.one_lt_top
  unfold rho at hc
  rw [hm, ENNReal.top_div_of_ne_top hv.ne] at hc
  simp at hc
