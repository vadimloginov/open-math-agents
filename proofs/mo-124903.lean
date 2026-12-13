import OMAStatements.S_mo_124903
import Mathlib

-- Problem: mo-124903
-- Upstream: https://mathoverflow.net/questions/124903
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory Filter
open scoped ENNReal NNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_124903.main := by
  intro Ω F P inst G hsub D d hD hd hbound hlim hmean
  obtain ⟨C, hC⟩ := hbound
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hui : UnifIntegrable D 1 P := by
    intro ε hε
    let r := 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal
    have hr : 0 < r := by norm_num [r]
    have ht : Tendsto (fun x : ℝ => (C : ℝ≥0∞) * ENNReal.ofReal x ^ r)
        (𝓝[>] 0) (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul
        ((ENNReal.continuous_rpow_const (y := r)).comp ENNReal.continuous_ofReal |>.tendsto 0)
        (a := (C : ℝ≥0∞)) (by simp)
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hr] using h.mono_left nhdsWithin_le_nhds
    obtain ⟨δ, hδ, hsmall⟩ := (Eventually.and (eventually_mem_nhdsWithin)
      (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε)))).exists
    refine ⟨δ, hδ, ?_⟩
    intro i s hs hμ
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hs]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp
      (hD i).1.restrict).trans ?_
    rw [Measure.restrict_apply_univ]
    exact le_trans (mul_le_mul' ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hC i))
      (ENNReal.rpow_le_rpow hμ hr.le)) hsmall.le
  have ht := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun i => (hD i).1) (hd.mono_exponent hp) hui hlim
  apply (eLpNorm_eq_zero_iff integrable_condExp.aestronglyMeasurable one_ne_zero).mp
  apply le_antisymm _ bot_le
  refine le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall fun i => ?_)
  have he := (condExp_sub ((hD i).integrable hp) (hd.integrable hp) G).trans
    ((hmean i).sub (EventuallyEq.refl _ _))
  have hb := eLpNorm_condExp_le_eLpNorm (μ := P) (m := G) (D i - d) (le_refl 1)
  rw [eLpNorm_congr_ae he, zero_sub, eLpNorm_neg] at hb
  exact hb
