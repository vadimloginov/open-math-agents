import OMAStatements.S_mo_29099
import Mathlib

-- Problem: mo-29099
-- Upstream: https://mathoverflow.net/questions/29099
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Real
open scoped ContDiff


open OMA.S_mo_29099

theorem OMA.solution : type_of% @OMA.S_mo_29099.main := by
  constructor
  · rintro ⟨f, g, hf, hg, hc⟩
    unfold HasCurvature at hc
    have h := MeasureTheory.integral2_divergence_prod_of_hasFDerivAt f g
      (fderiv ℝ f) (fderiv ℝ g) 0 0 1 1
      hf.1.continuous.continuousOn hg.1.continuous.continuousOn
      (fun x _ => (hf.1.differentiable (by simp) x).hasFDerivAt)
      (fun x _ => (hg.1.differentiable (by simp) x).hasFDerivAt)
      (by
        simp only [hc]
        exact continuous_const.continuousOn.integrableOn_compact
          (isCompact_uIcc.prod isCompact_uIcc))
    have fx (y : ℝ) : f (1, y) = f (0, y) := by simpa using hf.2.1 0 y
    have gy (x : ℝ) : g (x, 1) = g (x, 0) := by simpa using hg.2.2 x 0
    simp only [hc, fx, gy, intervalIntegral.integral_const, sub_zero, one_smul,
      sub_self, zero_add] at h
    linarith [Real.pi_pos]
  · refine ⟨fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_⟩
    · exact ⟨contDiff_const, fun _ _ => rfl, fun _ _ => rfl⟩
    · exact ⟨contDiff_const, fun _ _ => rfl, fun _ _ => rfl⟩
    · simp [HasCurvature]
    · rw [neg_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I]
      simp [holonomy]
