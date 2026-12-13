import OMAStatements.S_mo_359527
import Mathlib

-- Problem: mo-359527
-- Upstream: https://mathoverflow.net/questions/359527
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory


open OMA.S_mo_359527

theorem OMA.solution : type_of% @OMA.S_mo_359527.main := by
  have diff : ∀ (φ χ h : ℝ → ℝ) (b x : ℝ),
      Differentiable ℝ φ → Differentiable ℝ χ → Continuous h →
      HasDerivAt (greenIntegral φ χ h b) (greenDerivIntegral φ χ h b x) x := by
    intro φ χ h b x hφ hχ hh
    have p := hφ.continuous.mul hh
    have q := hχ.continuous.mul hh
    have left := intervalIntegral.integral_hasDerivAt_right
      (p.intervalIntegrable 0 x) (p.stronglyMeasurableAtFilter _ _) p.continuousAt
    have right := intervalIntegral.integral_hasDerivAt_left
      (q.intervalIntegrable x b) (q.stronglyMeasurableAtFilter _ _) q.continuousAt
    have d := ((hχ x).hasDerivAt.mul left).add ((hφ x).hasDerivAt.mul right)
    unfold greenIntegral greenDerivIntegral
    convert d using 1
    all_goals try rfl
    simp only [Pi.mul_apply]
    ring
  refine ⟨diff, ?_⟩
  intro φ χ h u b z lam hφ hχ hh hu heq x
  have d := diff φ χ h b x hφ hχ hh
  rw [funext heq] at d
  exact d.unique ((hu x).hasDerivAt.div_const (z - lam))
