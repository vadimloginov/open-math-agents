import OMAStatements.S_mo_324638
import Mathlib

-- Problem: mo-324638
-- Upstream: https://mathoverflow.net/questions/324638
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_324638 NormedSpace
open scoped Matrix.Norms.L2Operator

namespace OMA.Aux_mo_324638

noncomputable def curve {n : ℕ} (a : FiberLie n) : GaugeCurve a where
  matrix t := exp (t • (a : FiberMatrix n))
  isUnitary t := by
    let _ : NormedAlgebra ℚ (FiberMatrix n) := .restrictScalars ℚ ℂ _
    exact exp_mem_unitary_of_mem_skewAdjoint ((FiberLie n).smul_mem t a.property)
  atZero := by simp
  velocity := by simpa using hasDerivAt_exp_smul_const (a : FiberMatrix n) (0 : ℝ)

end OMA.Aux_mo_324638

theorem OMA.solution : type_of% @OMA.S_mo_324638.main := by
  intro n _
  have derivatives (a s : FiberLie n) (g : GaugeCurve a) :
      HasDerivAt (orbitValue g s) (fiberBracket a s) 0 ∧
      HasDerivAt (quotientValue g s) 0 0 := by
    constructor
    · have ha : star (a : FiberMatrix n) = -(a : FiberMatrix n) := a.property
      simpa [fiberBracket, g.atZero, ha, sub_eq_add_neg] using!
        (g.velocity.mul_const (s : FiberMatrix n)).mul g.velocity.star
    · have he : quotientValue g s = fun _ => (s : FiberMatrix n) := by
        funext t
        have hu := (Unitary.mem_iff.mp (g.isUnitary t)).1
        unfold quotientValue orbitValue
        rw [← mul_assoc, ← mul_assoc, hu, one_mul, mul_assoc, hu, mul_one]
      rw [he]
      exact hasDerivAt_const _ _
  refine ⟨derivatives, ?_⟩
  intro T L _ _ _ _ C evaluate _ θ fundamental split B vanish vertical
  refine ⟨B.comp fundamental, ⟨?_, ?_⟩, ?_⟩
  · apply LinearMap.ext
    intro v
    have h := vanish (v - fundamental (θ v)) (by rw [map_sub, split, sub_self])
    rw [map_sub] at h
    exact sub_eq_zero.mp h
  · intro ξ s
    let g := OMA.Aux_mo_324638.curve (evaluate ξ)
    obtain ⟨ho, hq⟩ := derivatives _ s g
    rw [LinearMap.comp_apply, vertical ξ s g, ho.deriv, hq.deriv, sub_zero]
  · intro Φ h
    apply LinearMap.ext
    intro η
    rw [LinearMap.comp_apply, h.1, LinearMap.comp_apply, split]
