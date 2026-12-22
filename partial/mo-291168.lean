import OMAStatements.S_mo_291168
import Mathlib
-- ID: mo-291168
-- UTC: 2026-12-22T19:32:27Z
-- SHA: fa78a56d02e51291c27af77c46e10ad873e01c2c
-- Upstream: cf4088415c8f999aee823a77718abb2a3b7f32ba
-- Model: GPT-6
-- Remaining: absence of eigenvectors and the critical spectral measure.
open OMA.S_mo_291168 Complex
theorem OMA.partial_1 (α lam : ℝ) : IsSelfAdjoint (magneticLaplacian α lam) := by
  have pair (u v : H →ₗᵢ[ℂ] H) (h : ∀ x, u (v x) = x) :
      IsSelfAdjoint (u.toContinuousLinearMap + v.toContinuousLinearMap) := by
    have e : star u.toContinuousLinearMap = v.toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro x
      apply ext_inner_right ℂ
      intro y
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      exact (congrArg (fun z => inner ℂ z (u y)) (h x).symm).trans (u.inner_map_map _ _)
    rw [← e]
    exact IsSelfAdjoint.add_star_self _
  unfold magneticLaplacian
  dsimp only
  apply IsSelfAdjoint.add
  · apply pair
    intro x
    ext p
    simp [magShift, intShift, ← mul_assoc, ← Complex.exp_add]
  · apply IsSelfAdjoint.smul
    · simp [IsSelfAdjoint]
    · apply pair
      intro x
      ext p
      simp [magShift, intShift, ← mul_assoc, ← Complex.exp_add]
