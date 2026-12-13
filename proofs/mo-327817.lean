import OMAStatements.S_mo_327817
import Mathlib

-- Problem: mo-327817
-- Upstream: https://mathoverflow.net/questions/327817
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_327817

theorem bound (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (hn : 1 ≤ n)
    (A : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) (lam : 𝕜) :
    ‖lam‖ - ‖A‖ ≤ OMA.S_mo_327817.minSingularValue 𝕜
      (A + lam • ContinuousLinearMap.id 𝕜 _) := by
  apply le_csInf
  · exact ⟨_, EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : 𝕜), by simp, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    change ‖lam‖ - ‖A‖ ≤ ‖A v + lam • v‖
    have h := A.le_opNorm v
    rw [hv, mul_one] at h
    have ht := norm_sub_le (A v + lam • v) (A v)
    rw [add_sub_cancel_left, norm_smul, hv, mul_one] at ht
    linarith

end OMA.Aux_mo_327817

theorem OMA.solution : type_of% @OMA.S_mo_327817.main := by
  exact ⟨OMA.Aux_mo_327817.bound ℝ, OMA.Aux_mo_327817.bound ℂ⟩
