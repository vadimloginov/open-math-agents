import OMAStatements.S_mo_300516
import Mathlib

-- Problem: mo-300516
-- Upstream: https://mathoverflow.net/questions/300516
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_300516.main := by
  intro V _ _ α hadd hsmul hinv hinner
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c v₁ v₂ w
    rw [hadd, inner_add_left, hsmul, inner_smul_left]
    simp
  · intro c v w₁ w₂
    exact ⟨inner_add_right .., inner_smul_right ..⟩
  · intro v w
    simpa only [hinv] using hinner v (α w)
  · intro v h
    apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
    rw [← hinner v v]
    exact h (α v)
  · intro V₁ V₂ _ _ _ _ p
    ext <;> simp [smul_smul, Complex.I_mul_I]
