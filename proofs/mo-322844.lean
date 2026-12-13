import OMAStatements.S_mo_322844
import Mathlib

-- Problem: mo-322844
-- Upstream: https://mathoverflow.net/questions/322844
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_322844.main := by
  intro H _ Γ _ f
  constructor
  · intro a b x y
    unfold OMA.S_mo_322844.automorphicKernel
    apply Fintype.sum_equiv ((Equiv.mulLeft a⁻¹).trans (Equiv.mulRight b))
    intro g
    simp [mul_assoc]
  · intro hf x y
    unfold OMA.S_mo_322844.automorphicKernel
    rw [star_sum]
    apply Fintype.sum_equiv (Equiv.inv Γ)
    intro g
    rw [← hf]
    simp [mul_assoc]
