import OMAStatements.S_mo_279253
import Mathlib

-- Problem: mo-279253
-- Upstream: https://mathoverflow.net/questions/279253
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_279253.main := by
  intro k R G _ _ _ _ _ _ _ h
  refine ⟨fun x => (Fintype.card G : k)⁻¹ • ∑ g : G, g • x, ?_, ?_, ?_, ?_⟩
  · intro x g
    rw [smul_comm g, Finset.smul_sum]
    congr 1
    simp only [← mul_smul]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun u : G => u • x)
  · intro a ha
    simp only [ha, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ h]
  · intro x y
    simp only [smul_add, Finset.sum_add_distrib]
  · intro a x ha
    simp only [smul_mul', ha, ← Finset.mul_sum, mul_smul_comm]
