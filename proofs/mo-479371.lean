import OMAStatements.S_mo_479371
import Mathlib

-- Problem: mo-479371
-- Upstream: https://mathoverflow.net/questions/479371
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_479371.main := by
  intro R P _ _ _ I
  have vanish (a : P) (ha : a ∈ I) (m : KaehlerDifferential R P) :
      (a • m) ⊗ₜ[P] (1 : P ⧸ I) = 0 := by
    rw [TensorProduct.smul_tmul]
    have h : a • (1 : P ⧸ I) = 0 := by
      rw [Algebra.smul_def, mul_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
    rw [h, TensorProduct.tmul_zero]
  have linear (p a : P) (ha : a ∈ I) :
      KaehlerDifferential.D R P (p * a) ⊗ₜ[P] (1 : P ⧸ I) =
        p • (KaehlerDifferential.D R P a ⊗ₜ[P] (1 : P ⧸ I)) := by
    rw [Derivation.leibniz, TensorProduct.add_tmul, vanish a ha, add_zero,
      TensorProduct.smul_tmul']
  refine ⟨?_, linear⟩
  intro x hx
  rw [pow_two] at hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    rw [linear a b hb, TensorProduct.smul_tmul', vanish a ha]
  · intro a b ha hb
    rw [map_add, TensorProduct.add_tmul, ha, hb, add_zero]
