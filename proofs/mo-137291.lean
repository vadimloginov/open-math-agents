import OMAStatements.S_mo_137291
import Mathlib

-- Problem: mo-137291
-- Upstream: https://mathoverflow.net/questions/137291
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open scoped Kronecker
open OMA.S_mo_137291

theorem OMA.solution : type_of% @OMA.S_mo_137291.main := by
  intro R inst m k
  have ident (P : Matrix (Fin m) (Fin m) R) :
      kTheoryProd P (1 : Matrix (Fin k) (Fin k) R) = 1 := by
    unfold kTheoryProd
    rw [← Matrix.add_kronecker, add_sub_cancel, Matrix.one_kronecker_one]
  have mult (P : Matrix (Fin m) (Fin m) R) (A B : Matrix (Fin k) (Fin k) R)
      (h : P * P = P) : kTheoryProd P A * kTheoryProd P B = kTheoryProd P (A * B) := by
    have hr : P * (1 - P) = 0 := by rw [mul_sub, mul_one, h, sub_self]
    have hl : (1 - P) * P = 0 := by rw [sub_mul, one_mul, h, sub_self]
    have hc : (1 - P) * (1 - P) = 1 - P := by rw [mul_sub, mul_one, hl, sub_zero]
    unfold kTheoryProd
    rw [add_mul, mul_add, mul_add]
    simp only [← Matrix.mul_kronecker_mul, h, hr, hl, hc, Matrix.zero_kronecker,
      add_zero, zero_add, one_mul]
  refine ⟨fun P A B h => ⟨ident P, mult P A B h⟩, ?_, ?_, ?_⟩
  · intro P A B h hab hba
    rw [mult P A B h, mult P B A h, hab, hba, ident]
    exact ⟨rfl, rfl⟩
  · intro P Q A _ _ hpq _
    constructor
    · unfold kTheoryProd
      rw [Matrix.zero_kronecker, sub_zero, Matrix.one_kronecker_one, zero_add]
    · have hr : P * (1 - Q) = P := by rw [mul_sub, mul_one, hpq, sub_zero]
      have hl : (1 - P) * Q = Q := by rw [sub_mul, one_mul, hpq, sub_zero]
      have hc : (1 - P) * (1 - Q) = 1 - (P + Q) := by
        rw [mul_sub, mul_one, hl, sub_add_eq_sub_sub]
      unfold kTheoryProd
      rw [add_mul, mul_add, mul_add]
      simp only [← Matrix.mul_kronecker_mul, hpq, hr, hl, hc, Matrix.zero_kronecker,
        zero_add, one_mul, mul_one, Matrix.add_kronecker, add_assoc]
  · intro P U W A V Z hu hv
    have hc : U * (1 - P) * W = 1 - U * P * W := by
      rw [mul_sub, mul_one, sub_mul, hu]
    unfold kTheoryProd
    rw [mul_add, add_mul]
    simp only [← Matrix.mul_kronecker_mul, mul_one, hc, hv]
