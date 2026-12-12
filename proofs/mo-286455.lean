import OMAStatements.S_mo_286455
import Mathlib

-- Problem: mo-286455
-- Upstream: https://mathoverflow.net/questions/286455
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_286455.main := by
  constructor
  · intro R _ m n _ _ _ _ A B C D _
    exact Matrix.det_fromBlocks₁₁ A B C D
  · intro R _ m n _ _ _ _ A A' B C D S' hA hA' hS hS'
    rw [Matrix.sub_mul, sub_eq_iff_eq_add] at hS
    rw [Matrix.mul_sub, sub_eq_iff_eq_add] at hS'
    refine ⟨Matrix.fromBlocks (A' + A' * B * S' * C * A') (-(A' * B * S'))
      (-(S' * C * A')) S', ?_, ?_, rfl⟩
    · rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      simp only [Matrix.mul_add, Matrix.mul_neg, ← Matrix.mul_assoc, hA, Matrix.one_mul,
        hS, Matrix.add_mul]
      abel_nf
    · simp only [Matrix.mul_assoc] at hS'
      rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, hA', Matrix.mul_one,
        hS', Matrix.mul_add]
      abel_nf
