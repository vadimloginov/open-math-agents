import OMAStatements.S_mo_308699
import Mathlib

-- Problem: mo-308699
-- Upstream: https://mathoverflow.net/questions/308699
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_308699.main := by
  intro k _ n g hg
  have hi : OMA.S_mo_308699.isUpperTri (↑g⁻¹ : Matrix (Fin n) (Fin n) k) := by
    let _ := g.invertible
    have ht : Matrix.BlockTriangular (↑g : Matrix (Fin n) (Fin n) k) id :=
      fun {i j} h => hg i j h
    rw [Matrix.GeneralLinearGroup.coe_inv]
    intro i j h
    exact Matrix.blockTriangular_inv_of_blockTriangular ht (i := i) (j := j) h
  refine ⟨hi, ?_⟩
  intro X hx i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : j < a
  · rw [hg a j ha, mul_zero]
  rw [Matrix.mul_apply]
  apply mul_eq_zero_of_left
  apply Finset.sum_eq_zero
  intro b _
  by_cases hb : b < i
  · rw [hi i b hb, zero_mul]
  rw [hx b a (by omega), mul_zero]
