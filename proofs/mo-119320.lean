import OMAStatements.S_mo_119320
import Mathlib

-- Problem: mo-119320
-- Upstream: https://mathoverflow.net/questions/119320
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_119320.main := by
  refine ⟨{
    toFun := fun q => !![q.re + q.imI, q.imJ + q.imK; q.imJ - q.imK, q.re - q.imI]
    invFun := fun M => ⟨(M 0 0 + M 1 1) / 2, (M 0 0 - M 1 1) / 2,
      (M 0 1 + M 1 0) / 2, (M 0 1 - M 1 0) / 2⟩
    left_inv := by
      intro q
      ext <;> simp
    right_inv := by
      intro M
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    map_mul' := by
      intro p q
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    map_add' := by
      intro p q
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    commutes' := by
      intro r
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [QuaternionAlgebra.algebraMap_eq] <;> rfl
  }⟩
