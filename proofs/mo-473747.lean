import OMAStatements.S_mo_473747
import Mathlib

-- Problem: mo-473747
-- Upstream: https://mathoverflow.net/questions/473747
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



private theorem OMA.S_mo_473747.main : type_of% @_root_.main := @_root_.main

theorem OMA.solution : type_of% @OMA.S_mo_473747.main := by
  intro n f x
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin n)), Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    Pi.basisFun_apply, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp
