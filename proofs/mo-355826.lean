import OMAStatements.S_mo_355826
import Mathlib

-- Problem: mo-355826
-- Upstream: https://mathoverflow.net/questions/355826
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_355826.main := by
  intro n R1 R2 Ric T h1 h2
  apply sub_eq_zero.mpr
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (f := fun j p => R1 j _ p j * T _ p)]
  simp_rw [Finset.sum_comm (f := fun k q => R2 _ k k q * T q _)]
  simp_rw [← Finset.sum_mul, h1, h2]
  exact Finset.sum_comm
