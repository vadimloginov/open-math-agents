import OMAStatements.S_mo_384527
import Mathlib

-- Problem: mo-384527
-- Upstream: https://mathoverflow.net/questions/384527
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_384527.main := by
  intro m n P
  ext z
  simp only [Set.mem_ofPred_eq, map_sum, map_pow]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (MvPolynomial.eval z (P i)))]
  simp
