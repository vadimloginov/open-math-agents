import OMAStatements.S_mo_147345
import Mathlib

-- Problem: mo-147345
-- Upstream: https://mathoverflow.net/questions/147345
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_147345.main := by
  intro n H p hH hp heq t
  have hd (x : ℝ) : HasDerivAt (fun s => ∑ i, p s i) 0 x := by
    have hi (i : Fin n) : HasDerivAt (fun s => p s i) (H.mulVec (p x) i) x := by
      rw [← heq x i]
      exact (hp i x).hasDerivAt
    apply (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hi i)).congr_deriv
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, hH]
  exact is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) t 0
