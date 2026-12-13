import OMAStatements.S_mo_401398
import Mathlib

-- Problem: mo-401398
-- Upstream: https://mathoverflow.net/questions/401398
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_401398.main := by
  intro h
  open MvPolynomial in
    obtain ⟨x, hx, he⟩ := h 3 2 (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) (by decide) (by decide)
      (((isHomogeneous_X_pow _ _).add (isHomogeneous_X_pow _ _)).add (isHomogeneous_X_pow _ _))
  simp only [map_add, map_pow, MvPolynomial.eval_X] at he
  apply hx
  funext i
  change x i = 0
  apply sq_eq_zero_iff.mp
  fin_cases i <;> linarith! [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
