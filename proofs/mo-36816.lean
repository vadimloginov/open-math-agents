import OMAStatements.S_mo_36816
import Mathlib

-- Problem: mo-36816
-- Upstream: https://mathoverflow.net/questions/36816
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_36816.main := by
  exact MvPolynomial.esymmAlgHom_fin_bijective ℚ
