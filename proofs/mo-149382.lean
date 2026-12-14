import OMAStatements.S_mo_149382
import Mathlib

-- Problem: mo-149382
-- Upstream: https://mathoverflow.net/questions/149382
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_149382.main := by
  intro n hn
  exact Polynomial.cyclotomic.irreducible_rat hn
