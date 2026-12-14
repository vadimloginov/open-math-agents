import OMAStatements.S_mo_507198
import Mathlib

-- Problem: mo-507198
-- Upstream: https://mathoverflow.net/questions/507198
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_507198.main := by
  exact riemannZeta_neg_nat_eq_bernoulli
