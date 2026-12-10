import OMAStatements.S_mo_412008
import Mathlib

-- Problem: mo-412008
-- Upstream: https://mathoverflow.net/questions/412008
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_412008.main := by
  intro f g a b hab hfc hfd hgc hgd
  exact exists_ratio_deriv_eq_ratio_slope f hab hfc hfd g hgc hgd
