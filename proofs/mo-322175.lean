import OMAStatements.S_mo_322175
import Mathlib

-- Problem: mo-322175
-- Upstream: https://mathoverflow.net/questions/322175
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_322175.main := by
  intro G _ _ p _ P Q hQ hN
  exact inf_eq_left.mp ((hQ.inf_normalizer_sylow P).symm.trans (inf_eq_left.mpr hN))
