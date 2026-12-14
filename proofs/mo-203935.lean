import OMAStatements.S_mo_203935
import Mathlib

-- Problem: mo-203935
-- Upstream: https://mathoverflow.net/questions/203935
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_203935.main := by
  intro Ω m μ hμ X hint hindep hident
  exact ProbabilityTheory.strong_law_ae X hint hindep hident
