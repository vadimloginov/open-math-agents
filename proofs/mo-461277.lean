import OMAStatements.S_mo_461277
import Mathlib

-- Problem: mo-461277
-- Upstream: https://mathoverflow.net/questions/461277
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_461277.main := by
  exact ⟨fermatLastTheoremThree, fermatLastTheoremFour⟩
