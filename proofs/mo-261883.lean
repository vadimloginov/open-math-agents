import OMAStatements.S_mo_261883
import Mathlib

-- Problem: mo-261883
-- Upstream: https://mathoverflow.net/questions/261883
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_261883.main := by
  intro X _ u a φ hφ hu
  exact hu.comp hφ.tendsto_atTop
