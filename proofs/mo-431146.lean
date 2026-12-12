import OMAStatements.S_mo_431146
import Mathlib

-- Problem: mo-431146
-- Upstream: https://mathoverflow.net/questions/431146
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_431146.main := by
  intro X _ _
  exact CompactT2.Projective.extremallyDisconnected StoneCech.projective
