import OMAStatements.S_mo_466018
import Mathlib

-- Problem: mo-466018
-- Upstream: https://mathoverflow.net/questions/466018
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_466018.main := by
  intro p hp
  exact ⟨PadicInt.maximalIdeal_eq_span_p (p := p), ⟨PadicInt.residueField (p := p)⟩⟩
