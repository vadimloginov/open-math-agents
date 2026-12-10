import OMAStatements.S_mo_15460
import Mathlib

-- Problem: mo-15460
-- Upstream: https://mathoverflow.net/questions/15460
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_15460.main := by
  intro R _ _ f P hp hl hc hd h0 hu
  exact Polynomial.IsEisensteinAt.irreducible ⟨hl, hc _, h0⟩ hp hu hd
