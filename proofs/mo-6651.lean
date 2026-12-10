import OMAStatements.S_mo_6651
import Mathlib

-- Problem: mo-6651
-- Upstream: https://mathoverflow.net/questions/6651
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_6651.main := by
  intro p hp
  exact Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp
