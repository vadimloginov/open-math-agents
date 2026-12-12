import OMAStatements.S_mo_363595
import Mathlib

-- Problem: mo-363595
-- Upstream: https://mathoverflow.net/questions/363595
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_363595.main := by
  intro R _ M _ _ d
  apply forall_congr'
  intro n
  rw [← LinearMap.range_le_ker_iff, Submodule.Quotient.subsingleton_iff,
    Submodule.comap_subtype_eq_top, and_comm, ← le_antisymm_iff]
