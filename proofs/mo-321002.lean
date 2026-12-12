import OMAStatements.S_mo_321002
import Mathlib

-- Problem: mo-321002
-- Upstream: https://mathoverflow.net/questions/321002
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_321002.main := by
  intro K E L _ _ _ _ _ _ _ _ _
  constructor
  · refine ⟨(Units.map (Algebra.norm K : L →* K)).range, fun k => ?_⟩
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, Units.ext hx⟩
  · intro x
    refine ⟨Units.map (Algebra.norm E : L →* E) x, ?_⟩
    change Algebra.norm K (Algebra.norm E (x : L)) = _
    exact Algebra.norm_norm
