import OMAStatements.S_mo_244271
import Mathlib

-- Problem: mo-244271
-- Upstream: https://mathoverflow.net/questions/244271
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_244271.main := by
  intro B _ _ E hE
  have he : interior (E : Set B) = ∅ := by
    by_contra h
    exact hE (E.eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.mpr h))
  refine ⟨he, fun hc => ?_⟩
  rw [IsNowhereDense, hc.closure_eq, he]
