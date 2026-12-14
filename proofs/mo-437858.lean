import OMAStatements.S_mo_437858
import Mathlib

-- Problem: mo-437858
-- Upstream: https://mathoverflow.net/questions/437858
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_437858.main := by
  intro a p ha
  exact ⟨p.summable_iff.mpr ha, p.tsum_eq a⟩
