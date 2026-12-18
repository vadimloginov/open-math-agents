import OMAStatements.S_mo_442646
import Mathlib

-- Problem: mo-442646
-- Upstream: https://mathoverflow.net/questions/442646
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_442646.main := by
  intro A _
  exact ⟨norm_star, star_smul, star_star, fun a => CStarRing.norm_star_mul_self⟩
