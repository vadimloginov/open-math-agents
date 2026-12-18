import OMAStatements.S_mo_267757
import Mathlib

-- Problem: mo-267757
-- Upstream: https://mathoverflow.net/questions/267757
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_267757.main := by
  intro E _ _
  exact ⟨fun x y => norm_add_le x y, fun c x => by rw [norm_smul, Real.norm_eq_abs]⟩
