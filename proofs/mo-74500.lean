import OMAStatements.S_mo_74500
import Mathlib

-- Problem: mo-74500
-- Upstream: https://mathoverflow.net/questions/74500
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_74500.main := by
  intros A B M₁ M₂ M₃ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ α β
  refine ⟨?_, fun h => h, fun h => h⟩
  intro h
  ext x
  change x ∈ LinearMap.range α ↔ x ∈ LinearMap.ker β
  rw [h]
