import OMAStatements.S_mo_325252
import Mathlib

-- Problem: mo-325252
-- Upstream: https://mathoverflow.net/questions/325252
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_325252.main := by
  intro G A _ _ _ ρ g h a
  refine ⟨?_, ?_⟩
  · rw [map_one]; rfl
  · rw [map_mul]; rfl
