import OMAStatements.S_mo_80765
import Mathlib

-- Problem: mo-80765
-- Upstream: https://mathoverflow.net/questions/80765
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_80765.main := by
  intro K V _ _ _
  refine ⟨Module.Basis.ofVectorSpaceIndex K V, ?_,
    Module.Basis.ofVectorSpaceIndex.linearIndependent K V⟩
  rw [← Module.Basis.range_ofVectorSpace K V]
  exact (Module.Basis.ofVectorSpace K V).span_eq
