import OMAStatements.S_mo_355093
import Mathlib

-- Problem: mo-355093
-- Upstream: https://mathoverflow.net/questions/355093
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_355093.main := by
  have h : ∀ t : Fin 16, t ≠ 0 → 4 ≤ OMA.S_mo_355093.componentDegree t := by decide +kernel
  have h1 : OMA.S_mo_355093.componentDegree 1 = 4 := by decide +kernel
  refine ⟨⟨1, by decide, h1⟩, ?_⟩
  rintro d ⟨t, ht, rfl⟩
  exact h t ht
