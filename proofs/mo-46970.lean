import OMAStatements.S_mo_46970
import Mathlib

-- Problem: mo-46970
-- Upstream: https://mathoverflow.net/questions/46970
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_46970.main := by
  rintro ⟨f, hf⟩
  have h := Set.countable_range f
  rw [hf.range_eq] at h
  exact Cardinal.not_countable_real h
