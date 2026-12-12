import OMAStatements.S_mo_460966
import Mathlib

-- Problem: mo-460966
-- Upstream: https://mathoverflow.net/questions/460966
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_460966.main := by
  intro k G H V W _ _ _ _ _ _ _ q hq ρV ρW
  constructor
  · intro f
    constructor
    · intro hf h
      obtain ⟨g, rfl⟩ := hq h
      exact hf g
    · intro hf g
      exact hf (q g)
  · intro S
    constructor
    · intro hS h
      obtain ⟨g, rfl⟩ := hq h
      exact hS g
    · intro hS g
      exact hS (q g)
