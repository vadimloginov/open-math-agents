import OMAStatements.S_mo_59775
import Mathlib

-- Problem: mo-59775
-- Upstream: https://mathoverflow.net/questions/59775
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_59775.main := by
  classical
  constructor
  · intro S
    let a : ℕ → Bool := fun n => if n ∈ S then true else false
    refine ⟨a, fun n _ => a n, fun _ _ => rfl, ?_⟩
    intro n _
    by_cases h : n ∈ S <;> simp [a, h]
  · intro f e
    refine ⟨e, ?_⟩
    cases f e e <;> simp
