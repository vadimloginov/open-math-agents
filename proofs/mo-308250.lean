import OMAStatements.S_mo_308250
import Mathlib

-- Problem: mo-308250
-- Upstream: https://mathoverflow.net/questions/308250
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308250.main) := by
  intro h
  have hu : (Set.univ : Set ℝ) ∈ OMA.S_mo_308250.NumberSystems := by
    simp [OMA.S_mo_308250.NumberSystems]
  let o : (Set.univ : Set ℝ) := ⟨0, Set.mem_univ _⟩
  obtain ⟨_, hr⟩ := h Set.univ Set.univ hu hu (fun _ _ => o)
  exact (hr o o).1.1 rfl
