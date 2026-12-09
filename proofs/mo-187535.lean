import OMAStatements.S_mo_187535
import Mathlib

-- Problem: mo-187535
-- Upstream: https://mathoverflow.net/questions/187535
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_187535.main := by
  refine ⟨fun X ρ σ τ => ⟨?_, ?_⟩, ?_⟩
  · rintro a b ⟨c, hρ, hst⟩ d
    rcases hst d with h | h
    · exact Or.inl ⟨c, hρ, h⟩
    · exact Or.inr h
  · rintro a b ⟨c, hst, hτ⟩ d
    rcases hst d with h | h
    · exact Or.inl h
    · exact Or.inr ⟨c, h, hτ⟩
  · refine ⟨fun x y => x = false ∧ y = false, fun _ d => d = false, fun e _ => e = true, ?_⟩
    intro h
    have h1 := h false false ⟨false, ⟨rfl, rfl⟩, fun d => by cases d <;> simp⟩ true
    simp [OMA.S_mo_187535.comp] at h1
