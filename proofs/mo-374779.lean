import OMAStatements.S_mo_374779
import Mathlib

-- Problem: mo-374779
-- Upstream: https://mathoverflow.net/questions/374779
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_374779.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α β
    constructor
    · rintro ⟨⟨f⟩, ⟨g⟩⟩
      exact Function.Embedding.antisymm f g
    · rintro ⟨e⟩
      exact ⟨⟨e.toEmbedding⟩, ⟨e.symm.toEmbedding⟩⟩
  · intro α
    refine ⟨⟨⟨fun x => ({x} : Set α), ?_⟩⟩, ⟨?_⟩⟩
    · intro x y h
      simpa using h
    · intro e
      obtain ⟨x, hx⟩ := e.surjective {a | a ∉ e a}
      have h : x ∈ e x ↔ x ∉ e x :=
        Iff.of_eq (congrArg (fun s : Set α => x ∈ s) hx)
      exact iff_not_self h
  · rintro α ⟨_, h⟩
    exact h.false (Equiv.refl α)
  · rintro α β ⟨⟨f⟩, h⟩ ⟨⟨g⟩, _⟩
    obtain ⟨e⟩ := Function.Embedding.antisymm f g
    exact h.false e
