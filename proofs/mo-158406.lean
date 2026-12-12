import OMAStatements.S_mo_158406
import Mathlib

-- Problem: mo-158406
-- Upstream: https://mathoverflow.net/questions/158406
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_158406.main := by
  intro X Y _ _ hX hY e
  refine ⟨⟨e, ?_, ?_⟩, rfl⟩
  · apply continuous_iff_isClosed.mpr
    intro s hs
    apply (hX _).mpr
    rcases (hY s).mp hs with rfl | hf
    · exact Or.inl (Set.preimage_univ)
    · exact Or.inr (hf.preimage e.injective.injOn)
  · apply continuous_iff_isClosed.mpr
    intro s hs
    apply (hY _).mpr
    rcases (hX s).mp hs with rfl | hf
    · exact Or.inl (Set.preimage_univ)
    · exact Or.inr (hf.preimage e.symm.injective.injOn)
