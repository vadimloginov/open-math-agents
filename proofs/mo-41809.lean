import OMAStatements.S_mo_41809
import Mathlib

-- Problem: mo-41809
-- Upstream: https://mathoverflow.net/questions/41809
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Set


theorem OMA.solution : type_of% @OMA.S_mo_41809.main := by
  intro X S _ _ _ f hf Z hZ ho
  have hc : IsClopen (f '' Z) := by
    refine ⟨hf.isClosedMap Z hZ, ?_⟩
    rw [← range_domRestrict]
    exact ho.isOpen_range
  rcases Z.eq_empty_or_nonempty with h | h
  · refine ⟨Or.inl h, ?_⟩
    intro _ hn
    have hz : IsClosed (Zᶜ : Set X) := by
      rw [h, compl_empty]
      exact isClosed_univ
    exact (hn (hf.comp hz.isProperMap_subtypeVal)).elim
  · have hall := hc.eq_univ (h.image f)
    refine ⟨Or.inr hall, ?_⟩
    intro _ _ s hk hd
    rw [hk.isClosed.closure_eq] at hd
    obtain ⟨x, hx, he⟩ := show s ∈ f '' Z from hall.symm ▸ mem_univ s
    exact (hd (show x ∈ f ⁻¹' {s} from he)).1 hx
