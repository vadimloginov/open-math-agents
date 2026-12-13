import OMAStatements.S_mo_334211
import Mathlib

-- Problem: mo-334211
-- Upstream: https://mathoverflow.net/questions/334211
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334211.main) := by
  intro h
  have hp := h unitInterval ∅ {0} isClosed_empty isClosed_singleton (Set.empty_subset _)
  let f : unitInterval → ↥((∅ : Set unitInterval)ᶜ) := fun x => ⟨x, by simp⟩
  have hf : Continuous f := continuous_id.subtype_mk _
  have hc := hp.isClosed_range.preimage hf
  have he : IsClosed ({0} : Set unitInterval)ᶜ := by
    convert hc using 1
    ext x
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨y, hy⟩
      have hy' : y.val = x := congrArg Subtype.val hy
      exact hy' ▸ y.property
  have ho : IsClopen ({0} : Set unitInterval) := ⟨isClosed_singleton, isClosed_compl_iff.mp he⟩
  have hu := (isClopen_iff.mp ho).resolve_left (Set.singleton_nonempty _).ne_empty
  have hm : (1 : unitInterval) ∈ ({0} : Set unitInterval) := hu.symm ▸ Set.mem_univ _
  exact one_ne_zero (Set.mem_singleton_iff.mp hm)
