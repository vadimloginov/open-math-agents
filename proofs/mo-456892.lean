import OMAStatements.S_mo_456892
import Mathlib

-- Problem: mo-456892
-- Upstream: https://mathoverflow.net/questions/456892
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_456892.main := by
  intro S ℬ hne hclosed
  have basis (U : Set S) : U ∈ Filter.generate ℬ ↔ ∃ B ∈ ℬ, B ⊆ U := by
    constructor
    · intro h
      change Filter.GenerateSets ℬ U at h
      induction h with
      | basic h => exact ⟨_, h, Set.Subset.rfl⟩
      | univ =>
        obtain ⟨B, hB⟩ := hne
        exact ⟨B, hB, Set.subset_univ B⟩
      | superset _ hst ih =>
        obtain ⟨B, hB, hb⟩ := ih
        exact ⟨B, hB, hb.trans hst⟩
      | inter _ _ ih₁ ih₂ =>
        obtain ⟨A, hA, ha⟩ := ih₁
        obtain ⟨B, hB, hb⟩ := ih₂
        exact ⟨A ∩ B, hclosed A hA B hB, Set.inter_subset_inter ha hb⟩
    · rintro ⟨B, hB, hsub⟩
      exact Filter.mem_of_superset (Filter.mem_generate_of_mem hB) hsub
  refine ⟨basis, ?_⟩
  rw [Filter.neBot_iff, Ne, ← Filter.empty_mem_iff_bot, basis]
  simp [Set.subset_empty_iff]
