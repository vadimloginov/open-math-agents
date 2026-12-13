import OMAStatements.S_mo_361594
import Mathlib

-- Problem: mo-361594
-- Upstream: https://mathoverflow.net/questions/361594
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_361594.main := by
  intro n
  simp only [OMA.S_mo_361594.minElts, OMA.S_mo_361594.upClosure]
  constructor
  · intro A
    constructor
    · intro x hx y hxy
      obtain ⟨_, a, ha, hax⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, hax.trans hxy⟩
    · ext x
      constructor
      · intro hx
        obtain ⟨hu, hm⟩ := Finset.mem_filter.mp hx
        obtain ⟨_, a, ha, hax⟩ := Finset.mem_filter.mp hu
        exact hm a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, Finset.Subset.refl _⟩)
          hax ▸ ha
      · intro hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, x, hx, Finset.Subset.refl _⟩, ?_⟩
        intro y hy hyx
        obtain ⟨_, a, ha, hay⟩ := Finset.mem_filter.mp hy
        have e := A.property a ha x hx (hay.trans hyx)
        subst a
        exact Finset.Subset.antisymm hyx hay
  · intro U
    constructor
    · intro x hx y hy hxy
      exact (Finset.mem_filter.mp hy).2 x (Finset.mem_filter.mp hx).1 hxy
    · ext x
      constructor
      · intro hx
        obtain ⟨_, a, ha, hax⟩ := Finset.mem_filter.mp hx
        exact U.property a (Finset.mem_filter.mp ha).1 x hax
      · intro hx
        let S := U.val.filter fun a => a ⊆ x
        have hS : S.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, Finset.Subset.refl _⟩⟩
        obtain ⟨a, ha, hm⟩ := Finset.exists_min_image S Finset.card hS
        obtain ⟨hu, hax⟩ := Finset.mem_filter.mp ha
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, a,
          Finset.mem_filter.mpr ⟨hu, ?_⟩, hax⟩
        intro b hb hba
        exact Finset.eq_of_subset_of_card_le hba
          (hm b (Finset.mem_filter.mpr ⟨hb, hba.trans hax⟩))
