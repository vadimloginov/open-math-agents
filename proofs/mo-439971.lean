import OMAStatements.S_mo_439971
import Mathlib

-- Problem: mo-439971
-- Upstream: https://mathoverflow.net/questions/439971
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_439971

theorem OMA.solution : type_of% @OMA.S_mo_439971.main := by
  classical
  intro F
  have centered (s : Finset ℕ) (A : Finset (Mathias F))
      (h : ∀ p ∈ A, p.stem = s) : ∃ q : Mathias F, ∀ p ∈ A, mathiasLe q p := by
    by_cases ha : A.Nonempty
    · obtain ⟨p, hp⟩ := ha
      let X := ⋂ r ∈ A, r.reservoir
      have sub (r) (hr : r ∈ A) : X ⊆ r.reservoir :=
        fun _ hx => Set.mem_iInter₂.mp hx r hr
      have mem : X ∈ F := (Filter.biInter_finset_mem A).mpr fun r _ => r.mem_filter
      refine ⟨⟨s, X, mem, ?_⟩, ?_⟩
      · intro a ha' b hb
        exact p.above a ((h p hp).symm ▸ ha') b (sub p hp hb)
      · intro r hr
        change r.stem ⊆ s ∧ X ⊆ r.reservoir ∧ ∀ a ∈ s, a ∉ r.stem → a ∈ r.reservoir
        rw [h r hr]
        exact ⟨Finset.Subset.refl _, sub r hr, fun _ hx hn => (hn hx).elim⟩
    · exact ⟨⟨∅, Set.univ, Filter.univ_mem, by simp⟩, fun p hp => (ha ⟨p, hp⟩).elim⟩
  constructor
  · exact ⟨Finset ℕ, inferInstance, fun s => {p | p.stem = s}, fun p => ⟨p.stem, rfl⟩,
      centered⟩
  · intro S hS
    change Countable ↥S
    apply Function.Injective.countable (f := fun p : S => p.val.stem)
    intro p q he
    apply Subtype.ext
    by_contra hn
    obtain ⟨r, hr⟩ := centered q.val.stem {p.val, q.val} (by simp [he])
    exact hS p.val p.property q.val q.property hn ⟨r, hr _ (by simp), hr _ (by simp)⟩
