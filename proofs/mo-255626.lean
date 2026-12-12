import OMAStatements.S_mo_255626
import Mathlib

-- Problem: mo-255626
-- Upstream: https://mathoverflow.net/questions/255626
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_255626

theorem OMA.solution : type_of% @OMA.S_mo_255626.main := by
  intro C k _ _ _ _ _ _ _ H S E hS hE h
  let := H.addCommGroup
  let := H.module
  apply hE
  clear hE
  induction h with
  | zero =>
    constructor
    · apply Set.finite_empty.subset
      intro n hn
      exact (not_nontrivial_iff_subsingleton.mpr (H.zero_subsingleton n)) hn
    · intro n
      let := H.zero_subsingleton n
      exact Module.Finite.of_surjective (0 : k →ₗ[k] H.obj _ n)
        (fun x => ⟨0, Subsingleton.elim _ _⟩)
  | gen => exact hS
  | iso he _ ih =>
    obtain ⟨e⟩ := he
    constructor
    · exact ih.1.subset fun n hn => (H.iso_equiv e n).toEquiv.nontrivial_congr.mpr hn
    · intro n
      have := ih.2 n
      exact Module.Finite.of_surjective _ (H.iso_equiv e n).surjective
  | shift m _ ih =>
    constructor
    · apply (ih.1.image (fun i => i + m)).subset
      intro n hn
      exact ⟨n - m, (H.shift_equiv _ m n).toEquiv.nontrivial_congr.mp hn, sub_add_cancel n m⟩
    · intro n
      have := ih.2 (n - m)
      exact Module.Finite.of_surjective _ (H.shift_equiv _ m n).symm.surjective
  | cofiber T ht _ _ ha hb =>
    constructor
    · apply (hb.1.union (ha.1.image (fun i => i + 1))).subset
      intro n hn
      by_cases h₂ : Nontrivial (H.obj T.obj₂ n)
      · exact Or.inl h₂
      right
      refine ⟨n - 1, ?_, sub_add_cancel n 1⟩
      by_contra h₁
      have := not_nontrivial_iff_subsingleton.mp h₂
      have := not_nontrivial_iff_subsingleton.mp h₁
      obtain ⟨f, g, hg⟩ := H.triangle_exact T ht n
      apply not_nontrivial_iff_subsingleton.mpr _ hn
      have hz : ∀ x, x = (0 : H.obj T.obj₃ n) := by
        intro x
        have hx : x ∈ LinearMap.ker g := LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
        rw [hg] at hx
        obtain ⟨y, rfl⟩ := hx
        rw [Subsingleton.elim y 0, map_zero]
      exact ⟨fun x y => (hz x).trans (hz y).symm⟩
    · intro n
      have := ha.2 (n - 1)
      have := hb.2 n
      obtain ⟨f, g, hg⟩ := H.triangle_exact T ht n
      apply Module.Finite.of_exact (f := f) (g := g.rangeRestrict) _ (by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩)
      rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict]
      exact hg
