import OMAStatements.S_mo_492925
import Mathlib

-- ID: mo-492925
-- UTC: 2026-12-26T16:27:40Z
-- SHA: 939874372895575c8a52d8f57d082f3c670c2fa3
-- Model: GPT-6
-- The general case lacks a single chart containing the closed exceptional set.
open OMA.S_mo_492925

theorem OMA.partial_1 {n : ℕ} {M : Type} [TopologicalSpace M]
    (A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))))
    (cov : Covers A) (diff : DifferentiableTransitions A A)
    (U : Set M) (ho : IsOpen U) (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (hc : c ∈ A) (cover : Uᶜ ⊆ c.source)
    (good : ∀ e ∈ A, ∀ f ∈ A, ContDiffOn ℝ 1 (e.symm.trans f)
      ((e.symm.trans f).source ∩ e.symm ⁻¹' U)) :
    ∃ B, Covers B ∧ (∀ e ∈ B, ∀ f ∈ B,
      ContDiffOn ℝ 1 (e.symm.trans f) (e.symm.trans f).source) ∧
      DifferentiableTransitions A B ∧ DifferentiableTransitions B A := by
  let B := insert c ((fun e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)) =>
    e.restrOpen U ho) '' A)
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · unfold Covers at *
    rw [Set.eq_univ_iff_forall]
    intro x
    simp only [Set.mem_iUnion]
    by_cases h : x ∈ U
    · obtain ⟨e, he, hx⟩ := Set.mem_iUnion₂.mp (cov.symm ▸ Set.mem_univ x :
        x ∈ ⋃ e ∈ A, e.source)
      exact ⟨_, Or.inr ⟨e, he, rfl⟩, (show x ∈ (e.restrOpen U ho).source from ⟨hx,h⟩)⟩
    · exact ⟨c, Or.inl rfl, cover h⟩
  · rintro e (rfl | ⟨a, ha, rfl⟩) f (rfl | ⟨b, hb, rfl⟩)
    · exact contDiffOn_id.congr fun x hx => f.right_inv hx.1
    · exact (good e hc b hb).mono fun x hx => ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩
    · exact (good a ha f hc).mono fun x hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩
    · exact (good a ha b hb).mono fun x hx => ⟨⟨hx.1.1, hx.2.1⟩, hx.1.2⟩
  · rintro e he f (rfl | ⟨b, hb, rfl⟩)
    · exact diff e he f hc
    · exact (diff e he b hb).mono fun x hx => ⟨hx.1, hx.2.1⟩
  · rintro e (rfl | ⟨a, ha, rfl⟩) f hf
    · exact diff e hc f hf
    · exact (diff a ha f hf).mono fun x hx => ⟨hx.1.1, hx.2⟩

