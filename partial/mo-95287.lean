import OMAStatements.S_mo_95287
import Mathlib
-- ID: mo-95287
-- UTC: 2026-12-26T13:36:58Z
-- SHA: 392b6b2ccee8eb2b72a5a2de954f2312ebeee1a2
-- Model: GPT-6
open OMA.S_mo_95287
-- The convex case. For a nonconvex union one still needs to identify
-- its frontier and apply a polyhedral Schoenflies theorem.
theorem OMA.partial_1 (T : Set (Set Ambient)) (hf : T.Finite)
    (ht : ∀ D ∈ T, IsTetrahedron D) (hne : T.Nonempty)
    (hc : Convex ℝ (⋃₀ T : Set Ambient)) :
    Nonempty ((⋃₀ T : Set Ambient) ≃ₜ Metric.closedBall (0 : Ambient) 1) := by
  have hk : IsCompact (⋃₀ T : Set Ambient) := by
    apply hf.isCompact_sUnion
    intro D hD
    obtain ⟨σ, rfl⟩ := ht D hD
    exact σ.isCompact_closedInterior
  have hi : (interior (⋃₀ T : Set Ambient)).Nonempty := by
    rw [hc.interior_nonempty_iff_affineSpan_eq_top]
    obtain ⟨D, hD⟩ := hne
    obtain ⟨σ, rfl⟩ := ht D hD
    apply top_unique
    have h := affineSpan_mono ℝ (Set.subset_sUnion_of_mem hD)
    rw [← σ.convexHull_eq_closedInterior, affineSpan_convexHull,
      σ.span_eq_top (by simp [Ambient])] at h
    exact h
  obtain ⟨e, _, he, _⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi hk.isBounded
  rw [hk.isClosed.closure_eq] at he
  exact ⟨(e.image _).trans (Homeomorph.setCongr he)⟩

#print axioms OMA.partial_1
