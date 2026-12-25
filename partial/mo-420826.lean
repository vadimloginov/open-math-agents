import OMAStatements.S_mo_420826
import Mathlib
-- ID: mo-420826
-- UTC: 2026-12-25T20:28:00Z
-- SHA: cdd34c735c3b1429ba2be56e678093c69942e43c
-- Model: GPT-6
-- Still needed: construct the topological spanning surface and a relative
-- smoothing embedding f for each tame knot.
open OMA.S_mo_420826 Set Topology

theorem OMA.partial_1 (K S : Set (E 3)) (a : ChartedSpace HalfPlane S)
    (hc : IsCompact S) (ho : OrientableSurface S)
    (hb : Subtype.val '' surfaceBoundary a = K)
    (f : S → E 3) (hf : IsEmbedding f)
    (fix : ∀ x ∈ surfaceBoundary a, f x = x.val)
    (hs : IsSmoothEmbeddedSurface (f '' (surfaceBoundary a)ᶜ)) :
    ∃ (T : Set (E 3)) (b : ChartedSpace HalfPlane T),
      IsCompact T ∧ OrientableSurface T ∧ Subtype.val '' surfaceBoundary b = K ∧
      IsSmoothEmbeddedSurface (Subtype.val '' (surfaceBoundary b)ᶜ) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hc
  let h : S ≃ₜ range f := hf.toHomeomorph
  let b : ChartedSpace HalfPlane (range f) :=
    { atlas := univ
      chartAt := fun y => h.symm.toOpenPartialHomeomorph.trans (a.chartAt (h.symm y))
      mem_chart_source := fun y => ⟨trivial, a.mem_chart_source _⟩
      chart_mem_atlas := fun _ => trivial }
  have im (U : Set S) : Subtype.val '' (h.symm ⁻¹' U) = f '' U := by
    rw [← h.image_eq_preimage_symm, image_image]
    rfl
  refine ⟨range f, b, isCompact_range hf.continuous, ?_, ?_, ?_⟩
  · rintro ⟨e, he⟩
    exact ho ⟨h.symm ∘ e, h.symm.isEmbedding.comp he⟩
  · exact (im (surfaceBoundary a)).trans ((Set.EqOn.image_eq fix).trans hb)
  · rw [← im] at hs
    exact hs
