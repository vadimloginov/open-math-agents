import OMAStatements.S_mo_98363
import Mathlib
-- ID: mo-98363
-- UTC: 2026-12-25T22:38:39Z
-- Source: 9f99f6f60523af13fa12f8e2629d417f9945fa6a
-- Model: GPT-6

open OMA.S_mo_98363
open scoped Manifold ContDiff

-- Remains to construct an admissible product universal for smoothings,
-- or find a smoothing obstructing each such product and a universal exotic R.
theorem OMA.partial_1 (R Y : Type) [TopologicalSpace R] [ChartedSpace E4 R]
    [TopologicalSpace Y] [ChartedSpace E4 Y] (h : UniversalExotic R) :
    Embeds R Y ↔ ∀ (X : Type) [TopologicalSpace X] [ChartedSpace E4 X],
      FourSpace X → Embeds X Y := by
  constructor
  · rintro ⟨f, hf, df, df'⟩ X t c hx
    obtain ⟨e, he, de, de'⟩ := h.2.2 X hx
    refine ⟨e.trans f, ?_, df.comp de, ?_⟩
    · simp [OpenPartialHomeomorph.trans_source, he, hf]
    · rw [OpenPartialHomeomorph.coe_trans_symm, OpenPartialHomeomorph.trans_target]
      exact de'.comp (df'.mono Set.inter_subset_left) (fun _ hx => hx.2)
  · exact fun a => a R h.1
