import OMAStatements.S_mo_424343
import Mathlib
-- ID: mo-424343
-- UTC: 2026-12-26T17:56:21Z
-- SHA: a70ee3a3972bd546835c11235ba63f2c004c86bd
-- Model: GPT-6

open OMA.S_mo_424343 MeasureTheory Set

-- The remaining case is a proper limit set not covered by countably many
-- proper linear subspaces. Finite generation and discreteness are unused here.
theorem OMA.partial_1 {n : ℕ}
    (Γ : Subgroup (Matrix.GeneralLinearGroup (LorentzIndex n) ℝ))
    (W : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (proper : ∀ i, W i ≠ ⊤)
    (cover : ∀ x ∈ limitSet Γ, ∃ i, x ∈ W i) :
    Measure.hausdorffMeasure ((n : ℝ) - 1) (limitSet Γ) = 0 := by
  have null (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hv : V ≠ ⊤) :
      Measure.hausdorffMeasure ((n : ℝ) - 1)
        (Metric.sphere 0 1 ∩ (V : Set (EuclideanSpace ℝ (Fin n)))) = 0 := by
    have hl : Module.finrank ℝ V < n := by simpa using Submodule.finrank_lt hv
    have hd : (Module.finrank ℝ V : ℝ) ≤ (n : ℝ) - 1 := by
      rw [le_sub_iff_add_le]
      exact_mod_cast hl
    apply le_zero_iff.mp
    refine (Measure.hausdorffMeasure_mono hd _).trans ?_
    have he : Metric.sphere 0 1 ∩ (V : Set (EuclideanSpace ℝ (Fin n))) =
        (fun v : V => v.val) '' Metric.sphere (0 : V) 1 := by
      ext x
      simp [and_comm]
    rw [he, isometry_subtype_coe.hausdorffMeasure_image (Or.inl (by positivity)),
      Measure.addHaar_sphere_of_ne_zero _ _ one_ne_zero]
  have sub : limitSet Γ ⊆ ⋃ i, Metric.sphere 0 1 ∩
      (W i : Set (EuclideanSpace ℝ (Fin n))) := by
    intro x hx
    obtain ⟨i, hi⟩ := cover x hx
    exact mem_iUnion.mpr ⟨i, hx.1, hi⟩
  exact measure_mono_null sub (measure_iUnion_null fun i => null _ (proper i))
