import OMAStatements.S_mo_449174
import Mathlib
-- ID: mo-449174
-- UTC: 2026-12-25T21:22:34Z
-- SHA: 4a0a97c94f3a658313ba96c5c80c951b3be4d18e
-- Model: GPT-6
-- The missing geometric input is the sharp global Cheeger bound
-- h² area(S²) ≤ 4π for the minimizing curve.
open OMA.S_mo_449174 MeasureTheory Set

theorem OMA.partial_1 {A : Charts 2 Sphere} {g : Tensor 2 Sphere}
    {μ : Measure Sphere} [IsFiniteMeasure μ]
    (hg : SmoothMetric A g) (hm : VolumeMeasure A g μ)
    {γ : ℝ → Sphere} {U V : Set Sphere} (hs : Separating A γ U V)
    (bound : (lengthOf A g γ / min (μ.real U) (μ.real V)) ^ 2 *
      μ.real univ ≤ 4 * Real.pi) :
    lengthOf A g γ ^ 2 / (4 * Real.pi) *
      (1 / μ.real U + 1 / μ.real V) ≤ 1 := by
  have pos : ∀ W : Set Sphere, IsOpen W → W.Nonempty → 0 < μ.real W := by
    rintro W ho ⟨x,hx⟩
    obtain ⟨K,hK,hi,hsub⟩ := exists_compact_subset
      (ho.inter (A x).open_source) (show x ∈ W ∩ (A x).source from ⟨hx,hg.1 x⟩)
    have hk : K ⊆ (A x).source := hsub.trans inter_subset_right
    apply lt_of_lt_of_le _ (measureReal_mono (hsub.trans inter_subset_left) (μ := μ))
    rw [hm x K hK.measurableSet hk]
    have hc := hK.image_of_continuousOn ((A x).continuousOn.mono hk)
    have ht : A x '' K ⊆ (A x).target := by
      rintro _ ⟨y,hy,rfl⟩
      exact (A x).mapsTo (hk hy)
    have hd : ContinuousOn (fun z => Real.sqrt (g x z).det) (A x '' K) := by
      have c := fun i j => (hg.2.1 x i j).continuousOn.mono ht
      simp only [Matrix.det_fin_two]
      exact ((c 0 0 |>.mul (c 1 1)).sub ((c 0 1).mul (c 1 0))).sqrt
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun z => Real.sqrt_nonneg _) (hd.integrableOn_compact hc)).2
    have hop := (A x).isOpen_image_of_subset_source isOpen_interior
      (interior_subset.trans hk)
    apply lt_of_lt_of_le (hop.measure_pos volume ⟨_,x,hi,rfl⟩)
    apply measure_mono
    intro z hz
    have hzk := image_mono interior_subset hz
    exact ⟨(Real.sqrt_pos.2 (hg.2.2.1 x z (ht hzk)).det_pos).ne', hzk⟩
  obtain ⟨_,_,_,_,hu,hv,cu,cv,dis,_⟩ := hs
  have a := pos U hu cu.nonempty
  have b := pos V hv cv.nonempty
  have m := lt_min a b
  have total : μ.real U + μ.real V ≤ μ.real univ := by
    rw [← measureReal_union dis hv.measurableSet]
    exact measureReal_mono (subset_univ _)
  have h := (mul_le_mul_of_nonneg_left total
    (sq_nonneg (lengthOf A g γ / min (μ.real U) (μ.real V)))).trans bound
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos m)] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (show min (μ.real U) (μ.real V) ^ 2 ≤ μ.real U * μ.real V by
      rw [sq]
      exact mul_le_mul (min_le_left _ _) (min_le_right _ _) m.le a.le)
    (by positivity))
  field_simp
  nlinarith only [h']

#print axioms OMA.partial_1
