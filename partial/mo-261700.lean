import OMAStatements.S_mo_261700
import Mathlib
-- ID: mo-261700
-- UTC: 2026-12-26T19:15:34Z
-- SHA: a4194327e181ab83e0b6d97964978e66f208f236
-- Model: GPT-6
-- A convex core gives a lower bound on visibility. A sharp bound
-- in terms of perimeter and a family approaching 1/4 are still needed.
open Set MeasureTheory OMA.S_mo_261700

theorem OMA.partial_1 {S K : Set Plane} {γ : Loop}
    (h : IsJordanRegion S γ) (sub : K ⊆ S) (m : MeasurableSet K)
    (c : Convex ℝ K) :
    score S γ ≤ (4 * Real.pi * (volume S).toReal / (perimeter γ)^2) *
      (1 - ((volume K).toReal / (volume S).toReal)^2) := by
  have incl : invisiblePairs S ⊆ (S ×ˢ S) \ (K ×ˢ K) := by
    rintro ⟨x,y⟩ ⟨hx,hy,t,ht,hout⟩
    exact ⟨⟨hx,hy⟩, fun hk => hout (sub (c hk.1 hk.2
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)))⟩
  have p : 0 < (volume S).toReal :=
    ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le
      (isOpen_interior.measure_pos volume h.2.1) (measure_mono interior_subset)))
      h.1.measure_lt_top.ne
  have fin : (volume.prod volume) (S ×ˢ S) ≠ ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top h.1.measure_lt_top.ne h.1.measure_lt_top.ne
  have ks : K ×ˢ K ⊆ S ×ˢ S := Set.prod_mono sub sub
  have b := ENNReal.toReal_mono (ne_top_of_le_ne_top fin
    (measure_mono diff_subset)) (measure_mono incl)
  rw [measure_diff ks (m.prod m).nullMeasurableSet
    (ne_top_of_le_ne_top fin (measure_mono ks)),
    ENNReal.toReal_sub_of_le (measure_mono ks) fin,
    Measure.prod_prod, Measure.prod_prod, ENNReal.toReal_mul, ENNReal.toReal_mul] at b
  unfold score
  dsimp only
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_pow]
  conv_rhs => lhs; rw [← div_self (pow_ne_zero 2 p.ne')]
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (by simpa only [pow_two] using b) (by positivity)
#print axioms OMA.partial_1
