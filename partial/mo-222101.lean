import OMAStatements.S_mo_222101
-- ID: mo-222101
-- UTC: 2026-12-26T13:49:01Z
-- SHA: d0f0eb51f7c82dcff92f7cc18b98319e70fbec3e
-- Model: GPT-6
-- Opposite sectors agree at every index. Angular uniformity within a semicircle remains open.
open OMA.S_mo_222101 MeasureTheory Real

theorem OMA.partial_1 (u w z : ℂ) : closerCount u w (-z) = closerCount u w z := by
  let S := {p : ℤ × ℤ | p ≠ 0 ∧ ‖z - latticePoint u w p‖ < ‖z‖}
  have e : {p : ℤ × ℤ | p ≠ 0 ∧ ‖-z - latticePoint u w p‖ < ‖-z‖} =
      Equiv.neg (ℤ × ℤ) ⁻¹' S := by
    ext p
    have h : latticePoint u w (-p) = -latticePoint u w p := by
      simp [latticePoint, add_comm]
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, Equiv.neg_apply, h, neg_ne_zero, norm_neg]
    rw [show -z - latticePoint u w p = -(z - -latticePoint u w p) by abel, norm_neg]
  unfold closerCount Set.ncard
  rw [e, Set.encard_preimage_of_bijective (Equiv.neg (ℤ × ℤ)).bijective]

theorem OMA.partial_2 (u w : ℂ) (k : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ π) :
    volume (zone u w k ∩ sector a b) =
    volume (zone u w k ∩ sector (a - π) (b - π)) := by
  rw [← Measure.measure_preimage_neg volume (zone u w k ∩ sector a b)]
  congr 1
  ext z
  simp only [Set.mem_preimage, Set.mem_inter_iff, zone, sector, Set.mem_ofPred_eq,
    OMA.partial_1, neg_ne_zero]
  by_cases h : z.im < 0
  · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h]
    constructor <;> rintro ⟨hk, hz, hl, hr⟩ <;> exact ⟨hk, hz, by linarith, by linarith⟩
  · have hn := Complex.arg_nonneg_iff.mpr (le_of_not_gt h)
    have hi : Complex.arg (-z) ≤ 0 ∨ Complex.arg (-z) = π := by
      rcases (le_of_not_gt h).eq_or_lt with he|he
      · rcases le_or_gt 0 (-z).re with hr|hr
        · exact Or.inl (Complex.arg_eq_zero_iff.mpr ⟨hr, by simp [← he]⟩).le
        · exact Or.inr (Complex.arg_eq_pi_iff.mpr ⟨hr, by simp [← he]⟩)
      · exact Or.inl (Complex.arg_neg_iff.mpr (by simpa using he)).le
    constructor <;> rintro ⟨_, _, hl, hr⟩ <;> rcases hi with hi|hi <;> exfalso <;> linarith
