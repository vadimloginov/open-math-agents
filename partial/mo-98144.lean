import OMAStatements.S_mo_98144
import Mathlib

-- ID: mo-98144
-- UTC: 2026-12-22T23:10:58Z
-- SHA: 90c5147cc3c108b2c962e8a4f1a1cd7430ea7f1b
-- Model: GPT-6
-- Missing: produce a pair at some nonzero shift from one at shift zero.
open OMA.S_mo_98144

theorem OMA.partial_1 :
    RiemannHypothesis ↔
    (∀ s : ℂ, 0 < s.re → s.re < 1 → s.re ≠ 1 / 2 →
      shiftedZeta s 0 = 0 → shiftedZeta (1 - s) 0 ≠ 0) := by
  simp only [shiftedZeta, Complex.ofReal_zero, mul_zero, add_zero, sub_self, tsum_zero]
  constructor
  · intro rh s h0 h1 hn hz
    exfalso
    apply hn
    apply rh s hz
    · rintro ⟨n, rfl⟩
      simp at h0
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · rintro rfl
      simp at h1
  intro h s hz ht hs
  have h0 : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hz
    norm_num at hz
  have hg : Complex.Gammaℝ s ≠ 0 := by
    rw [Ne, Complex.Gammaℝ_eq_zero_iff]
    rintro ⟨_ | n, hn⟩
    · exact h0 (by simpa using hn)
    · exact ht ⟨n, by simpa [neg_mul] using hn⟩
  have hr : riemannZeta (1 - s) = 0 := by
    rw [riemannZeta_def_of_ne_zero h0, div_eq_zero_iff] at hz
    rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr (Ne.symm hs)),
      completedRiemannZeta_one_sub, hz.resolve_right hg, zero_div]
  have hl := lt_of_not_ge (fun e => riemannZeta_ne_zero_of_one_le_re e hr)
  rw [Complex.sub_re, Complex.one_re] at hl
  by_contra hn
  exact h s (by linarith) (lt_of_not_ge fun e =>
    riemannZeta_ne_zero_of_one_le_re e hz) hn hz hr
