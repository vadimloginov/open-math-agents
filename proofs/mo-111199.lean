import OMAStatements.S_mo_111199
import Mathlib

-- Problem: mo-111199
-- Upstream: https://mathoverflow.net/questions/111199
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux111199
open OMA.S_mo_111199 Complex

lemma zeta_conj' (z : ℂ) : riemannZeta (starRingEnd ℂ z) = starRingEnd ℂ (riemannZeta z) :=
  riemannZeta_conj z

lemma fe (s : ℂ) (hs : ∀ n : ℕ, s ≠ n) : riemannZeta s = chi s * riemannZeta (1 - s) := by
  have h := riemannZeta_one_sub (s := 1 - s)
    (fun n h => hs (n + 1) (by push_cast; linear_combination -h))
    (fun h => hs 0 (by push_cast; linear_combination -h))
  rw [sub_sub_cancel] at h
  rw [h, chi]
  congr 1
  have h1 : Complex.cos (↑Real.pi * (1 - s) / 2) = Complex.sin (↑Real.pi * s / 2) := by
    rw [show (↑Real.pi * (1 - s) / 2 : ℂ) = ↑Real.pi / 2 - ↑Real.pi * s / 2 by ring,
      Complex.cos_pi_div_two_sub]
  have h2 : ((2 : ℂ) * ↑Real.pi) ^ (-(1 - s)) = (2 : ℂ) ^ (s - 1) * (↑Real.pi : ℂ) ^ (s - 1) := by
    rw [neg_sub]
    have := Complex.mul_cpow_ofReal_nonneg (a := 2) (b := Real.pi) (by norm_num)
      Real.pi_pos.le (s - 1)
    push_cast at this
    exact this
  have h3 : (2 : ℂ) ^ (s - 1) = (2 : ℂ) ^ s / 2 := by
    rw [Complex.cpow_sub _ _ two_ne_zero, Complex.cpow_one]
  rw [h1, h2, h3]
  field_simp

lemma conjA (s : ℂ) : riemannZeta s / riemannZeta (1 - starRingEnd ℂ s) =
    starRingEnd ℂ (riemannZeta (starRingEnd ℂ s) / riemannZeta (1 - s)) := by
  rw [map_div₀, zeta_conj', Complex.conj_conj, ← zeta_conj', map_sub, map_one]

lemma field_aux (a b c d : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    ((d / c - b / a = 0 ↔ a / b - c / d = 0) ∧ (d / c + b / a = 0 ↔ a / b + c / d = 0)) := by
  rw [div_sub_div _ _ hb hd, div_sub_div _ _ hc ha, div_add_div _ _ hb hd,
    div_add_div _ _ hc ha]
  simp only [div_eq_zero_iff, mul_eq_zero, ha, hb, hc, hd, or_false]
  constructor <;> constructor <;> intro h <;> linear_combination h

end OMA.Aux111199

open OMA.S_mo_111199 OMA.Aux111199 Complex in
theorem OMA.solution : type_of% @OMA.S_mo_111199.main := by
  intro s hs hz
  set A := riemannZeta (starRingEnd ℂ s) / riemannZeta (1 - s) with hA
  have hP : gPlus s = A + starRingEnd ℂ A := by rw [gPlus, conjA]
  have hM : gMinus s = A - starRingEnd ℂ A := by rw [gMinus, conjA]
  have hnA : ‖A‖ = ‖chi s‖ := by
    rw [hA, norm_div, zeta_conj', Complex.norm_conj, fe s hs, norm_mul,
      mul_div_assoc, div_self (norm_ne_zero_iff.mpr hz), mul_one]
  have hsq : ‖gPlus s‖ ^ 2 + ‖gMinus s‖ ^ 2 = 4 * ‖chi s‖ ^ 2 := by
    rw [← hnA, hP, hM]
    simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, sub_re, sub_im,
      conj_re, conj_im]
    ring
  have hMre : (gMinus s).re = 0 := by rw [hM]; simp
  have hPim : (gPlus s).im = 0 := by rw [hP]; simp
  refine ⟨⟨hPim, hMre, hsq⟩, ?_, ?_, ?_, ?_⟩
  · rw [← norm_eq_zero]
    constructor
    · intro h
      rw [h] at hsq
      have : ‖gPlus s‖ ^ 2 = (2 * ‖chi s‖) ^ 2 := by linear_combination hsq
      exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp this
    · intro h
      rw [h] at hsq
      have : ‖gMinus s‖ ^ 2 = 0 := by linear_combination hsq
      exact pow_eq_zero_iff two_ne_zero |>.mp this
  · constructor
    · rw [gPlus, gPlus, Complex.conj_conj, add_comm]
    · rw [gMinus, gMinus, Complex.conj_conj, neg_sub]
  · intro hzs
    have ha : riemannZeta (starRingEnd ℂ s) ≠ 0 := by
      rw [zeta_conj']; exact (map_ne_zero _).mpr hzs
    have hd : riemannZeta (1 - starRingEnd ℂ s) ≠ 0 := by
      rw [← map_one (starRingEnd ℂ), ← map_sub, zeta_conj']; exact (map_ne_zero _).mpr hz
    have key := field_aux _ _ _ _ ha hz hzs hd
    simp only [gMinus, gPlus, map_sub, map_one, sub_sub_cancel]
    exact key
  · intro hre
    have h1 : 1 - s = starRingEnd ℂ s := by
      apply Complex.ext <;> simp [hre] ; norm_num
    have h2 : 1 - starRingEnd ℂ s = s := by rw [← h1, sub_sub_cancel]
    have hzs : riemannZeta s ≠ 0 := by
      rw [← h2, ← map_one (starRingEnd ℂ), ← map_sub, zeta_conj']; exact (map_ne_zero _).mpr hz
    rw [gMinus, h2, ← h1, div_self hz, div_self hzs, sub_self]
