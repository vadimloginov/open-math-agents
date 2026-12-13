import OMAStatements.S_mo_221597
import Mathlib

-- Problem: mo-221597
-- Upstream: https://mathoverflow.net/questions/221597
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory Set Real
open OMA.S_mo_221597

namespace OMA.Aux_mo_221597

lemma lower (x : ℝ) : 1 ≤ segmentComplement (arcsin x) := by
  unfold segmentComplement
  linarith [pi_gt_three, arcsin_le_pi_div_two x, neg_one_le_sin (2 * arcsin x)]

lemma strict {x : ℝ} (hx : x < 0) :
    segmentComplement (arcsin |x|) < segmentComplement (arcsin x) := by
  rw [abs_of_neg hx]
  have h := arcsin_pos.mpr (neg_pos.mpr hx)
  have hs := sin_lt (show 0 < 2 * arcsin (-x) by positivity)
  rw [arcsin_neg, mul_neg, sin_neg] at hs
  unfold segmentComplement
  rw [arcsin_neg, mul_neg, sin_neg]
  linarith

lemma weak (x : ℝ) :
    segmentComplement (arcsin |x|) ≤ segmentComplement (arcsin x) := by
  rcases lt_or_ge x 0 with h|h
  · exact (strict h).le
  · rw [abs_of_nonneg h]

lemma denom (x y t : ℝ) :
    1 + t ^ 2 ≤ segmentComplement (arcsin x) + t ^ 2 * segmentComplement (arcsin y) := by
  nlinarith [lower x, mul_le_mul_of_nonneg_left (lower y) (sq_nonneg t)]

lemma bound (x y t : ℝ) (ht : 0 < t) :
    ‖t / (segmentComplement (arcsin x) + t ^ 2 * segmentComplement (arcsin y)) ^ 2‖ ≤
      (1 + t ^ 2)⁻¹ := by
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← one_div]
  have h := denom x y t
  apply le_trans (div_le_div_of_nonneg_left ht.le (by positivity)
    (pow_le_pow_left₀ (by positivity) h 2))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (show 0 ≤ 1 + t ^ 2 - t by nlinarith [sq_nonneg (t - 1)])
    (show 0 ≤ 1 + t ^ 2 by positivity)]

lemma wideMeas : MeasurableSet wideRegion := measurableSet_Ioo.prod measurableSet_Ioi

lemma integ (b : Bool) : IntegrableOn (kernel b) wideRegion := by
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (π / 2) (3 * π / 2)) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have hi := Integrable.mul_prod hc (integrable_inv_one_add_sq.integrableOn (s := Ioi 0))
  rw [Measure.prod_restrict] at hi
  apply hi.mono'
  · apply Measurable.aestronglyMeasurable
    change Measurable (fun p => kernel b p)
    cases b <;> simp only [kernel, segmentComplement, separation, if_true, Bool.false_eq_true,
      if_false] <;> fun_prop
  · filter_upwards [ae_restrict_mem wideMeas] with p hp
    rw [one_mul]
    exact bound _ _ _ hp.2

lemma compareK (p : ℝ × ℝ) (hp : p ∈ wideRegion) :
    kernel false p ≤ kernel true p ∧ (π < p.1 → kernel false p < kernel true p) := by
  let u := p.2 * sin p.1 / separation p.1 p.2
  let v := sin p.1 / separation p.1 p.2
  have ht : 0 < p.2 := hp.2
  have hd := lt_of_lt_of_le (by positivity : 0 < 1 + p.2 ^ 2) (denom |u| |v| p.2)
  constructor
  · exact div_le_div_of_nonneg_left ht.le (pow_pos hd 2)
      (pow_le_pow_left₀ hd.le (add_le_add (weak u)
        (mul_le_mul_of_nonneg_left (weak v) (sq_nonneg p.2))) 2)
  intro h
  have hb : p.1 < 3 * π / 2 := hp.1.2
  have hc := cos_nonpos_of_pi_div_two_le_of_le hp.1.1.le (by linarith)
  have hs : sin p.1 < 0 := by
    have hh := sin_pos_of_pos_of_lt_pi (show 0 < p.1 - π by linarith) (by linarith [pi_pos])
    have he := sin_add_pi (p.1 - π)
    rw [sub_add_cancel] at he
    linarith
  have hd' : 0 < separation p.1 p.2 := by
    apply sqrt_pos.mpr
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.le hc]
  have hv : v < 0 := div_neg_of_neg_of_pos hs hd'
  exact div_lt_div_of_pos_left ht (pow_pos hd 2)
    (pow_lt_pow_left₀ (add_lt_add_of_le_of_lt (weak u)
      (mul_lt_mul_of_pos_left (strict hv) (by positivity : 0 < p.2 ^ 2))) hd.le (by decide : 2 ≠ 0))

lemma wideLt : (∫ p in wideRegion, kernel false p) < ∫ p in wideRegion, kernel true p := by
  have ht := integ true
  have hf := integ false
  rw [← sub_pos, ← integral_sub ht hf]
  apply (integral_pos_iff_support_of_nonneg_ae _ (ht.sub hf)).mpr
  · rw [Measure.restrict_apply' wideMeas]
    let s := Ioo π (3 * π / 2) ×ˢ Ioi (0 : ℝ)
    have ho : IsOpen s := isOpen_Ioo.prod isOpen_Ioi
    have hn : s.Nonempty := ⟨(5 * π / 4, 1), ⟨by dsimp; linarith [pi_pos],
      by dsimp; linarith [pi_pos]⟩, by norm_num⟩
    refine lt_of_lt_of_le (ho.measure_pos volume hn) (measure_mono ?_)
    intro p hp
    have ha : π < p.1 := hp.1.1
    have hw : p ∈ wideRegion := ⟨⟨by linarith [pi_pos], hp.1.2⟩, hp.2⟩
    exact ⟨(sub_pos.mpr ((compareK p hw).2 ha)).ne', hw⟩
  · filter_upwards [ae_restrict_mem wideMeas] with p hp
    exact sub_nonneg.mpr (compareK p hp).1

lemma acuteEq : (∫ p in acuteRegion, kernel false p) = ∫ p in acuteRegion, kernel true p := by
  apply setIntegral_congr_fun
  · simp only [acuteRegion, mem_Ioo, ofPred_and]
    measurability
  intro p hp
  have ha : π / 3 < p.1 := hp.1.1
  have hb : p.1 < π / 2 := hp.1.2
  have hc := cos_pos_of_mem_Ioo (show p.1 ∈ Ioo (-(π / 2)) (π / 2) from
    ⟨by linarith [pi_pos], hb⟩)
  have ht : 0 < p.2 := lt_trans (by positivity : 0 < 2 * cos p.1) hp.2.1
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < p.1 by linarith [pi_pos]) (by linarith [pi_pos])
  have hd : 0 ≤ separation p.1 p.2 := sqrt_nonneg _
  simp only [kernel, Bool.false_eq_true, if_false, if_true,
    abs_of_nonneg (div_nonneg (mul_pos ht hs).le hd), abs_of_nonneg (div_nonneg hs.le hd)]

end OMA.Aux_mo_221597

open OMA.Aux_mo_221597

theorem OMA.solution : type_of% @OMA.S_mo_221597.main := by
  refine ⟨acuteEq, ?_, ?_⟩
  · unfold twoPoint
    rw [acuteEq]
    exact add_lt_add_left (mul_lt_mul_of_pos_left wideLt pi_pos) _
  · intro a b c d ha hb hc hd
    linarith [(abs_le.mp ha).2, (abs_le.mp hb).2, (abs_le.mp hc).2, (abs_le.mp hd).1]
