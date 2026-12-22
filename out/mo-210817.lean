import OMAStatements.S_mo_210817
import Mathlib

-- ID: mo-210817
-- UTC: 2026-12-22T16:24:26Z
-- SHA: 5dd2764788cd9844346a1664cf0d00acd64fc599
-- Model: GPT-6

open MeasureTheory OMA.S_mo_210817

theorem OMA.solution : type_of% @OMA.S_mo_210817.main := by
  intro p q b hp _ hb _ β _
  have hc (t : ℝ) : ‖chirp t‖ = 1 := by
    simp [chirp, Complex.norm_exp, pow_two]
  have hphase (x : ℝ) :
      (fun y : ℝ => Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) * chirp (x+y) * test y) =
      (Set.Icc (1 : ℝ) 2).indicator (fun _ => chirp x) := by
    funext y
    by_cases h : y ∈ Set.Icc (1 : ℝ) 2
    · simp only [test, Set.indicator_of_mem h, chirp, Complex.ofReal_add, ← Complex.exp_add]
      congr 1
      ring
    · simp [test, Set.indicator_of_notMem h]
  have ht (x : ℝ) : ‖transform chirp test x‖ = 1 := by
    unfold transform
    rw [hphase, integral_indicator measurableSet_Icc, setIntegral_const]
    norm_num [Measure.real, Real.volume_Icc, hc]
  refine ⟨⟨by unfold chirp; fun_prop, hc⟩, ?_, ?_, ?_, ht, ?_⟩
  · unfold test
    apply Measurable.indicator _ measurableSet_Icc
    fun_prop
  · have he : (fun y : ℝ => ‖test y‖ ^ p * |y| ^ (b*p)) =
        (Set.Icc (1 : ℝ) 2).indicator (fun y => |y| ^ (b*p)) := by
      funext y
      by_cases h : y ∈ Set.Icc (1 : ℝ) 2
      · simp [test, Set.indicator_of_mem h, Complex.norm_exp, pow_two]
      · simp [test, Set.indicator_of_notMem h, Real.zero_rpow (show p ≠ 0 by linarith)]
    rw [he, integrable_indicator_iff measurableSet_Icc]
    have hbp : 0 < b*p := mul_pos hb (by linarith)
    exact (continuous_abs.rpow_const (fun _ => Or.inr hbp.le)).integrableOn_Icc
  · intro x
    rw [hphase, integrable_indicator_iff measurableSet_Icc]
    exact continuous_const.integrableOn_Icc
  · intro h
    apply not_integrableOn_Ioi_rpow (β*q)
    refine h.integrableOn.congr_fun ?_ measurableSet_Ioi
    intro x hx
    simp [ht, abs_of_pos (show 0 < x from hx)]
