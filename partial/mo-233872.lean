import OMAStatements.S_mo_233872
import Mathlib

-- ID: mo-233872
-- UTC: 2026-12-23T16:17:30Z
-- SHA: 668662b05aa4c78bf81720af994cc6aff819f71c
-- Upstream main: 2f547c73a2e6cec3565189ed69d66e7b11eb6a21
-- Model: GPT-6
-- Strict L² coercivity. A uniform L^(5/2) bound and attainment by
-- a smooth positive decreasing radial profile remain to be proved.
open OMA.S_mo_233872 MeasureTheory FourierTransform

theorem OMA.partial_1 (f : L2) (hf : MemHHalf f) (hn : f ≠ 0) :
    ‖f‖ ^ 2 < hHalfEnergy f := by
  let g : L2 := 𝓕 f
  have gn : ‖g‖ = ‖f‖ := Lp.norm_fourier_eq f
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp g).aestronglyMeasurable).mp (Lp.memLp g)
  have he : ‖f‖ ^ 2 = ∫ x : R3, ‖g x‖ ^ 2 := by
    rw [← gn, ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
  unfold MemHHalf at hf
  have hw (x : R3) (hx : x ≠ 0) :
      1 < Real.sqrt (4 * Real.pi ^ 2 * ‖x‖ ^ 2 + 1) := by
    rw [Real.lt_sqrt (by norm_num)]
    have : 0 < 4 * Real.pi ^ 2 * ‖x‖ ^ 2 := by positivity
    linarith
  have ha : (fun x : R3 => ‖g x‖ ^ 2) ≤ᵐ[volume]
      fun x => Real.sqrt (4 * Real.pi ^ 2 * ‖x‖ ^ 2 + 1) * ‖g x‖ ^ 2 := by
    filter_upwards [volume.ae_ne (0 : R3)] with x hx
    exact le_mul_of_one_le_left (sq_nonneg _) (hw x hx).le
  rw [he]
  refine lt_of_le_of_ne (integral_mono_ae hi hf ha) ?_
  intro h
  have hz : g = 0 := by
    apply Lp.ext
    filter_upwards [(integral_eq_iff_of_ae_le hi hf ha).mp h, volume.ae_ne (0 : R3),
      Lp.coeFn_zero ℂ 2 (volume : Measure R3)] with x eq hx h0
    rw [h0]
    by_contra hne
    exact (lt_mul_of_one_lt_left (pow_pos (norm_pos_iff.mpr hne) 2) (hw x hx)).ne eq
  exact hn (norm_eq_zero.mp (gn.symm.trans (by rw [hz, norm_zero])))
