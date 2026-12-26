import OMAStatements.S_arxiv_2609_26745
import Mathlib
-- ID: arxiv-2609.26745
-- UTC: 2026-12-26T15:46:02Z
-- SHA: 2127697b5adf37c3a1d4a44d73d6d9ac454dba98
-- Model: GPT-6
-- The area estimate leaves the case of immersions with area below Lawson's.
-- One must then bound the curvature contribution by the area deficit from below.
open OMA.S_arxiv_2609_26745 Real MeasureTheory Set

set_option maxHeartbeats 1600000 in
theorem OMA.partial_1 (f : Lift) (hf : SpansGreatCircle f) :
    (∫ u in (0:ℝ)..π, ∫ v in (-π / 2)..(π / 2),
      Real.sqrt (metricDet f u v)) ≤ willmore f := by
  have smooth (g : Lift) (n : ℕ) (hg : ContDiff ℝ (n + 1) (Function.uncurry g)) :
      ContDiff ℝ n (Function.uncurry (du g)) ∧ ContDiff ℝ n (Function.uncurry (dv g)) := by
    have hu : ContDiff ℝ (n+1)
        (Function.uncurry (fun p : ℝ × ℝ => fun t : ℝ => g t p.2)) :=
      hg.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    have hv : ContDiff ℝ (n+1)
        (Function.uncurry (fun p : ℝ × ℝ => fun t : ℝ => g p.1 t)) :=
      hg.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    exact ⟨hu.fderiv_apply contDiff_fst (contDiff_const (c := (1:ℝ))) le_rfl,
      hv.fderiv_apply contDiff_snd (contDiff_const (c := (1:ℝ))) le_rfl⟩
  obtain ⟨hu,hv⟩ := smooth f 1 hf.1
  obtain ⟨huu,huv⟩ := smooth (du f) 0 hu
  have hvv := (smooth (dv f) 0 hv).2
  let c (v : ℝ) := max (-π/2) (min v (π/2))
  have hab : -π/2 ≤ π/2 := by linarith [Real.pi_pos]
  have cp (v : ℝ) : |c v| ≤ π/2 := by
    rw [abs_le, ← neg_div]
    exact ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have ce (v : ℝ) (h : v ∈ Icc (-π/2) (π/2)) : c v = v :=
    (congrArg (max (-π/2)) (min_eq_left h.2)).trans (max_eq_right h.1)
  have hc : Continuous (fun p : ℝ × ℝ => (p.1,c p.2)) := by unfold c; fun_prop
  have a : Continuous (fun p : ℝ × ℝ => du f p.1 (c p.2)) := hu.continuous.comp hc
  have b : Continuous (fun p : ℝ × ℝ => dv f p.1 (c p.2)) := hv.continuous.comp hc
  have aa := a.inner (𝕜 := ℝ) a
  have bb := b.inner (𝕜 := ℝ) b
  have ab := a.inner (𝕜 := ℝ) b
  have d : Continuous (fun p : ℝ × ℝ => metricDet f p.1 (c p.2)) :=
    (aa.mul bb).sub (ab.pow 2)
  have nz (p : ℝ × ℝ) : metricDet f p.1 (c p.2) ≠ 0 :=
    (hf.2.1 _ _ (cp _)).2.2.ne'
  have m : Continuous (fun p : ℝ × ℝ => meanCurvature f p.1 (c p.2)) := by
    have t := (((bb.div d nz).smul (huu.continuous.comp hc)).sub
      (((continuous_const (y := (2:ℝ))).mul ab |>.div d nz).smul
        (huv.continuous.comp hc))).add ((aa.div d nz).smul (hvv.continuous.comp hc))
    have x := hf.1.continuous.comp hc
    exact ((t.sub ((t.inner (𝕜 := ℝ) x).smul x)).sub
      ((((bb.mul (t.inner (𝕜 := ℝ) a)).sub (ab.mul (t.inner (𝕜 := ℝ) b))).div d nz).smul a)).sub
      ((((aa.mul (t.inner (𝕜 := ℝ) b)).sub (ab.mul (t.inner (𝕜 := ℝ) a))).div d nz).smul b)
  let A (u v : ℝ) := Real.sqrt (metricDet f u (c v))
  let W (u v : ℝ) := (1 + ‖meanCurvature f u (c v)‖ ^ 2 / 4) * A u v
  have ca : Continuous (Function.uncurry A) := d.sqrt
  have cw : Continuous (Function.uncurry W) :=
    (continuous_const.add ((m.norm.pow 2).div_const 4)).mul ca
  have ci (g : ℝ → ℝ → ℝ) (h : Continuous (Function.uncurry g)) :
      Continuous (fun u => ∫ v in (-π/2)..(π/2), g u v) := by
    simp_rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    exact continuous_parametric_integral_of_continuous h isCompact_Icc
  have cs (g : ℝ → ℝ → ℝ) (h : Continuous (Function.uncurry g)) (u : ℝ) :
      Continuous (g u) := h.comp (continuous_const.prodMk continuous_id)
  have eq (g : ℝ → ℝ → ℝ) (u : ℝ) :
      (∫ v in (-π/2)..(π/2), g u v) = ∫ v in (-π/2)..(π/2), g u (c v) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    exact fun v h => congrArg (g u) (ce v h).symm
  unfold willmore
  simp_rw [eq (fun u v => Real.sqrt (metricDet f u v)),
    eq (fun u v => (1 + ‖meanCurvature f u v‖ ^ 2 / 4) * Real.sqrt (metricDet f u v))]
  apply intervalIntegral.integral_mono_on Real.pi_pos.le
    ((ci A ca).intervalIntegrable _ _) ((ci W cw).intervalIntegrable _ _)
  intro u _
  apply intervalIntegral.integral_mono_on hab
    ((cs A ca u).intervalIntegrable _ _) ((cs W cw u).intervalIntegrable _ _)
  intro v _
  exact le_mul_of_one_le_left (Real.sqrt_nonneg _) (le_add_of_nonneg_right (by positivity))

