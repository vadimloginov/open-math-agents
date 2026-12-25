import OMAStatements.S_mo_448687
import Mathlib
-- ID: mo-448687
-- UTC: 2026-12-25T16:48:12Z
-- SHA: e820ca5994bcf57344b1b44cd0158272474aa396
-- Model: GPT-6
open OMA.S_mo_448687
open MeasureTheory Measure Metric Filter
open scoped Topology
set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_448687.main := by
  classical
  intro p hp ψ hc hn
  have hz (z : ℂ) (h : ∀ b, z = ψ b * z) : z = 0 := by
    by_contra he
    apply hn
    ext b
    exact mul_right_cancel₀ he ((h b).symm.trans (one_mul z).symm)
  refine ⟨?_, ?_, ?_⟩
  · let μ : Measure ℚ_[p] := addHaar
    let F := fun (f : Option ℚ_[p] → ℂ) (x : ℚ_[p]) => ψ (-x) * (f (some x) - f none)
    have cont (f) (hf : IsSmooth p f) : Continuous (F f) :=
      (hc.comp continuous_neg).mul (hf.1.continuous.sub continuous_const)
    have integ (f) (hf : IsSmooth p f) : Integrable (F f) μ := by
      apply (cont f hf).integrable_of_hasCompactSupport
      obtain ⟨R,hR⟩ := hf.2
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℚ_[p]) R)
      intro x hx
      simp only [mem_closedBall, dist_zero_right]
      by_contra! h
      exact hx (by simp [F, hR x h])
    refine ⟨fun f => ∫ x, F f x ∂μ, ?_, ?_, ?_, ?_, ?_⟩
    · intro f g hf hg
      dsimp only
      rw [← integral_add (integ f hf) (integ g hg)]
      congr 1
      funext x
      simp only [F, Pi.add_apply]
      ring
    · intro c f _
      dsimp only
      rw [← integral_const_mul]
      congr 1
      funext x
      simp only [F, Pi.smul_apply, smul_eq_mul]
      ring
    · intro c
      simp [F]
    · intro b f _
      dsimp only
      rw [← integral_add_right_eq_self (μ := μ) (F f) b, ← integral_const_mul]
      congr 1
      funext x
      simp only [F, shiftU, ← mul_assoc, ← AddChar.map_add_eq_mul, neg_add_rev, add_neg_cancel_left]
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
        (isOpen_lt continuous_const (Complex.continuous_re.comp (hc.comp continuous_neg)))
        (0 : ℚ_[p]) (show (0 : ℝ) < (ψ (-0)).re by simp)
      let f : Option ℚ_[p] → ℂ := fun t => t.elim 0 (fun x => if ‖x‖ < r then 1 else 0)
      have hf : IsSmooth p f := by
        constructor
        · apply (IsLocallyConstant.iff_eventually_eq _).mpr
          intro x
          by_cases h : x ∈ ball 0 r
          · filter_upwards [isOpen_ball.mem_nhds h] with y hy
            simp [mem_ball] at h hy; simp [f,h,hy]
          · filter_upwards [(IsUltrametricDist.isClosed_ball 0 r).isOpen_compl.mem_nhds h] with y hy
            have hy' : y ∉ ball 0 r := hy
            simp only [mem_ball, dist_zero_right] at h hy'
            simp [f,h,hy']
        · exact ⟨r, fun x hx => by simp [f, mem_ball, not_lt.mpr hx.le]⟩
      refine ⟨f,hf,?_⟩
      have pos : 0 < ∫ x, (F f x).re ∂μ := by
        apply integral_pos_of_integrable_nonneg_nonzero (x := 0)
          (Complex.continuous_re.comp (cont f hf)) (integ f hf).re
        · intro x
          change 0 ≤ (F f x).re
          by_cases h : x ∈ ball 0 r
          · simpa [F,f,show ‖x‖ < r by simpa using h] using (show 0 < (ψ (-x)).re from hball h).le
          · simp only [mem_ball, dist_zero_right] at h; simp [F,f,h]
        · simp [F,f,hr]
      have pos' : 0 < (∫ x, F f x ∂μ).re  := by
        change 0 < RCLike.re (∫ x, F f x ∂μ)
        rw [← integral_re (integ f hf)]
        exact pos
      intro he
      dsimp only at he
      simp [he] at pos'
  · intro l hl c
    apply hz
    intro b
    have e : shiftU p b (fun _ => c) = fun _ => c := by funext t; cases t <;> rfl
    simpa only [e] using hl b (fun _ => c) ⟨(IsLocallyConstant.iff_eventually_eq _).mpr (fun _ => Eventually.of_forall fun _ => rfl), 0, fun _ _ => rfl⟩
  · intro l hl
    apply LinearMap.ext
    intro z
    exact hz _ (fun b => hl b z)
