import OMAStatements.S_mo_373579
import Mathlib

-- Problem: mo-373579
-- Upstream: https://mathoverflow.net/questions/373579
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373579.main) := by
  intro h
  let b : ContDiffBump (0:ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have H := h Unit (-1) (by norm_num) 1 0 ((),()) ((),()) b b.contDiff b.hasCompactSupport
  unfold OMA.S_mo_373579.derivativePairing at H
  have hval : ∀ x : ℝ, x ≠ 0 → OMA.S_mo_373579.inverseR (-1 : ℂ)
      (1 : (OMA.S_mo_373579.TensorMatrix Unit)ˣ) (x - 0) ((),()) ((),()) = -1 := by
    intro x hx
    simp only [OMA.S_mo_373579.inverseR, OMA.S_mo_373579.twist,
      OMA.S_mo_373579.swapPower, sub_zero]
    have hs : OMA.S_mo_373579.swap Unit = 1 := by
      ext a c; rw [Subsingleton.elim a c]; simp [OMA.S_mo_373579.swap]
      exact Subsingleton.elim _ _
    rw [hs]
    rcases lt_or_gt_of_ne hx with h1 | h1
    · simp [h1]
    · simp [h1, not_lt.mpr h1.le]
  have hae : (fun x : ℝ => deriv b x • OMA.S_mo_373579.inverseR (-1 : ℂ)
      (1 : (OMA.S_mo_373579.TensorMatrix Unit)ˣ) (x - 0) ((),()) ((),()))
      =ᵐ[volume] fun x => -((deriv b x : ℝ) : ℂ) := by
    have : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [this] with x hx
    rw [hval x hx, Complex.real_smul]; ring
  rw [integral_congr_ae hae, integral_neg, integral_complex_ofReal] at H
  have hc : Continuous (deriv b) := (b.contDiff (n := 1)).continuous_deriv le_rfl
  have hz : ∫ x, deriv b x = 0 := by
    apply integral_eq_zero_of_hasDerivAt_of_integrable (f := fun x => b x)
    · intro x; exact ((b.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt
    · exact hc.integrable_of_hasCompactSupport b.hasCompactSupport.deriv
    · exact b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  rw [hz] at H
  have hb : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
  rw [hb, Complex.log_neg_one] at H
  simp [OMA.S_mo_373579.swap, Complex.ext_iff, Real.pi_ne_zero] at H
