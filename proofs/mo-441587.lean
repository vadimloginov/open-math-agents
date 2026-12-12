import OMAStatements.S_mo_441587
import Mathlib

-- Problem: mo-441587
-- Upstream: https://mathoverflow.net/questions/441587
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory


open scoped FourierTransform

theorem OMA.solution : type_of% @OMA.S_mo_441587.main := by
  intro f g hf hg ξ
  have eq (h : ℝ → ℂ) : OMA.S_mo_441587.fourier h ξ = 𝓕 h (-ξ) := by
    rw [OMA.S_mo_441587.fourier, Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with x
    rw [smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [eq, eq, eq]
  exact Real.fourier_mul_convolution_eq hf hg (-ξ)
