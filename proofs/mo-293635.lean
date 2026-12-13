import OMAStatements.S_mo_293635
import Mathlib

-- Problem: mo-293635
-- Upstream: https://mathoverflow.net/questions/293635
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_293635.main := by
  intro Ω _ μ _ f hf hsq
  have h₂ : MemLp f (ENNReal.ofReal 2) μ := by
    simpa using (memLp_two_iff_integrable_sq hf).2 hsq
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
    (memLp_const (1 : ℝ)) h₂
  simpa [Real.norm_eq_abs, Real.rpow_two, integral_const, smul_eq_mul,
    Real.sqrt_eq_rpow] using h
