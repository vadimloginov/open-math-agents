import OMAStatements.S_mo_119210
import Mathlib

-- Problem: mo-119210
-- Upstream: https://mathoverflow.net/questions/119210
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Filter Topology OMA.S_mo_119210 in
theorem OMA.solution : type_of% @OMA.S_mo_119210.main := by
  intro n hn s z hz hns
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw : (z - (n : ℂ) * s) / (n : ℂ) = 0 := by rw [hns, sub_self, zero_div]
  have hI : ∀ x : ℝ, 2 ≤ x →
      logarithmicIntegralDifference 0 x = (Real.log (Real.log x / Real.log 2) : ℂ) := by
    intro x hx
    have hlx : 0 < Real.log x := Real.log_pos (by linarith)
    unfold logarithmicIntegralDifference
    have : (fun u : ℝ => Complex.exp (0 * (u : ℂ)) / (u : ℂ)) = fun u : ℝ => ((u⁻¹ : ℝ) : ℂ) := by
      funext u; simp
    rw [this, intervalIntegral.integral_ofReal, integral_inv_of_pos hl2 hlx]
  have hS : ∀ x : ℝ, 2 ≤ x →
      signedSummand n s z x = summandSign z * (Real.log (Real.log x / Real.log 2) : ℂ) := by
    intro x hx; unfold signedSummand; rw [hw, hI x hx]
  refine ⟨hS, ?_⟩
  have hL : Tendsto (fun x : ℝ => Real.log (Real.log x / Real.log 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.atTop_div_const hl2)
  by_cases h1 : z = 1
  · rw [if_pos h1]
    refine hL.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with x hx
    rw [hS x hx, summandSign, if_pos h1, one_mul, Complex.ofReal_re]
  · rw [if_neg h1]
    refine (tendsto_neg_atTop_atBot.comp hL).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with x hx
    rw [hS x hx, summandSign, if_neg h1]
    simp
