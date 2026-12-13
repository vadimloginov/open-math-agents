import OMAStatements.S_mo_486812
import Mathlib

-- Problem: mo-486812
-- Upstream: https://mathoverflow.net/questions/486812
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory

namespace OMA.Aux_mo_486812

lemma estimate (a b c d m : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hm : 0 < m) (h : a + 2 * m * b + m ^ 2 * c = d) :
    a + b + c ≤ (1 + 1 / (2 * m) + 1 / m ^ 2) * d := by
  have hp := mul_nonneg (show 0 ≤ 2 * m by positivity) hb
  have hq := mul_nonneg (sq_nonneg m) hc
  rw [add_mul, add_mul, one_mul, div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, one_mul]
  exact add_le_add (add_le_add (by linarith)
    ((le_div_iff₀ (by positivity)).2 (by linarith)))
    ((le_div_iff₀ (by positivity)).2 (by linarith))

end OMA.Aux_mo_486812

theorem OMA.solution : type_of% @OMA.S_mo_486812.main := by
  intro L μ f u v w hL hμ cw du dv h0 h1 he
  have hu := Set.uIcc_of_le hL.le
  rw [← hu] at cw du dv he
  have cu := HasDerivAt.continuousOn du
  have cv := HasDerivAt.continuousOn dv
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul du dv
    (cv.intervalIntegrable) (cw.intervalIntegrable)
  simp only [h1, h0, zero_mul, sub_zero, zero_sub, ← sq] at ibp
  have ia : IntervalIntegrable (fun x => w x ^ 2) volume 0 L :=
    (cw.pow 2).intervalIntegrable
  have ib : IntervalIntegrable (fun x => 2 * μ * (u x * w x)) volume 0 L :=
    (cu.mul cw).intervalIntegrable.const_mul _
  have ic : IntervalIntegrable (fun x => μ ^ 2 * u x ^ 2) volume 0 L :=
    (cu.pow 2).intervalIntegrable.const_mul _
  suffices hid : (∫ x in (0 : ℝ)..L, w x ^ 2) + 2 * μ * (∫ x in (0 : ℝ)..L, v x ^ 2) +
      μ ^ 2 * (∫ x in (0 : ℝ)..L, u x ^ 2) = ∫ x in (0 : ℝ)..L, f x ^ 2 by
    refine ⟨hid, OMA.Aux_mo_486812.estimate _ _ _ _ _ ?_ ?_ ?_ hμ hid⟩
    all_goals exact intervalIntegral.integral_nonneg hL.le (fun x _ => sq_nonneg _)
  symm
  calc
    _ = ∫ x in (0 : ℝ)..L, w x ^ 2 - 2 * μ * (u x * w x) + μ ^ 2 * u x ^ 2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      simp only [← he x hx]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (ia.sub ib) ic, intervalIntegral.integral_sub ia ib,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ibp]
      ring
