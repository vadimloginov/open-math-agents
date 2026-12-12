import OMAStatements.S_mo_282001
import Mathlib

-- Problem: mo-282001
-- Upstream: https://mathoverflow.net/questions/282001
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_282001.main := by
  intro u f a b c g₀ g₁ ha hb hc hu hf he h₀ h₁
  have hd : ContDiff ℝ 1 (deriv u) := hu.deriv'
  have du := hu.differentiable (by norm_num)
  have dd := hd.differentiable one_ne_zero
  have i : IntervalIntegrable (fun x => deriv u x ^ 2) volume 0 1 := (hd.continuous.pow 2).intervalIntegrable (μ := volume) 0 1
  have j : IntervalIntegrable (fun x => c * u x ^ 2) volume 0 1 := (hu.continuous.pow 2).const_mul c |>.intervalIntegrable (μ := volume) 0 1
  have k : IntervalIntegrable (fun x => f x * u x) volume 0 1 := (hf.mul hu.continuous).intervalIntegrable (μ := volume) 0 1
  have ft : (∫ x in (0 : ℝ)..1, (deriv u x)^2 + c * (u x)^2 - f x * u x) =
      deriv u 1 * u 1 - deriv u 0 * u 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => deriv u x * u x) _ ((i.add j).sub k)
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    rw [← he x hx]
    rw [show deriv u x ^ 2 + c * u x ^ 2 - (-deriv (deriv u) x + c * u x) * u x =
      deriv (deriv u) x * u x + deriv u x * deriv u x by ring]
    exact (dd x).hasDerivAt.mul (du x).hasDerivAt
  rw [intervalIntegral.integral_sub (i.add j) k, intervalIntegral.integral_add i j,
    intervalIntegral.integral_const_mul] at ft
  have en : (∫ x in (0 : ℝ)..1, (deriv u x)^2) + c * (∫ x in (0 : ℝ)..1, (u x)^2) +
      b / a * (u 0 ^ 2 + u 1 ^ 2) =
      (∫ x in (0 : ℝ)..1, f x * u x) + 1 / a * (g₀ * u 0 + g₁ * u 1) := by
    rw [← h₀, ← h₁]
    field_simp
    linear_combination a * ft
  refine ⟨en, ?_, ?_, ?_⟩
  · intro hz h0 h1 x hx
    have iz : (∫ t in (0 : ℝ)..1, f t * u t) = 0 := by
      trans ∫ _ in (0 : ℝ)..1, (0 : ℝ)
      · apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le zero_le_one]
        intro t ht
        simp [hz t ht]
      simp
    rw [iz, h0, h1] at en
    have ip : 0 ≤ ∫ t in (0 : ℝ)..1, (deriv u t)^2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    have jp : 0 ≤ c * (∫ t in (0 : ℝ)..1, (u t)^2) :=
      mul_nonneg hc (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _)
    have bp := div_pos hb ha
    have zp : u 0 ^ 2 + u 1 ^ 2 = 0 := by
      by_contra hn
      have hp : 0 < u 0 ^ 2 + u 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hn)
      linarith [mul_pos bp hp]
    have zu : u 0 = 0 := by nlinarith [sq_nonneg (u 1)]
    rw [zp] at en
    have zz : (∫ t in (0 : ℝ)..1, (deriv u t)^2) = 0 := by linarith
    have ae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
      (Filter.Eventually.of_forall fun t => sq_nonneg (deriv u t)) i).mp zz
    have zx : (∫ t in (0 : ℝ)..x, deriv u t) = 0 := by
      trans ∫ _ in (0 : ℝ)..x, (0 : ℝ)
      · apply intervalIntegral.integral_congr_ae_restrict
        rw [Set.uIoc_of_le hx.1]
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (Set.Ioc_subset_Ioc_right hx.2) ae] with t ht
        exact sq_eq_zero_iff.mp ht
      simp
    rw [intervalIntegral.integral_deriv_eq_sub (fun t _ => du t)
      (hd.continuous.intervalIntegrable _ _), zu, sub_zero] at zx
    exact zx
  · have young : 1 / a * (g₀ * u 0 + g₁ * u 1) ≤
        b / (2 * a) * (u 0 ^ 2 + u 1 ^ 2) + 1 / (2 * a * b) * (g₀ ^ 2 + g₁ ^ 2) := by
      field_simp
      nlinarith [sq_nonneg (b * u 0 - g₀), sq_nonneg (b * u 1 - g₁)]
    rw [show b / a = 2 * (b / (2 * a)) by field_simp] at en
    linarith only [en, young]
  · intro x hx
    rw [show deriv (deriv u) x = -f x + c * u x by linarith [he x hx]]
    simpa [abs_mul, abs_of_nonneg hc] using abs_add_le (-f x) (c * u x)
