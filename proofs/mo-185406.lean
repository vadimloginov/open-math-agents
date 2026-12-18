import OMAStatements.S_mo_185406
import Mathlib

-- Problem: mo-185406
-- Upstream: https://mathoverflow.net/questions/185406
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Real in
theorem OMA.solution : type_of% @OMA.S_mo_185406.main := by
  rintro ⟨g, hg, hc⟩
  have h1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  have hd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hd1 : Differentiable ℝ (deriv g) := h1.differentiable (by norm_num)
  have hc2 : Continuous (deriv (deriv g)) := ((contDiff_succ_iff_deriv (n := 0)).mp (by simpa using h1)).2.2.continuous
  have hgc := hd.continuous
  have key : ∀ n : ℕ, 0 < n → (n:ℝ)^2 * OMA.S_mo_185406.coeff g n
      = (-1:ℝ)^n * deriv g π - deriv g 0 - ∫ x in (0:ℝ)..π, deriv (deriv g) x * cos (n * x) := by
    intro n hn
    have hn' : (n:ℝ) ≠ 0 := by positivity
    have hF : ∀ x, HasDerivAt (fun x => (n:ℝ) * g x * sin (n * x) + deriv g x * cos (n * x))
        ((n:ℝ)^2 * (g x * cos (n * x)) + deriv (deriv g) x * cos (n * x)) x := by
      intro x
      have a := (hd x).hasDerivAt
      have b := (hd1 x).hasDerivAt
      have s := ((hasDerivAt_id' x).const_mul (n:ℝ)).sin
      have c := ((hasDerivAt_id' x).const_mul (n:ℝ)).cos
      have := ((a.const_mul (n:ℝ)).mul s).add (b.mul c)
      exact this.congr_deriv (by ring)
    have hcont : Continuous (fun x => (n:ℝ)^2 * (g x * cos (n * x)) + deriv (deriv g) x * cos (n * x)) := by
      fun_prop
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hcont.intervalIntegrable 0 π)
    have ci : IntervalIntegrable (fun x => (n:ℝ)^2 * (g x * cos (n * x))) MeasureTheory.volume 0 π := by
      apply Continuous.intervalIntegrable; fun_prop
    have ci2 : IntervalIntegrable (fun x => deriv (deriv g) x * cos (n * x)) MeasureTheory.volume 0 π := by
      apply Continuous.intervalIntegrable; fun_prop
    rw [intervalIntegral.integral_add ci ci2, intervalIntegral.integral_const_mul] at e
    unfold OMA.S_mo_185406.coeff
    have hs : sin (n * π) = 0 := Real.sin_nat_mul_pi n
    have hcos : cos (n * π) = (-1)^n := Real.cos_nat_mul_pi n
    simp only [hs, hcos, mul_zero, sin_zero, cos_zero, zero_add] at e
    linarith
  have keyx : ∀ n : ℕ, 0 < n → (n:ℝ)^2 * OMA.S_mo_185406.coeff (fun x => x) n = (-1:ℝ)^n - 1 := by
    intro n hn
    have hF : ∀ x, HasDerivAt (fun x => (n:ℝ) * x * sin (n * x) + cos (n * x))
        ((n:ℝ)^2 * (x * cos (n * x))) x := by
      intro x
      have s := ((hasDerivAt_id' x).const_mul (n:ℝ)).sin
      have c := ((hasDerivAt_id' x).const_mul (n:ℝ)).cos
      have := ((((hasDerivAt_id' x).const_mul (n:ℝ))).mul s).add c
      exact this.congr_deriv (by ring)
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
      ((by fun_prop : Continuous (fun x : ℝ => (n:ℝ)^2 * (x * cos (n * x)))).intervalIntegrable 0 π)
    rw [intervalIntegral.integral_const_mul] at e
    unfold OMA.S_mo_185406.coeff
    have hs : sin (n * π) = 0 := Real.sin_nat_mul_pi n
    have hcos : cos (n * π) = (-1)^n := Real.cos_nat_mul_pi n
    simp only [hs, hcos, mul_zero, sin_zero, cos_zero, zero_add] at e
    linarith
  set B := |deriv g π| + |deriv g 0| + ∫ x in (0:ℝ)..π, |deriv (deriv g) x|
  have bound : ∀ n : ℕ, 0 < n → |(n:ℝ)^2 * OMA.S_mo_185406.coeff g n| ≤ B := by
    intro n hn
    rw [key n hn]
    have hI : |∫ x in (0:ℝ)..π, deriv (deriv g) x * cos (n * x)| ≤ ∫ x in (0:ℝ)..π, |deriv (deriv g) x| := by
      have := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
        (f := fun x => deriv (deriv g) x * cos (n * x)) (g := fun x => |deriv (deriv g) x|)
        Real.pi_pos.le (Filter.Eventually.of_forall (fun x _ => by
          simp only [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)))
        (hc2.abs.intervalIntegrable 0 π)
      simpa using this
    have hp : |(-1:ℝ)^n * deriv g π| = |deriv g π| := by simp [abs_mul]
    have a1 := abs_sub ((-1:ℝ)^n * deriv g π - deriv g 0) (∫ x in (0:ℝ)..π, deriv (deriv g) x * cos (n * x))
    have a2 := abs_sub ((-1:ℝ)^n * deriv g π) (deriv g 0)
    linarith
  obtain ⟨k, hk⟩ := exists_nat_gt B
  have hn : 0 < 2*k+1 := by omega
  have b := bound _ hn
  have e1 := keyx _ hn
  rw [hc _ hn] at b
  have e2 : ((↑(2*k+1):ℝ))^2 * (↑(2*k+1) * OMA.S_mo_185406.coeff (fun x => x) (2*k+1))
      = (↑(2*k+1):ℝ) * ((-1:ℝ)^(2*k+1) - 1) := by rw [← e1]; ring
  rw [e2, pow_succ, pow_mul] at b
  norm_num at b
  rw [abs_of_pos (by positivity)] at b
  linarith
