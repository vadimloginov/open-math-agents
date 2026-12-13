import OMAStatements.S_mo_319735
import Mathlib

-- Problem: mo-319735
-- Upstream: https://mathoverflow.net/questions/319735
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_319735
open Real intervalIntegral

noncomputable def mode (n t x y : ℝ) :=
  exp (-(2*n^2) * t) * sin (n*x) * sin (n*y)

lemma dt (n t x y : ℝ) :
    deriv (fun s => mode n s x y) t =
      (-(2*n^2) * exp (-(2*n^2)*t)) * sin (n*x) * sin (n*y) := by
  unfold mode
  convert (((((hasDerivAt_id' t).const_mul (-(2*n^2))).exp).mul_const
    (sin (n*x))).mul_const (sin (n*y))).deriv using 1
  ring

lemma pde (n t x y : ℝ) :
    deriv (fun s => mode n s x y) t -
      (deriv (fun r => deriv (fun s => mode n t s y) r) x +
       deriv (fun r => deriv (fun s => mode n t x s) r) y) = 0 := by
  rw [dt]
  unfold mode
  set a := exp (-(2*n^2)*t)
  have h (r : ℝ) := (hasDerivAt_id' r).const_mul n
  simp_rw [fun r => (((h r).sin.const_mul a).mul_const (sin (n*y))).deriv,
    fun r => ((h r).sin.const_mul (a * sin (n*x))).deriv]
  rw [((((h x).cos.mul_const (n*1)).const_mul a).mul_const (sin (n*y))).deriv,
    (((h y).cos.mul_const (n*1)).const_mul (a * sin (n*x))).deriv]
  try unfold a
  ring

lemma space (n : ℕ) (hn : (0 : ℝ) < n) (b : ℝ) :
    (∫ x in (0 : ℝ)..π, ∫ y in (0 : ℝ)..π,
      |b * sin (n*x) * sin (n*y)| ^ (2 : ℝ)) = b^2 * (π/2)^2 := by
  have h : (∫ x in (0 : ℝ)..π, sin (n*x)^2) = π/2 := by
    rw [integral_comp_mul_left (fun x => sin x ^ 2) hn.ne', integral_sin_sq]
    simp only [smul_eq_mul, mul_zero, sin_zero, sin_nat_mul_pi, zero_mul, sub_zero, zero_add]
    field_simp
  simp_rw [Real.rpow_two, sq_abs, mul_pow, integral_const_mul, h, integral_mul_const, integral_const_mul, h]
  ring

lemma timeInt (a b : ℝ) (ha : 0 < a) :
    (∫ t in (0 : ℝ)..1, (-a * exp (-a*t))^2 * b) =
      a / 2 * (1 - exp (-(2*a))) * b := by
  have h (t : ℝ) : exp (-a*t)^2 = exp (-(2*a)*t) := by
    rw [sq, ← exp_add]
    congr 1
    ring
  simp_rw [mul_pow, h]
  rw [integral_mul_const, integral_const_mul,
    integral_comp_mul_left exp (show -(2*a) ≠ 0 by linarith), integral_exp]
  simp only [mul_zero, mul_one, exp_zero, smul_eq_mul]
  field_simp
  ring

end OMA.Aux_mo_319735

open OMA.Aux_mo_319735 Real

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319735.main) := by
  intro H
  obtain ⟨C, hC, bound⟩ := H 1 one_pos 2 (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (C + 1)
  have hn1 : (1 : ℝ) < n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hb := bound (mode n) (pde n) (by
    intro t x y h
    rcases h with rfl | rfl | rfl | rfl <;> simp [mode, sin_nat_mul_pi])
  simp_rw [fun t x y => (sub_eq_zero.mp (pde n t x y)).symm, dt, space n hn0] at hb
  have init (x y : ℝ) : mode n 0 x y = 1 * sin (n*x) * sin (n*y) := by
    simp [mode]
  simp_rw [init, space n hn0, timeInt (2*(n : ℝ)^2) _ (by positivity), ← sqrt_eq_rpow] at hb
  have hn2 : (1 : ℝ) < (n : ℝ)^2 := by nlinarith
  have he : exp (-(2*(2*(n : ℝ)^2))) < 1/2 := by
    rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
    exact lt_of_lt_of_le (by norm_num; linarith [exp_one_gt_d9])
      (exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ 2*(2*(n : ℝ)^2)))
  let b := (π/2)^2
  have bp : 0 < b := by unfold b; positivity
  have hp : 0 < 2*(n : ℝ)^2 / 2 * (1 - exp (-(2*(2*(n : ℝ)^2)))) * b :=
    mul_pos (mul_pos (by positivity) (by linarith)) bp
  rw [one_pow, one_mul, ← two_mul] at hb
  have hs := pow_le_pow_left₀ (by positivity) hb 2
  rw [mul_pow, mul_pow C, Real.sq_sqrt hp.le, Real.sq_sqrt bp.le] at hs
  have hlt : C^2 < 2^2 * (2*(n : ℝ)^2 / 2 * (1 - exp (-(2*(2*(n : ℝ)^2))))) := by
    nlinarith [mul_pos (sq_pos_of_pos hn0) (sub_pos.mpr he)]
  exact (not_lt_of_ge hs) (by simpa only [mul_assoc] using mul_lt_mul_of_pos_right hlt bp)
