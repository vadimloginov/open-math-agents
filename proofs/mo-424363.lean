import OMAStatements.S_mo_424363
import Mathlib

-- Problem: mo-424363
-- Upstream: https://mathoverflow.net/questions/424363
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_424363
open MeasureTheory Real

noncomputable def M (b : ℝ) (n : ℕ) : ℝ :=
  ∫ x : ℝ, (x+b)^n * exp (-(x^2))

lemma integ (b : ℝ) (n k : ℕ) :
    Integrable fun x : ℝ => (x+b)^n * x^k * exp (-(x^2)) := by
  induction n generalizing k with
  | zero =>
    simpa using integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos
      (s := (k : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  | succ n ih =>
    convert! (ih (k+1)).add ((ih k).const_mul b) using 1
    ext x
    simp only [Pi.add_apply]
    ring

lemma recM (b : ℝ) (n : ℕ) :
    M b (n+1) = b * M b n + n / 2 * M b (n-1) := by
  have hi (j : ℕ) : Integrable fun x : ℝ => (x+b)^j * exp (-(x^2)) := by
    simpa using integ b j 0
  have hu (x : ℝ) : HasDerivAt (fun y => (y+b)^n) (n * (x+b)^(n-1)) x := by
    simpa [Pi.pow_def] using ((hasDerivAt_id' x).add_const b).pow n
  have hv (x : ℝ) : HasDerivAt (fun y => exp (-(y^2))) (-2*x*exp (-(x^2))) x := by
    convert! ((hasDerivAt_pow 2 x).neg.exp) using 1
    simp only [Pi.neg_apply]
    ring
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u' := fun x => (n : ℝ) * (x+b)^(n-1))
    (v' := fun x => -2*x*exp (-(x^2)))
    (fun x _ => hu x) (fun x _ => hv x) (by
      convert! (integ b n 1).const_mul (-2) using 1
      ext x
      simp only [Pi.mul_apply]
      ring) (by
      convert! (hi (n-1)).const_mul (n : ℝ) using 1
      ext x
      simp only [Pi.mul_apply]
      ring) (hi n)
  simp only [show ∀ x : ℝ, (x+b)^n * (-2*x*exp (-(x^2))) =
      -2 * ((x+b)^(n+1)*exp (-(x^2))) + (2*b)*((x+b)^n*exp (-(x^2))) by
        intro x; ring, mul_assoc (n : ℝ), integral_add ((hi (n+1)).const_mul (-2))
          ((hi n).const_mul (2*b)), integral_const_mul] at h
  unfold M
  linarith

end OMA.Aux_mo_424363

open OMA.Aux_mo_424363 OMA.S_mo_424363 MeasureTheory Complex

theorem OMA.solution : type_of% @OMA.S_mo_424363.main := by
  intro n b
  rw [← integral_add_right_eq_self _ b]
  have hM : (∫ x : ℝ, ((↑(x+b) : ℂ)^n * Complex.exp (-((↑(x+b) - (b : ℂ))^2)))) =
      (M b n : ℂ) := by
    unfold M
    rw [← integral_complex_ofReal]
    simp
  rw [hM, zpow_neg, zpow_natCast, mul_assoc, eq_comm, inv_mul_eq_iff_eq_mul₀ (by simp), eq_comm]
  clear hM
  induction n using Nat.twoStepInduction with
  | zero =>
    have hz : M b 0 = Real.sqrt Real.pi := by
      simpa [M] using integral_gaussian 1
    simp [hz, physHermite]
  | one =>
    have hz : M b 0 = Real.sqrt Real.pi := by
      simpa [M] using integral_gaussian 1
    rw [recM b 0, hz]
    simp [physHermite]
    ring
  | more n ih jh =>
    rw [recM b (n+1), Nat.add_sub_cancel, physHermite]
    push_cast
    simp only [pow_succ (2*I) (n+1), pow_succ (2*I) n] at jh ⊢
    linear_combination (2*I*b) * jh - 2*((n:ℂ)+1) * ih +
      2*((n:ℂ)+1)*(2*I)^n*(M b n : ℂ) * Complex.I_sq
