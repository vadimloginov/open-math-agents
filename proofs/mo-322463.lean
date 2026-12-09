import OMAStatements.S_mo_322463
import Mathlib

-- Problem: mo-322463
-- Upstream: https://mathoverflow.net/questions/322463
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux322463

open Complex Real

theorem stepA (w : ℂ) : jacobiTheta (w - 1) = jacobiTheta₂ (1 / 2) w := by
  rw [jacobiTheta_eq_jacobiTheta₂]
  unfold jacobiTheta₂
  refine tsum_congr (fun n => ?_)
  unfold jacobiTheta₂_term
  obtain ⟨k, hk⟩ := Int.even_mul_succ_self n
  have hk' : (n : ℂ) * (n + 1) = k + k := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hk
  have : 2 * π * I * n * 0 + π * I * n ^ 2 * (w - 1)
      = (2 * π * I * n * (1 / 2) + π * I * n ^ 2 * w) + ((-k : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    linear_combination (-(π * I)) * hk'
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem sol (τ : ℂ) (hτ : 0 < τ.im) :
    HasSum (fun n : ℕ => 2 * cexp (2 * π * I * τ * (((2 * n + 1 : ℕ) : ℂ) ^ 2 / 8)))
      (jacobiTheta (-(τ + 1) / τ) / (-I * τ) ^ (1 / 2 : ℂ)) := by
  have hτ0 : τ ≠ 0 := by
    rintro rfl
    simp at hτ
  have hre : 0 < (-I * τ).re := by
    simpa only [neg_mul, neg_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, neg_neg] using hτ
  have hne : (-I * τ) ≠ 0 := by
    intro h
    rw [h] at hre
    simp at hre
  have hc : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff, not_and_or]
    exact Or.inl hne
  have harg : (-I * τ).arg ≠ π := by
    intro h
    rw [Complex.arg_eq_pi_iff] at h
    linarith [h.1]
  have e1 : -(τ + 1) / τ = -1 / τ - 1 := by
    field_simp
    ring
  have e2 : -I * (-1 / τ) = (-I * τ)⁻¹ := by
    have : I ≠ 0 := I_ne_zero
    field_simp
    rw [I_sq]
  have e3 : (-(1 / 2 : ℂ)) / (-1 / τ) = τ / 2 := by
    field_simp
  have e4 : -1 / (-1 / τ) = τ := by
    field_simp
  have key : jacobiTheta (-(τ + 1) / τ) / (-I * τ) ^ (1 / 2 : ℂ)
      = cexp (π * I * τ / 4) * jacobiTheta₂ (τ / 2) τ := by
    rw [e1, stepA, ← jacobiTheta₂_neg_left, jacobiTheta₂_functional_equation, e2, e3, e4,
      Complex.inv_cpow _ _ harg]
    have e5 : -π * I * (-(1 / 2 : ℂ)) ^ 2 / (-1 / τ) = π * I * τ / 4 := by
      field_simp
      norm_num
    rw [e5]
    field_simp
  rw [key]
  have hF : HasSum (fun n : ℤ => cexp (2 * π * I * τ * ((2 * (n : ℂ) + 1) ^ 2 / 8)))
      (cexp (π * I * τ / 4) * jacobiTheta₂ (τ / 2) τ) := by
    have h := (hasSum_jacobiTheta₂_term (τ / 2) hτ).mul_left (cexp (π * I * τ / 4))
    refine h.congr_fun (fun n => ?_)
    unfold jacobiTheta₂_term
    rw [← Complex.exp_add]
    congr 1
    ring
  have hg : Summable (fun n : ℕ => cexp (2 * π * I * τ * ((2 * (n : ℂ) + 1) ^ 2 / 8))) := by
    have := hF.summable.comp_injective Nat.cast_injective
    refine this.congr (fun n => ?_)
    simp
  have h2 := HasSum.of_nat_of_neg_add_one
    (f := fun n : ℤ => cexp (2 * π * I * τ * ((2 * (n : ℂ) + 1) ^ 2 / 8)))
    (by simpa using hg.hasSum)
    (by
      refine hg.hasSum.congr_fun (fun n => ?_)
      congr 2
      push_cast
      ring)
  have h3 := hF.unique h2
  rw [h3, ← two_mul]
  refine (hg.hasSum.mul_left 2).congr_fun (fun n => ?_)
  push_cast
  rfl

end OMA.Aux322463

theorem OMA.solution : type_of% @OMA.S_mo_322463.main := by
  intro τ hτ
  exact OMA.Aux322463.sol τ hτ
