import OMAStatements.S_mo_283719
import Mathlib
-- ID: mo-283719
-- UTC: 2026-12-23T16:01:28Z
-- SHA: f08375248bc516d48ac65ab0622820cb107592b1
-- Model: GPT-6
-- Fricke inversion reduces the special value to the large imaginary argument.
-- The Galois orbit and its signed product still need to be determined.
open Complex ModularForm OMA.S_mo_283719

theorem OMA.partial_1 (z : ℂ) : dedekindEta z = ModularForm.eta z := by
  unfold dedekindEta ModularForm.eta
  simp_rw [eta_q_eq_cexp]
  congr 2
  push_cast
  ring

theorem OMA.partial_2 (z : ℂ) (hz : 0 < z.im) :
    etaQuotientF (-1 / (4*z)) = I / (2*z) * etaQuotientF z := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have h2 : 0 < (2*z).im := by simpa using hz
  have h4 : 0 < (4*z).im := by simpa using hz
  have hs (w : ℂ) (hw : w ≠ 0) : sqrt w ^ 2 = w := by
    rw [sqrt_eq_exp hw, ← exp_nat_mul]
    push_cast
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0), exp_log hw]
  have hp : sqrt (4*z) * sqrt z = 2*z := by
    rw [sqrt_eq_exp (by exact mul_ne_zero (by norm_num) hn), sqrt_eq_exp hn, ← exp_add]
    have hl := log_ofReal_mul (show (0:ℝ) < 4 by norm_num) hn
    rw [ofReal_ofNat] at hl
    rw [hl, show Real.log 4 = 2 * Real.log 2 by
      convert Real.log_pow 2 2 using 1 <;> norm_num]
    push_cast
    rw [show (2 * (Real.log 2 : ℂ) + log z) / 2 + log z / 2 =
      (Real.log 2 : ℂ) + log z by ring, exp_add, exp_log hn, ← ofReal_exp,
      Real.exp_log (by norm_num : (0:ℝ) < 2)]
    norm_num
  have he (w : ℂ) (hw : 0 < w.im) :
      ModularForm.eta (-1/w) = (sqrt I)⁻¹ * (sqrt w * ModularForm.eta w) :=
    eta_comp_eq_csqrt_I_inv hw
  unfold etaQuotientF
  simp_rw [OMA.partial_1]
  rw [show 4 * (-1 / (4*z)) = -1/z by ring,
      show 2 * (-1 / (4*z)) = -1/(2*z) by ring, he _ h4, he _ hz, he _ h2]
  have alg (a b c d e f g : ℂ) :
      a * (b⁻¹ * (c * d)) * (b⁻¹ * (sqrt z * e)) /
        (b⁻¹ * (f * g)) ^ 4 =
      ((b^2)⁻¹ * (c * sqrt z) / (((b^2)⁻¹)^2 * (f^2)^2)) * (a * e * d / g^4) := by
    simp only [div_eq_mul_inv, mul_inv_rev, inv_pow, inv_inv, mul_pow]
    ring
  rw [alg, hp, hs _ I_ne_zero, hs _ (mul_ne_zero (by norm_num) hn)]
  congr 1
  field_simp [I_ne_zero]

