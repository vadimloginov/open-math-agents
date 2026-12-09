import OMAStatements.S_mo_167476
import Mathlib

-- Problem: mo-167476
-- Upstream: https://mathoverflow.net/questions/167476
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux167476
open MeasureTheory ProbabilityTheory Real
open scoped NNReal

lemma exp_quad_eq {a : ℝ} (ha : 0 < a) (b c x : ℝ) :
    rexp (-a * x ^ 2 + b * x + c) = rexp (c + b ^ 2 / (4 * a)) * rexp (-a * (x - b / (2 * a)) ^ 2) := by
  rw [← Real.exp_add]; congr 1; field_simp; ring

lemma integrable_exp_quad {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    Integrable (fun x : ℝ => rexp (-a * x ^ 2 + b * x + c)) := by
  simp_rw [exp_quad_eq ha]
  exact ((integrable_exp_neg_mul_sq ha).comp_sub_right (b / (2 * a))).const_mul _

lemma integral_exp_quad {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    ∫ x : ℝ, rexp (-a * x ^ 2 + b * x + c) = rexp (c + b ^ 2 / (4 * a)) * √(π / a) := by
  simp_rw [exp_quad_eq ha]
  rw [integral_const_mul]
  congr 1
  rw [integral_sub_right_eq_self (fun x => rexp (-a * x ^ 2)), integral_gaussian]

lemma fW_eq (s u : ℝ≥0) (hs : 0 < s) (hu : 0 < u) (w : ℝ) :
    OMA.S_mo_167476.fW s u w = gaussianPDFReal 0 (s + u) w := by
  set S : ℝ := (s : ℝ) with hSd
  set U : ℝ := (u : ℝ) with hUd
  have hS : 0 < S := hs
  have hU : 0 < U := hu
  have hpt : ∀ x, gaussianPDFReal 0 s x * gaussianPDFReal 0 u (w - x) =
      ((√(2 * π * S))⁻¹ * (√(2 * π * U))⁻¹) *
        rexp (-(1 / (2 * S) + 1 / (2 * U)) * x ^ 2 + (w / U) * x + (-w ^ 2 / (2 * U))) := by
    intro x
    simp only [gaussianPDFReal, sub_zero]
    rw [mul_mul_mul_comm, ← Real.exp_add]
    congr 2
    field_simp; ring
  unfold OMA.S_mo_167476.fW
  simp_rw [hpt]
  rw [integral_const_mul, integral_exp_quad (by positivity)]
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_add]
  rw [mul_comm (rexp _), ← mul_assoc]
  congr 1
  · rw [← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp; ring
  · congr 1
    field_simp; ring

lemma final_const (S U : ℝ) (hS : 0 < S) (hU : 0 < U) :
    ((√(2 * π * U))⁻¹ ^ 2 * (√(2 * π * S))⁻¹ * √(2 * π * (S + U))) *
      √(π / (1 / U + 1 / (2 * S))) * √(π / (U / (2 * (2 * S + U) * (S + U)))) = 1 + S / U := by
  have h1 : (√(2 * π * U))⁻¹ ^ 2 = (2 * π * U)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have h2 : (√(2 * π * S))⁻¹ * √(2 * π * (S + U)) * √(π / (1 / U + 1 / (2 * S))) *
      √(π / (U / (2 * (2 * S + U) * (S + U)))) = 2 * π * (S + U) := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity)]
    rw [show (2 * π * S)⁻¹ * (2 * π * (S + U)) * (π / (1 / U + 1 / (2 * S))) *
        (π / (U / (2 * (2 * S + U) * (S + U)))) = (2 * π * (S + U)) ^ 2 by
      field_simp]
    exact Real.sqrt_sq (by positivity)
  calc _ = (√(2 * π * U))⁻¹ ^ 2 * ((√(2 * π * S))⁻¹ * √(2 * π * (S + U)) *
      √(π / (1 / U + 1 / (2 * S))) * √(π / (U / (2 * (2 * S + U) * (S + U))))) := by ring
    _ = 1 + S / U := by rw [h1, h2]; field_simp; ring

theorem main' (s u : ℝ≥0) (hs : 0 < s) (hu : 0 < u) :
    Integrable (fun p : ℝ × ℝ =>
      OMA.S_mo_167476.kern s u p.1 p.2 ^ 2 * gaussianPDFReal 0 s p.1 * OMA.S_mo_167476.fW s u p.2) ∧
    ∫ p : ℝ × ℝ, OMA.S_mo_167476.kern s u p.1 p.2 ^ 2 * gaussianPDFReal 0 s p.1 *
      OMA.S_mo_167476.fW s u p.2 = 1 + (s : ℝ) / u := by
  set S : ℝ := (s : ℝ) with hSd
  set U : ℝ := (u : ℝ) with hUd
  have hS : 0 < S := hs
  have hU : 0 < U := hu
  set K : ℝ := (√(2 * π * U))⁻¹ ^ 2 * (√(2 * π * S))⁻¹ * √(2 * π * (S + U)) with hK
  set a : ℝ := 1 / U + 1 / (2 * S) with ha
  set b : ℝ := 2 / U with hb
  set c : ℝ := -1 / U + 1 / (2 * (S + U)) with hc
  set β : ℝ := U / (2 * (2 * S + U) * (S + U)) with hβ
  have ha0 : 0 < a := by positivity
  have hβ0 : 0 < β := by positivity
  have hF : (fun p : ℝ × ℝ =>
      OMA.S_mo_167476.kern s u p.1 p.2 ^ 2 * gaussianPDFReal 0 s p.1 * OMA.S_mo_167476.fW s u p.2)
      = fun p => K * rexp (-a * p.1 ^ 2 + (b * p.2) * p.1 + c * p.2 ^ 2) := by
    funext p
    obtain ⟨x, w⟩ := p
    simp only
    unfold OMA.S_mo_167476.kern
    rw [fW_eq s u hs hu]
    have hpos := gaussianPDFReal_pos 0 (s + u) w (by positivity)
    rw [div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, sq (gaussianPDFReal 0 (s + u) w),
      ← div_div, mul_div_assoc, div_self hpos.ne', mul_one]
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_add]
    rw [← hSd, ← hUd]
    rw [show -a * x ^ 2 + b * w * x + c * w ^ 2 =
        (-(w - x) ^ 2 / (2 * U) + -(w - x) ^ 2 / (2 * U) + -x ^ 2 / (2 * S)) - -w ^ 2 / (2 * (S + U)) by
      rw [ha, hb, hc]; field_simp; ring]
    rw [Real.exp_sub, Real.exp_add, Real.exp_add, hK]
    have : 0 < √(2 * π * (S + U)) := by positivity
    field_simp
  have hinner : ∀ w : ℝ, ∫ x : ℝ, K * rexp (-a * x ^ 2 + (b * w) * x + c * w ^ 2) =
      (K * √(π / a)) * rexp (-β * w ^ 2) := by
    intro w
    rw [integral_const_mul, integral_exp_quad ha0]
    rw [show c * w ^ 2 + (b * w) ^ 2 / (4 * a) = -β * w ^ 2 by
      rw [ha, hb, hc, hβ]; field_simp; ring]
    ring
  have hKpos : 0 < K := by positivity
  have hint : Integrable (fun p : ℝ × ℝ => K * rexp (-a * p.1 ^ 2 + (b * p.2) * p.1 + c * p.2 ^ 2)) := by
    rw [Measure.volume_eq_prod, integrable_prod_iff' (by
      apply Continuous.aestronglyMeasurable; fun_prop)]
    refine ⟨Filter.Eventually.of_forall fun w => ?_, ?_⟩
    · show Integrable (fun x : ℝ => K * rexp (-a * x ^ 2 + (b * w) * x + c * w ^ 2))
      exact (integrable_exp_quad ha0 (b * w) (c * w ^ 2)).const_mul K
    have : (fun w : ℝ => ∫ x : ℝ, ‖K * rexp (-a * x ^ 2 + (b * w) * x + c * w ^ 2)‖) =
        fun w => (K * √(π / a)) * rexp (-β * w ^ 2) := by
      funext w
      rw [← hinner w]
      congr 1; funext x
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [this]
    exact (integrable_exp_neg_mul_sq hβ0).const_mul _
  rw [hF]
  refine ⟨hint, ?_⟩
  rw [Measure.volume_eq_prod, integral_prod_symm _ hint]
  simp only
  simp_rw [hinner]
  rw [integral_const_mul, integral_gaussian, hK, ha, hβ]
  exact final_const S U hS hU

end OMA.Aux167476

theorem OMA.solution : type_of% @OMA.S_mo_167476.main := by
  intro s u hs hu
  exact OMA.Aux167476.main' s u hs hu
