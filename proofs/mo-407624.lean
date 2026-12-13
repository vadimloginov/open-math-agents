import OMAStatements.S_mo_407624
import Mathlib

-- Problem: mo-407624
-- Upstream: https://mathoverflow.net/questions/407624
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_407624.main := by
  intro x T ψ c A B θ φ Z hT hTx hc _ hB hθ dθ hφ dφ hZ herr hsum
  have hx := hT.trans hTx
  have xp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hl := Real.log_nonneg hx
  let E := -c * θ (2 * T + 1) * Real.log x / φ (2 * T + 1)
  have bound (z : ℂ) (hz : z ∈ Z) : ‖(x : ℂ) ^ z‖ ≤ x * Real.exp E := by
    obtain ⟨hi, hr⟩ := hZ z hz
    have hu : 0 ≤ 2 * |z.im| + 1 := by positivity
    have huv : 2 * |z.im| + 1 ≤ 2 * T + 1 := by linarith
    have hd : c * θ (2 * T + 1) / φ (2 * T + 1) ≤
        c * θ (2 * |z.im| + 1) / φ (2 * |z.im| + 1) :=
      div_le_div₀ (mul_pos hc (hθ _ hu)).le (mul_le_mul_of_nonneg_left (dθ _ _ hu huv) hc.le)
        (hφ _ hu) (dφ _ _ hu huv)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos xp, Real.rpow_def_of_pos xp]
    calc
      _ ≤ Real.exp (Real.log x * (1 - c * θ (2 * T + 1) / φ (2 * T + 1))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hr.trans (sub_le_sub_left hd 1)) hl)
      _ = Real.exp (Real.log x + E) := by congr 1; dsimp [E]; ring
      _ = _ := by rw [Real.exp_add, Real.exp_log xp]
  have hs : (∑ z ∈ Z, ‖z‖⁻¹) ≤ B * (Real.log x) ^ 2 :=
    hsum.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_nonneg hT)
        (Real.log_le_log (zero_lt_one.trans_le hT) hTx) 2) hB)
  let S := ∑ z ∈ Z, (x : ℂ) ^ z / z
  have hS : ‖S‖ ≤ B * x * Real.log x ^ 2 * Real.exp E := by
    calc
      ‖S‖ ≤ ∑ z ∈ Z, ‖(x : ℂ) ^ z / z‖ := norm_sum_le _ _
      _ ≤ ∑ z ∈ Z, x * Real.exp E * ‖z‖⁻¹ := by
        refine Finset.sum_le_sum fun z hz => ?_
        rw [norm_div, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (bound z hz) (by positivity)
      _ = x * Real.exp E * ∑ z ∈ Z, ‖z‖⁻¹ := (Finset.mul_sum ..).symm
      _ ≤ x * Real.exp E * (B * Real.log x ^ 2) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring
  calc
    |ψ - x| = ‖(ψ : ℂ) - (x : ℂ) + S - S‖ := by
      rw [add_sub_cancel_right, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖(ψ : ℂ) - (x : ℂ) + S‖ + ‖S‖ := norm_sub_le _ _
    _ ≤ _ := by rw [add_comm]; exact add_le_add hS herr
