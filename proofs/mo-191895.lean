import OMAStatements.S_mo_191895
import Mathlib

-- Problem: mo-191895
-- Upstream: https://mathoverflow.net/questions/191895
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_191895.main := by
  intro E _ _ T n hT hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h1 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hp (j : ℕ) : ‖T ^ j‖ ≤ 1 := by
    induction j with
    | zero => rwa [pow_zero]
    | succ j ih =>
      rw [pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_one₀ ih (norm_nonneg _) hT)
  unfold OMA.S_mo_191895.cesaroAvg
  have hi : ‖(n : ℝ)⁻¹‖ = (n : ℝ)⁻¹ := Real.norm_of_nonneg (by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hs : ‖∑ j ∈ Finset.range n, T ^ j‖ ≤ (n : ℝ) := by
      apply (norm_sum_le _ _).trans
      simpa using Finset.sum_le_sum (s := Finset.range n) (fun j _ => hp j)
    rw [norm_smul, hi, inv_mul_le_iff₀ hn', mul_one]
    exact hs
  · rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => ((Commute.refl T).pow_right j).eq)
  · rw [mul_smul_comm, mul_geom_sum]
  · rw [mul_smul_comm, mul_geom_sum, norm_smul, hi, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      ((add_le_add (hp n) h1).trans (by norm_num))) (by positivity)
