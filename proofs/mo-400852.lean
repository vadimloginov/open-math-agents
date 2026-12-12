import OMAStatements.S_mo_400852
import Mathlib

-- Problem: mo-400852
-- Upstream: https://mathoverflow.net/questions/400852
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_400852.main := by
  intro n k M K p h hK hp hh ε hε
  let S := fun z : Fin n → ℂ => ∑ i, ‖MvPolynomial.eval z (p i)‖
  have hc : Continuous S :=
    continuous_finsetSum _ fun i _ => (MvPolynomial.continuous_eval (p i)).norm
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  let δ := ε / (|C| + 1)
  have hd : 0 < δ := by unfold δ; positivity
  choose q _ hq using fun i => hh i δ hd
  refine ⟨∑ i, p i * q i, ?_, ?_⟩
  · intro z hz
    simp [map_sum, hp _ z hz]
  intro z hz
  have hs : S z < |C| + 1 :=
    lt_of_le_of_lt ((le_abs_self _).trans ((hC z hz).trans (le_abs_self C))) (lt_add_one _)
  rw [map_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ i, ‖MvPolynomial.eval z (p i)‖ * δ := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_mul, ← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left (hq i z hz).le (norm_nonneg _)
    _ = S z * δ := (Finset.sum_mul ..).symm
    _ < (|C| + 1) * δ := mul_lt_mul_of_pos_right hs hd
    _ = ε := mul_div_cancel₀ _ (by positivity)
