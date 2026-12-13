import OMAStatements.S_mo_108645
import Mathlib

-- Problem: mo-108645
-- Upstream: https://mathoverflow.net/questions/108645
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_108645

theorem OMA.solution : type_of% @OMA.S_mo_108645.main := by
  intro n hn A M
  let e := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  have he (v : Fin n → ℝ) : l2norm v = ‖e v‖ := by
    rw [EuclideanSpace.norm_eq]
    change l2norm v = Real.sqrt (∑ i, ‖v i‖ ^ 2)
    simp [l2norm, Real.norm_eq_abs]
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup'
    Finset.univ_nonempty (colNorm A)
  have hM : 0 ≤ M := by
    exact le_trans (show 0 ≤ colNorm A k from Real.sqrt_nonneg _) hk.ge
  constructor
  · intro x hx
    have hsum : A.mulVec x = ∑ j, x j • A.col j := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [he, hsum, map_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j, |x j| * M := by
        apply Finset.sum_le_sum
        intro j hj
        rw [map_smul, norm_smul, Real.norm_eq_abs, ← he]
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (colNorm A) hj) (abs_nonneg _)
      _ = l1norm x * M := by rw [l1norm, Finset.sum_mul]
      _ ≤ M := mul_le_of_le_one_left hM hx
  · refine ⟨Pi.single k 1, ?_, ?_⟩
    · simp [l1norm, Pi.single_apply, apply_ite abs]
    · rw [Matrix.mulVec_single_one]
      exact hk.symm
