import OMAStatements.S_mo_250756
import Mathlib

-- Problem: mo-250756
-- Upstream: https://mathoverflow.net/questions/250756
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_250756

theorem OMA.solution : type_of% @OMA.S_mo_250756.main := by
  intro n y
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    unfold lOneNorm lInfNorm
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j => |y j|) hi) (abs_nonneg _)
  · obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup'
      Finset.univ_nonempty (fun j => |y j|)
    refine ⟨fun i => if i = k then 1 else 0, ?_, ?_⟩
    · simp [lOneNorm, apply_ite abs]
    · simp [lInfNorm, hk, ite_mul]
  · intro x hx
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hx i)
  · let x : Fin (n + 1) → ℝ := fun i => if 0 ≤ y i then 1 else -1
    refine ⟨x, ?_, ?_⟩
    · intro i
      unfold x
      split <;> simp
    · have h (i) : x i * y i = |y i| := by
        unfold x
        split
        · rename_i hi
          rw [one_mul, abs_of_nonneg hi]
        · rename_i hi
          rw [neg_one_mul, abs_of_neg (lt_of_not_ge hi)]
      simp only [h, lOneNorm]
      exact abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)
