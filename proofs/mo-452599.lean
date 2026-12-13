import OMAStatements.S_mo_452599
import Mathlib

-- Problem: mo-452599
-- Upstream: https://mathoverflow.net/questions/452599
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_452599.main := by
  intro n U V
  refine ⟨?_, Matrix.trace_conjTranspose U.val, ?_⟩
  · change Matrix.trace (V.val * U.val * star V.val) = _
    rw [Matrix.trace_mul_cycle, V.property.1, Matrix.one_mul]
  · rw [Matrix.trace]
    refine (norm_sum_le _ _).trans ?_
    suffices h : ∀ i : Fin n, ‖U.val i i‖ ≤ 1 by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
    intro i
    have hc := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i)
      (Matrix.UnitaryGroup.star_mul_self U)
    simp only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Matrix.one_apply_eq] at hc
    have hs : ∑ j, ‖U.val j i‖ ^ 2 = (1 : ℝ) := by
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_sum, Complex.ofReal_one, Complex.normSq_eq_norm_sq] using hc
    have hb : ‖U.val i i‖ ^ 2 ≤ 1 :=
      (Finset.single_le_sum (f := fun j => ‖U.val j i‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hs.le
    nlinarith
