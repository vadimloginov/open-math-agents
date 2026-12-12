import OMAStatements.S_mo_507092
import Mathlib

-- Problem: mo-507092
-- Upstream: https://mathoverflow.net/questions/507092
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_507092.main := by
  intro H _ _ _ _ V hc hinf
  let : CompleteSpace V := hc.completeSpace_coe
  refine ⟨inferInstance, ?_⟩
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ V
  have : Countable w := by
    refine Pairwise.countable_of_isOpen_disjoint
      (s := fun i => Metric.ball (b i) (1 / 2)) ?_
      (fun _ => Metric.isOpen_ball) (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
    intro i j hij
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm]
    have h := norm_sub_sq_real (b i) (b j)
    rw [b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij] at h
    nlinarith [norm_nonneg (b i - b j)]
  have : Infinite w := by
    refine ⟨fun hf => hinf ?_⟩
    let := Fintype.ofFinite w
    exact FiniteDimensional.of_finite_basis b.toOrthonormalBasis.toBasis
      (Set.finite_coe_iff.mp hf)
  obtain ⟨e⟩ : Nonempty (ℕ ≃ w) := nonempty_equiv_of_countable
  refine ⟨(HilbertBasis.mk (b.orthonormal.comp e e.injective) ?_).repr⟩
  rw [e.surjective.range_comp, b.dense_span]
