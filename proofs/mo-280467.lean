import OMAStatements.S_mo_280467
import Mathlib

-- Problem: mo-280467
-- Upstream: https://mathoverflow.net/questions/280467
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_280467.main := by
  intro A _ a
  have h : (-1 : ℝ) ∉ spectrum ℝ (star a * a) := by
    intro hm
    exact (by norm_num : ¬ (0 : ℝ) ≤ -1) (spectrum_star_mul_self_nonneg _ hm)
  simpa only [map_neg, map_one, sub_eq_add_neg, ← neg_add, IsUnit.neg_iff] using
    spectrum.notMem_iff.mp h
