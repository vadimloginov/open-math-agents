import OMAStatements.S_mo_195535
import Mathlib

-- Problem: mo-195535
-- Upstream: https://mathoverflow.net/questions/195535
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_195535

theorem OMA.solution : type_of% @OMA.S_mo_195535.main := by
  have mass (n : ℕ) :
      ∑ j ∈ Finset.range n, (blockEdge j - 1 / 2) = (n : ℝ) * blockEdge n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ, blockEdge.eq_2]
      field_simp
      ring
  have overhang (n : ℕ) :
      -blockEdge n = (1 / 2 : ℝ) * ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) := by
    induction n with
    | zero => simp [blockEdge]
    | succ n ih =>
      rw [blockEdge.eq_2, Finset.sum_range_succ, neg_sub, sub_eq_add_neg, ih, div_mul_eq_div_div]
      ring
  refine ⟨?_, overhang, ?_⟩
  · intro k
    rw [mass, Nat.cast_succ, mul_div_cancel_left₀ _ (by positivity)]
  · intro M
    obtain ⟨n, hn⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
      (Filter.eventually_gt_atTop (2 * M))).exists
    refine ⟨n, ?_⟩
    rw [overhang]
    change 2 * M < ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) at hn
    linarith
