import OMAStatements.S_mo_413518
import Mathlib

-- Problem: mo-413518
-- Upstream: https://mathoverflow.net/questions/413518
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open scoped InnerProductSpace
open OMA.S_mo_413518

theorem OMA.solution : type_of% @OMA.S_mo_413518.main := by
  intro H _ _ e he τ C hb ht n m
  let E := fun i j => rankOne (e i) (e j)
  have app (i j : ℕ) (x : H) : E i j x = ⟪e j, x⟫_ℂ • e i := rfl
  have prod (i j k l : ℕ) : E i j * E k l = if j = k then E i l else 0 := by
    ext x
    change E i j (E k l x) = _
    rw [app, app, inner_smul_right, orthonormal_iff_ite.mp he]
    split <;> simp only [app, mul_one, mul_zero, zero_smul, zero_apply]
  change τ (E n m) = 0
  by_cases h : m = n
  · subst m
    have diag (i : ℕ) : τ (E i i) = τ (E n n) := by
      simpa only [prod, if_true] using ht (E i n) (E n i)
    by_contra hn
    have hp := norm_pos_iff.mpr hn
    obtain ⟨N, hN⟩ := exists_nat_gt (|C| / ‖τ (E n n)‖)
    let P := ∑ i ∈ Finset.range N, E i i
    have contract : ‖P‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      rw [one_mul]
      have px : P x = ∑ i ∈ Finset.range N, ⟪e i, x⟫_ℂ • e i := by
        simp only [P, sum_apply, app]
      have eq : ⟪P x, P x⟫_ℂ = ⟪P x, x⟫_ℂ := by
        conv_lhs => lhs; rw [px]
        conv_rhs => lhs; rw [px]
        rw [sum_inner, sum_inner]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [inner_smul_left, inner_smul_left, px, he.inner_right_sum _ hi]
      have b := norm_inner_le_norm (𝕜 := ℂ) (P x) x
      rw [← eq, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at b
      nlinarith [norm_nonneg x]
    have bound := (hb P).trans (mul_le_mul (le_abs_self C) contract (norm_nonneg _) (abs_nonneg _))
    have val : τ P = (N : ℂ) * τ (E n n) := by
      simp [P, map_sum, diag]
    rw [val, norm_mul, Complex.norm_natCast, mul_one] at bound
    exact (not_lt_of_ge bound) ((div_lt_iff₀ hp).mp hN)
  · simpa only [prod, if_true, if_neg h, map_zero] using ht (E n n) (E n m)
