import OMAStatements.S_mo_263479
import Mathlib

-- Problem: mo-263479
-- Upstream: https://mathoverflow.net/questions/263479
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_263479.main := by
  constructor
  · intro lam c S s t Λ hlam hst hΛ
    have splitPow (x : ℝ) (hx : 0 ≤ x) :
        (1 + x) ^ t = (1 + x) ^ (t - s) * (1 + x) ^ s := by
      rw [← Real.rpow_add (by positivity : 0 < 1 + x), sub_add_cancel]
    constructor
    · rw [Finset.mul_sum]
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (fun k => lam k ≤ Λ) S) ?_)
      · apply Finset.sum_le_sum
        intro k hk
        have h := hlam k
        rw [splitPow _ h, mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by positivity)
            (add_le_add_right (Finset.mem_filter.mp hk).2 _) (sub_nonneg.mpr hst))
          (by positivity)
      · intro k _ _
        have := hlam k
        positivity
    · intro k₀ hk he
      simp only [Finset.sum_ite_eq', ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0),
        mul_ite, mul_one, mul_zero, Finset.mem_filter, hk, he, le_refl, and_self, if_true]
      exact splitPow Λ hΛ
  · intro d p s n hd hp hs hn t
    have hn0 : 0 ≤ n := by linarith
    have ht : 0 ≤ t - s := sub_nonneg.mpr (hs.trans
      (mul_nonneg hd (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hp))))
    rw [← Real.rpow_mul (by positivity : 0 ≤ 1 + n ^ 2), ← div_eq_mul_one_div]
    calc
      _ ≤ (2 * n ^ 2) ^ ((t - s) / 2) :=
        Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg n),
          ← Real.rpow_natCast_mul hn0]
        norm_num
        rw [show 2 * ((t - s) / 2) = t - s by ring]
        exact Or.inl (by simp [t])
