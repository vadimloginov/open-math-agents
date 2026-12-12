import OMAStatements.S_mo_13562
import Mathlib

-- Problem: mo-13562
-- Upstream: https://mathoverflow.net/questions/13562
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_13562.main := by
  have geom (u : ℝ) (hu : 0 < u) :
      ∑' n : ℕ, Real.exp (-(((n + 1 : ℕ) : ℝ) * u)) =
        Real.exp (-u) / (1 - Real.exp (-u)) := by
    simp_rw [← mul_neg, Real.exp_nat_mul, pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)), div_eq_mul_inv]
  have gamma (c k : ℝ) (hc : 0 < c) (hk : 0 < k) :
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t) * t ^ (k - 1) =
        Real.Gamma k * c ^ (-k) := by
    simp_rw [neg_mul, mul_comm (Real.exp _) _]
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hk hc, one_div,
      Real.inv_rpow hc.le, Real.rpow_neg hc.le, mul_comm]
  refine ⟨?_, geom, gamma, ?_, ?_⟩
  · intro m A t n
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · intro a k ha hk
    have hk0 : 0 < k := by linarith
    let c (n : ℕ) := a * ((n + 1 : ℕ) : ℝ)
    have hc (n : ℕ) : 0 < c n := by unfold c; positivity
    let F (n : ℕ) (t : ℝ) := Real.exp (-c n * t) * t ^ (k - 1)
    have hi (n : ℕ) : IntegrableOn (F n) (Set.Ioi 0) := by
      simpa only [F, Real.rpow_one, mul_comm (Real.exp _) _] using
        integrableOn_rpow_mul_exp_neg_mul_rpow (s := k - 1) (by linarith)
          (show (0 : ℝ) < 1 by norm_num) (hc n)
    have hs : Summable fun n : ℕ => c n ^ (-k) := by
      have h := (summable_nat_add_iff 1).2
        (Real.summable_nat_rpow.mpr (show -k < -1 by linarith))
      exact (h.mul_left (a ^ (-k))).congr fun n =>
        (Real.mul_rpow ha.le (show 0 ≤ ((n + 1 : ℕ) : ℝ) by positivity)).symm
    have hn : Summable fun n => ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖ := by
      refine (hs.mul_left (Real.Gamma k)).congr fun n => ?_
      rw [← gamma _ _ (hc n) hk0]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht' : 0 < t := ht
      simp only [F, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F n t by unfold F; positivity)]
    have he := integral_tsum_of_summable_integral_norm (F := F)
      (μ := volume.restrict (Set.Ioi 0)) hi hn
    have hterm (n : ℕ) : ∫ t in Set.Ioi (0 : ℝ), F n t =
        Real.Gamma k * c n ^ (-k) := gamma _ _ (hc n) hk0
    simp_rw [hterm] at he
    rw [tsum_mul_left] at he
    rw [← inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos hk0).ne' (∑' n, c n ^ (-k))]
    congr 1
    refine he.trans ?_
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [neg_mul, ← geom (a * t) (mul_pos ha ht)]
    unfold F c
    rw [tsum_mul_right]
    congr 1
    apply tsum_congr
    intro n
    congr 1
    ring
  · intro m a k ha _
    have fac (j : Fin m) (n : ℕ) :
        (a j * ((n + 1 : ℕ) : ℝ)) ^ (-k) =
          a j ^ (-k) * ((n + 1 : ℕ) : ℝ) ^ (-k) :=
      Real.mul_rpow (ha j).le (by positivity)
    simp_rw [fac, tsum_mul_left]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
