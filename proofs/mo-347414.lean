import OMAStatements.S_mo_347414
import Mathlib

-- Problem: mo-347414
-- Upstream: https://mathoverflow.net/questions/347414
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_347414
open OMA.S_mo_347414

lemma curvature (n : ℕ) (x : ℝ) :
    conformalGaussCurvature n x =
      Real.exp (-2 * conformalLogFactor n x) * ((n : ℝ) + 1)^3 *
        Real.sin (((n : ℝ) + 1)^2 * x) := by
  let a : ℝ := n + 1
  have ha : 0 < a := by unfold a; positivity
  have h (t : ℝ) : HasDerivAt (fun z => a^2 * z) (a^2) t := by
    simpa using (hasDerivAt_id' t).const_mul (a^2)
  have h₁ : deriv (conformalLogFactor n) =
      fun t => 1 / a * (Real.cos (a^2 * t) * a^2) := by
    funext t
    exact ((h t).sin.const_mul (1 / a)).deriv
  unfold conformalGaussCurvature
  rw [h₁, (((h x).cos.mul_const (a^2)).const_mul (1 / a)).deriv]
  change _ = _ * a^3 * Real.sin (a^2 * x)
  field_simp

lemma bound (n : ℕ) (x : ℝ) :
    |2 * conformalLogFactor n x| ≤ 2 / ((n : ℝ) + 1) := by
  unfold conformalLogFactor
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by positivity : 0 < 1 / ((n : ℝ) + 1))]
  calc
    _ ≤ 2 * (1 / ((n : ℝ) + 1) * 1) := by
      gcongr
      exact Real.abs_sin_le_one _
    _ = _ := by ring

end OMA.Aux_mo_347414

open OMA.S_mo_347414 OMA.Aux_mo_347414

theorem OMA.solution : type_of% @OMA.S_mo_347414.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X d ds D ε _ hd hD hs hε δ hδ
    have ht := (hε.abs.mul_const D)
    simp only [abs_zero, zero_mul] at ht
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds hδ))
    refine ⟨N, fun n hn x y => ?_⟩
    have h := (mul_le_mul_of_nonneg_right (le_abs_self (ε n)) (hd x y)).trans
      (mul_le_mul_of_nonneg_left (hD x y) (abs_nonneg _))
    have key : ε n * d x y < δ := h.trans_lt (hN n hn)
    obtain ⟨l, r⟩ := hs n x y
    rw [abs_lt]
    constructor <;> linarith
  · intro δ hδ
    obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.mp
      (Real.continuous_exp.continuousAt (x := 0)) δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / r)
    refine ⟨N, fun n hn x => ?_⟩
    simp only [Real.dist_eq, sub_zero, Real.exp_zero] at h
    apply h
    apply (bound n x).trans_lt
    rw [div_lt_iff₀ (by positivity)]
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have k := (div_lt_iff₀ hr).mp (hN.trans_le hn')
    linarith
  · intro M
    obtain ⟨N, hN⟩ := exists_nat_gt (M / Real.exp (-2))
    refine ⟨N, fun n hn => ?_⟩
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have ha : 1 ≤ (n : ℝ) + 1 := by simp
    have big (x : ℝ) :
        M < Real.exp (-2 * conformalLogFactor n x) * ((n : ℝ) + 1)^3 := by
      have b := (le_abs_self _).trans (bound n x)
      have c : 2 / ((n : ℝ) + 1) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      calc
        M < (n : ℝ) * Real.exp (-2) :=
          (div_lt_iff₀ (Real.exp_pos _)).mp (hN.trans_le hn')
        _ = Real.exp (-2) * n := mul_comm _ _
        _ ≤ _ := by
          apply mul_le_mul _ _ (by positivity) (Real.exp_pos _).le
          · apply Real.exp_le_exp.mpr
            linarith
          · exact (show (n : ℝ) ≤ n + 1 by linarith).trans (le_self_pow₀ ha (by decide))
    have nz : ((n : ℝ) + 1)^2 ≠ 0 := by positivity
    constructor
    · refine ⟨(Real.pi / 2) / ((n : ℝ) + 1)^2, ?_⟩
      rw [curvature, mul_div_cancel₀ _ nz, Real.sin_pi_div_two, mul_one]
      exact big _
    · refine ⟨-(Real.pi / 2) / ((n : ℝ) + 1)^2, ?_⟩
      rw [curvature, mul_div_cancel₀ _ nz, Real.sin_neg, Real.sin_pi_div_two,
        mul_neg_one, neg_lt_neg_iff]
      exact big _
