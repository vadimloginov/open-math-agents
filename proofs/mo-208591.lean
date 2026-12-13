import OMAStatements.S_mo_208591
import Mathlib

-- Problem: mo-208591
-- Upstream: https://mathoverflow.net/questions/208591
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory Set Real

theorem OMA.solution : type_of% @OMA.S_mo_208591.main := by
  intro s hs hs'
  have ha : 0 < 1 - s := by linarith
  have hg := Real.Gamma_pos_of_pos ha
  constructor
  · intro l hl
    have hb : 1 ≤ 1 + l := by linarith
    let F := fun t r : ℝ => t ^ (-s) * exp (-(r * t))
    have gamma (r : ℝ) (hr : 0 < r) :
        (∫ t in Ioi (0 : ℝ), F t r) = r ^ (s - 1) * Gamma (1 - s) := by
      have h := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr
      rw [show 1 - s - 1 = -s by ring, one_div, Real.inv_rpow hr.le,
        ← Real.rpow_neg hr.le, show -(1 - s) = s - 1 by ring] at h
      exact h
    have hi : IntegrableOn (fun t => F t 1) (Ioi 0) := by
      by_contra hn
      have hz := integral_undef hn
      rw [gamma 1 one_pos, Real.one_rpow, one_mul] at hz
      exact hg.ne' hz
    have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 1 (1 + l)) :=
      integrableOn_const measure_Ioc_lt_top.ne
    have hF : Integrable (Function.uncurry F)
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc 1 (1 + l)))) := by
      refine (hi.mul_prod hc).mono' (by unfold F Function.uncurry; fun_prop) ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with p hp
      have ht : 0 < p.1 := hp.1
      have hr : 1 < p.2 := hp.2.1
      change ‖F p.1 p.2‖ ≤ F p.1 1 * 1
      unfold F
      rw [Real.norm_of_nonneg (by positivity), mul_one]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_right hr.le ht.le))) (by positivity)
    have hinner (t : ℝ) (ht : 0 < t) :
        (∫ r in Ioc 1 (1 + l), F t r) =
          exp (-t) * (1 - exp (-t * l)) * t ^ (-1 - s) := by
      unfold F
      simp_rw [show ∀ r : ℝ, -(r * t) = -t * r from fun r => by ring]
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hb,
        intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr ht.ne'),
        integral_exp, smul_eq_mul, mul_add, mul_one, Real.exp_add,
        show -1 - s = -1 + -s by ring, Real.rpow_add ht, Real.rpow_neg_one]
      ring
    have hswap := integral_integral_swap (f := F) hF
    rw [setIntegral_congr_fun measurableSet_Ioi hinner] at hswap
    rw [hswap, setIntegral_congr_fun measurableSet_Ioc
      (show Set.EqOn (fun r => ∫ t in Ioi (0 : ℝ), F t r)
        (fun r => r ^ (s - 1) * Gamma (1 - s)) (Ioc 1 (1 + l)) from
        fun r hr => gamma r (lt_trans one_pos hr.1)),
      integral_mul_const, ← intervalIntegral.integral_of_le hb,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.one_rpow]
    field_simp
  · intro M E G h hE hG
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hs.le hg.le)
    apply integral_mono_ae hG hE
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (h t ht) M) (exp_pos _).le)
      (Real.rpow_nonneg ht'.le _)
