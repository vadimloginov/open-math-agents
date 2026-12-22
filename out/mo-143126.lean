import OMAStatements.S_mo_143126

-- ID: mo-143126
-- UTC: 2026-12-22T14:53:09Z
-- Source: 6e6719dd6acc227a6af168fe56dfe21cc2843789
-- Upstream: 9d3f57b180a17252f6e12b91fd08522cb12fa8dc
-- Model: GPT-6

open Filter OMA.S_mo_143126
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_143126.main := by
  intro α β σ L _
  let f := fun x => (numerator α β σ L x).re
  have hc : Continuous f := by
    have hp : ∀ x : ℝ, 0 < 1 + x ^ 2 * σ ^ 2 := by intro x; positivity
    unfold f numerator
    have hb : Continuous (fun x : ℝ => 1 + x ^ 2 * σ ^ 2) := by fun_prop
    have hr : Continuous (fun x : ℝ => Real.rpow (1 + x ^ 2 * σ ^ 2) L) :=
      hb.rpow_const (fun x => Or.inl (hp x).ne')
    apply Complex.continuous_re.comp
    apply Continuous.div
    · apply Complex.continuous_exp.comp
      exact Continuous.div (by fun_prop) (by fun_prop)
        (fun x => Complex.ofReal_ne_zero.mpr (hp x).ne')
    · exact Complex.continuous_ofReal.comp hr
    · exact fun x => Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (hp x) L).ne'
  let c := Real.exp α / 2
  have cp : 0 < c := by unfold c; positivity
  have h0 : c < f 0 := by
    simp [f, numerator, c, ← Complex.ofReal_exp]
    <;> linarith [Real.exp_pos α]
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
    (hc.continuousAt.eventually (lt_mem_nhds h0))
  let d := r / 2
  have hd : 0 < d := half_pos hr
  refine ⟨d, hd, ?_⟩
  simp only [integrand, Complex.div_ofReal_re]
  have ht : Tendsto (fun ε : ℝ => c * (Real.log d - Real.log ε)) (𝓝[>] 0) atTop := by
    apply Tendsto.const_mul_atTop cp
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_left _ _ (tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero)
  apply tendsto_atTop_mono' _ _ ht
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hd)] with ε he hed
  change 0 < ε at he
  change ε < d at hed
  have hx : ∀ x ∈ Set.uIcc ε d, x ≠ 0 := by
    rw [Set.uIcc_of_le hed.le]
    exact fun x hx => (he.trans_le hx.1).ne'
  rw [← Real.log_div hd.ne' he.ne', ← integral_one_div_of_pos he hd,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hed.le
  · exact (continuousOn_const.mul (continuousOn_const.div continuousOn_id hx)).intervalIntegrable
  · exact (hc.continuousOn.div continuousOn_id hx).intervalIntegrable
  intro x hx'
  have xp := he.trans_le hx'.1
  rw [← mul_div_assoc, mul_one]
  apply div_le_div_of_nonneg_right _ xp.le
  apply le_of_lt
  apply h
  rw [Real.dist_eq, sub_zero, abs_of_pos xp]
  exact hx'.2.trans_lt (half_lt_self hr)
