import OMAStatements.S_mo_503829
import Mathlib

-- Problem: mo-503829
-- Upstream: https://mathoverflow.net/questions/503829
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Filter OMA.S_mo_503829

theorem OMA.solution : type_of% @OMA.S_mo_503829.main := by
  constructor
  · intro M _ γ h
    have lower (x : M) (t : ℝ) (ht : 0 ≤ t) :
        -dist x (γ 0) ≤ dist x (γ t) - t := by
      have a := dist_triangle (γ 0) x (γ t)
      rw [h 0 t le_rfl ht, sub_zero, abs_of_nonneg ht, dist_comm (γ 0) x] at a
      linarith
    have lim (x : M) : Tendsto (fun t : ℝ => dist x (γ t) - t) atTop
        (nhds (busemann γ x)) := by
      unfold busemann
      have hb : BddBelow (Set.range (fun t : Set.Ici (0 : ℝ) => dist x (γ t) - t)) := by
        refine ⟨-dist x (γ 0), ?_⟩
        rintro _ ⟨t, rfl⟩
        exact lower x t t.property
      apply tendsto_order.mpr
      constructor
      · intro a ha
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact ha.trans_le (ciInf_le hb ⟨t, ht⟩)
      · intro a ha
        obtain ⟨s, hs⟩ := exists_lt_of_ciInf_lt ha
        filter_upwards [eventually_ge_atTop (s : ℝ)] with t ht
        have d := dist_triangle x (γ s) (γ t)
        rw [h s t s.property (le_trans s.property ht), abs_of_nonneg (sub_nonneg.mpr ht)] at d
        linarith
    refine ⟨lim, ?_, ?_⟩
    · intro x y
      apply le_of_tendsto ((lim x).sub (lim y)).abs
      filter_upwards with t
      simp only [sub_sub_sub_cancel_right]
      exact abs_dist_sub_le x y (γ t)
    · intro x
      apply tendsto_atTop.2
      intro b
      filter_upwards [eventually_ge_atTop (b + dist x (γ 0)), eventually_ge_atTop (0 : ℝ)]
        with t ht ht'
      linarith [lower x t ht']
  · intro n K hK c
    have hc : 0 < c := Real.sqrt_pos.2 (neg_pos.mpr hK)
    have he : Tendsto (fun r : ℝ => Real.exp (-(c * r))) atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
    have hr : Tendsto (fun r : ℝ => Real.cosh (c * r) / Real.sinh (c * r))
        atTop (nhds 1) := by
      have hs := he.mul he
      have hd := (hs.const_add 1).div (hs.const_sub 1) (by norm_num)
      norm_num at hd
      apply hd.congr
      intro r
      rw [Pi.div_apply]
      rw [Real.cosh_eq, Real.sinh_eq, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
      conv_rhs => rw [← mul_div_mul_left _ _ (Real.exp_ne_zero (-(c * r)))]
      simp only [mul_add, mul_sub, Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _)]
    have hb := hr.const_mul (((n - 1 : ℕ) : ℝ) * c)
    rw [mul_one] at hb
    refine ⟨hb, tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    intro I r L C hI hR hle
    exact le_of_tendsto_of_tendsto hI ((hb.comp hR).mul_const C) hle
