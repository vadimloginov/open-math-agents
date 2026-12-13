import OMAStatements.S_mo_80631
import Mathlib

-- Problem: mo-80631
-- Upstream: https://mathoverflow.net/questions/80631
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_80631.main := by
  intro u v w l hu hv _ h0 h1 hn he
  let p := fun x : ℝ => Real.exp (-x ^ 2 / 2)
  have cp : ContinuousOn p (Set.Icc 0 1) := by unfold p; fun_prop
  have cu := HasDerivAt.continuousOn hu
  have cv := HasDerivAt.continuousOn hv
  have ca : ContinuousOn (fun x => p x * v x ^ 2) (Set.Icc 0 1) := cp.mul (cv.pow 2)
  have cb : ContinuousOn (fun x => p x * u x ^ 2) (Set.Icc 0 1) := cp.mul (cu.pow 2)
  have ia := ca.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one
  have ib := cb.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => p t * v t * u t)
        (p x * v x ^ 2 - l * (p x * u x ^ 2)) x := by
    rw [Set.uIcc_of_le zero_le_one]
    intro x hx
    have dp : HasDerivAt p (p x * (-x)) x := by
      convert (((hasDerivAt_id' x).pow 2).neg.div_const 2).exp using 1 <;> try rfl
      simp only [p, Pi.neg_apply, Pi.pow_apply]
      ring
    convert (dp.mul (hv x hx)).mul (hu x hx) using 1 <;> try rfl
    simp only [Pi.mul_apply]
    rw [show w x = -l * u x + x * v x from sub_eq_iff_eq_add.mp (he x hx)]
    ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ia.sub (ib.const_mul l))
  rw [intervalIntegral.integral_sub ia (ib.const_mul l), intervalIntegral.integral_const_mul,
    h1, h0, mul_zero, mul_zero, sub_zero, sub_eq_zero] at eq
  refine ⟨eq, ?_⟩
  obtain ⟨x, hx, hne⟩ := hn
  have hpos : 0 < x := hx.1.lt_of_ne (by rintro rfl; exact hne h0)
  obtain ⟨c, hc, hcv⟩ := exists_hasDerivAt_eq_slope u v hpos
    (cu.mono (Set.Icc_subset_Icc_right hx.2))
    (fun t ht => hu t ⟨ht.1.le, ht.2.le.trans hx.2⟩)
  have hvc : v c ≠ 0 := by
    rw [hcv, h0, sub_zero, sub_zero]
    exact div_ne_zero hne hpos.ne'
  have ha := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one (continuousOn_const (c := (0 : ℝ))) ca
    (fun t _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    ⟨c, ⟨hc.1.le, hc.2.le.trans hx.2⟩, mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hvc)⟩
  rw [intervalIntegral.integral_zero, eq] at ha
  by_contra! hl
  exact ha.not_ge (mul_nonpos_of_nonpos_of_nonneg hl
    (intervalIntegral.integral_nonneg zero_le_one
      (fun t _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))))
