import OMAStatements.S_mo_392803
import Mathlib

-- Problem: mo-392803
-- Upstream: https://mathoverflow.net/questions/392803
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_392803.main := by
  intro a b μ D p φ hm hd hp hf ha hb hda hdb
  have parts (u v : ℝ → ℝ) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
      (ua : u a = 0) (ub : u b = 0) :
      (∫ x in a..b, deriv u x * v x) = -(∫ x in a..b, u x * deriv v x) := by
    have h := intervalIntegral.integral_deriv_mul_eq_sub (a := a) (b := b)
      (fun x _ => (hu.differentiable one_ne_zero x).hasDerivAt)
      (fun x _ => (hv.differentiable one_ne_zero x).hasDerivAt)
      (hu.continuous_deriv_one.intervalIntegrable a b)
      (hv.continuous_deriv_one.intervalIntegrable a b)
    erw [intervalIntegral.integral_add
      ((hu.continuous_deriv_one.mul hv.continuous).intervalIntegrable a b)
      ((hu.continuous.mul hv.continuous_deriv_one).intervalIntegrable a b),
      ua, ub, zero_mul, zero_mul, sub_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  let m := fun x => μ x * p x
  let d := fun x => D x * p x
  have cm : ContDiff ℝ 1 m := (hm.mul hp).of_le (by norm_num)
  have cd : ContDiff ℝ 2 d := hd.mul hp
  have cd' : ContDiff ℝ 1 (deriv d) := cd.deriv'
  have cf : ContDiff ℝ 1 φ := hf.of_le (by norm_num)
  have cf' : ContDiff ℝ 1 (deriv φ) := hf.deriv'
  have i := (hf.continuous.mul cm.continuous_deriv_one).intervalIntegrable (μ := MeasureTheory.volume) a b
  have j := (hf.continuous.mul cd'.continuous_deriv_one).intervalIntegrable (μ := MeasureTheory.volume) a b
  have adj : (∫ x in a..b, (μ x * deriv φ x + D x * deriv (deriv φ) x) * p x) =
      ∫ x in a..b, φ x * (-deriv m x + deriv (deriv d) x) := by
    calc
      _ = ∫ x in a..b, deriv φ x * m x + deriv (deriv φ) x * d x := by
        apply intervalIntegral.integral_congr
        intro x _
        unfold m d
        ring
      _ = _ := by
        erw [intervalIntegral.integral_add
          ((cf'.continuous.mul cm.continuous).intervalIntegrable a b)
          ((cf'.continuous_deriv_one.mul cd.continuous).intervalIntegrable a b),
          parts φ m cf cm ha hb, parts (deriv φ) d cf' (cd.of_le (by norm_num)) hda hdb,
          parts φ (deriv d) cf cd' ha hb, neg_neg]
        simp only [mul_add, mul_neg]
        erw [intervalIntegral.integral_add i.neg j, intervalIntegral.integral_neg]
        rfl
  refine ⟨adj, ?_⟩
  intro t ht he
  change (∫ x in a..b, φ x * (t x + deriv m x - deriv (deriv d) x)) = 0
  have e := he.trans adj
  simp only [mul_add, mul_neg] at e
  erw [intervalIntegral.integral_add i.neg j, intervalIntegral.integral_neg] at e
  have k := (hf.continuous.mul ht).intervalIntegrable (μ := MeasureTheory.volume) a b
  simp only [mul_sub, mul_add]
  erw [intervalIntegral.integral_sub (k.add i) j, intervalIntegral.integral_add k i, e]
  ring
