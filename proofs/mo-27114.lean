import OMAStatements.S_mo_27114
import Mathlib

-- Problem: mo-27114
-- Upstream: https://mathoverflow.net/questions/27114
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_27114.main := by
  intro y hy hs ω
  let c : ℂ := -Complex.I * (ω : ℂ)
  let e : ℝ → ℂ := fun x => Complex.exp (c * x)
  let d : ℝ → ℂ := fun x => e x * c
  have he : Continuous e := by unfold e; fun_prop
  have hd : Continuous d := he.mul continuous_const
  have de (x : ℝ) : HasDerivAt e (d x) x := by
    simpa [e, d] using ((hasDerivAt_id' x).ofReal_comp.const_mul c).cexp
  have step (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) (s : HasCompactSupport f) :
      (∫ x : ℝ, deriv f x * e x) = -((∫ x : ℝ, f x * e x) * c) := by
    have h := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := f) (v := e) (u' := deriv f) (v' := d)
      (fun x _ => (hf.differentiable one_ne_zero x).hasDerivAt)
      (fun x _ => de x)
      ((hf.continuous.mul hd).integrable_of_hasCompactSupport s.mul_right)
      ((hf.continuous_deriv_one.mul he).integrable_of_hasCompactSupport s.deriv.mul_right)
      ((hf.continuous.mul he).integrable_of_hasCompactSupport s.mul_right)
    simp only [d, ← mul_assoc, MeasureTheory.integral_mul_const] at h
    rw [h, neg_neg]
  change (∫ x : ℝ, deriv (deriv y) x * e x) = -((ω : ℂ) ^ 2) * ∫ x : ℝ, y x * e x
  have hdy : ContDiff ℝ 1 (deriv y) := hy.deriv'
  rw [step _ hdy hs.deriv, step _ (hy.of_le (by norm_num)) hs]
  have hc : c ^ 2 = -((ω : ℂ) ^ 2) := by
    simp [c, mul_pow, Complex.I_sq]
  rw [← hc]
  ring
