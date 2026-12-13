import OMAStatements.S_mo_321041
import Mathlib

-- Problem: mo-321041
-- Upstream: https://mathoverflow.net/questions/321041
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory


theorem OMA.solution : type_of% @OMA.S_mo_321041.main := by
  intro a _ f hf h z hz
  change |z.im| < a at hz
  obtain ⟨b, hzb, hba⟩ := exists_between hz
  obtain ⟨c, hbc, hca⟩ := exists_between hba
  let F := fun (w : ℂ) (x : ℝ) => Complex.exp (-Complex.I * w * (x : ℂ)) * f x
  let D := fun (w : ℂ) (x : ℝ) =>
    Complex.exp (-Complex.I * w * (x : ℂ)) * (-Complex.I * (x : ℂ)) * f x
  have hm (w : ℂ) : AEStronglyMeasurable (F w) volume :=
    (show Continuous (fun x : ℝ => Complex.exp (-Complex.I * w * (x : ℂ))) by
      fun_prop).aestronglyMeasurable.mul hf
  have he (w : ℂ) (hw : |w.im| < b) (x : ℝ) :
      ‖Complex.exp (-Complex.I * w * (x : ℂ))‖ ≤ Real.exp (b * |x|) := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    simp [Complex.mul_re, Complex.mul_im]
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right hw.le (abs_nonneg x)))
  have hi : Integrable (F z) volume := by
    refine (h b hba).mono (hm z) (Filter.Eventually.of_forall fun x => ?_)
    simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (he z hzb x) (norm_nonneg _)
  have hs : {w : ℂ | |w.im| < b} ∈ nhds z :=
    (isOpen_lt Complex.continuous_im.abs continuous_const).mem_nhds hzb
  have hd : AEStronglyMeasurable (D z) volume :=
    (show Continuous (fun x : ℝ =>
      Complex.exp (-Complex.I * z * (x : ℂ)) * (-Complex.I * (x : ℂ))) by
        fun_prop).aestronglyMeasurable.mul hf
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) hs (Filter.Eventually.of_forall hm) hi hd ?_
    ((h c hca).norm.const_mul (c - b)⁻¹) ?_).2.differentiableAt.differentiableWithinAt
  · refine Filter.Eventually.of_forall fun x w hw => ?_
    have hp := sub_pos.mpr hbc
    have hx : |x| ≤ (c - b)⁻¹ * Real.exp ((c - b) * |x|) := by
      rw [le_inv_mul_iff₀ hp]
      linarith [Real.add_one_le_exp ((c - b) * |x|)]
    simp only [D, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc
      _ ≤ Real.exp (b * |x|) * ((c - b)⁻¹ * Real.exp ((c - b) * |x|)) :=
        mul_le_mul (he w hw x) hx (abs_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [mul_left_comm, ← Real.exp_add, show b * |x| + (c - b) * |x| = c * |x| by ring]
  · refine Filter.Eventually.of_forall fun x w _ => ?_
    simpa only [one_mul, mul_one, F, D] using
      ((((hasDerivAt_id' w).const_mul (-Complex.I)).mul_const (x : ℂ)).cexp.mul_const (f x))
