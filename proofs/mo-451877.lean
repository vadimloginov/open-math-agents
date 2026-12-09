import OMAStatements.S_mo_451877
import Mathlib

-- Problem: mo-451877
-- Upstream: https://mathoverflow.net/questions/451877
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux451877

open MeasureTheory OMA.S_mo_451877

variable {d : ℕ}


lemma hasGradientAt_log {f : (EuclideanSpace ℝ (Fin d)) → ℝ} {g : (EuclideanSpace ℝ (Fin d))} {x : (EuclideanSpace ℝ (Fin d))} (hf : HasGradientAt f g x)
    (hx : f x ≠ 0) : HasGradientAt (fun y => Real.log (f y)) ((f x)⁻¹ • g) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at *
  have e : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) ((f x)⁻¹ • g) = (f x)⁻¹ • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) g := by
    ext v; simp
  rw [e]; exact hf.log hx

/-- the vector `g x0 y = -(σ²)⁻¹ • (y - m • x0)` -/
noncomputable def gv (m σ : ℝ) (x0 y : (EuclideanSpace ℝ (Fin d))) : (EuclideanSpace ℝ (Fin d)) := (-(σ ^ 2)⁻¹) • (y - m • x0)

lemma kernel_pos (m σ : ℝ) (hσ : 0 < σ) (x0 y : (EuclideanSpace ℝ (Fin d))) : 0 < kernel d m σ x0 y := by
  unfold kernel
  have : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  positivity

lemma hasGradientAt_kernel (m σ : ℝ) (hσ : 0 < σ) (x0 y : (EuclideanSpace ℝ (Fin d))) :
    HasGradientAt (kernel d m σ x0) (kernel d m σ x0 y • gv m σ x0 y) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun y : (EuclideanSpace ℝ (Fin d)) => y - m • x0) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y :=
    (hasFDerivAt_id y).sub_const _
  have h2 := ((h1.norm_sq.const_mul (-1 / (2 * σ ^ 2))).exp).const_mul
    ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2))
  have hfun : kernel d m σ x0 = fun y => (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
      Real.exp (-1 / (2 * σ ^ 2) * ‖y - m • x0‖ ^ 2) := by
    ext z; simp only [kernel]; congr 2; ring
  rw [hfun]
  refine h2.congr_fderiv ?_
  ext v
  simp only [gv, InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
  simp [inner_smul_left, inner_sub_left]
  field_simp

lemma kernel_le (m σ : ℝ) (hσ : 0 < σ) (x0 y : (EuclideanSpace ℝ (Fin d))) :
    kernel d m σ x0 y ≤ (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) := by
  unfold kernel
  have : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  have hc : 0 < (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) := by positivity
  have : Real.exp (-‖y - m • x0‖ ^ 2 / (2 * σ ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    apply div_nonpos_of_nonpos_of_nonneg
    · nlinarith [sq_nonneg ‖y - m • x0‖]
    · positivity
  nlinarith

lemma t_exp_le (σ t : ℝ) (hσ : 0 < σ) (_ht : 0 ≤ t) :
    t * Real.exp (-t ^ 2 / (2 * σ ^ 2)) ≤ σ := by
  have h1 : σ * (1 + t ^ 2 / (2 * σ ^ 2)) - t = (σ ^ 2 + (t - σ) ^ 2) / (2 * σ) := by
    field_simp; ring
  have h1' : 0 ≤ (σ ^ 2 + (t - σ) ^ 2) / (2 * σ) := by positivity
  have h2 := Real.add_one_le_exp (t ^ 2 / (2 * σ ^ 2))
  have h3 : t ≤ σ * Real.exp (t ^ 2 / (2 * σ ^ 2)) := by
    nlinarith
  have h4 : Real.exp (-t ^ 2 / (2 * σ ^ 2)) * Real.exp (t ^ 2 / (2 * σ ^ 2)) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have h5 := Real.exp_pos (-t ^ 2 / (2 * σ ^ 2))
  nlinarith

lemma norm_G_le (m σ : ℝ) (hσ : 0 < σ) (x0 y : (EuclideanSpace ℝ (Fin d))) :
    ‖kernel d m σ x0 y • gv m σ x0 y‖ ≤ (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) / σ := by
  have : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  have hc : 0 < (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) := by positivity
  have key := t_exp_le σ ‖y - m • x0‖ hσ (norm_nonneg _)
  rw [norm_smul, gv, norm_smul, Real.norm_of_nonneg (kernel_pos m σ hσ x0 y).le]
  unfold kernel
  rw [norm_neg, Real.norm_of_nonneg (by positivity)]
  rw [le_div_iff₀ hσ]
  have e : (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖y - m • x0‖ ^ 2 / (2 * σ ^ 2)) *
      ((σ ^ 2)⁻¹ * ‖y - m • x0‖) * σ =
      (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * (‖y - m • x0‖ *
        Real.exp (-‖y - m • x0‖ ^ 2 / (2 * σ ^ 2))) / σ := by
    field_simp
  rw [e, div_le_iff₀ hσ]
  have : (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * (‖y - m • x0‖ *
        Real.exp (-‖y - m • x0‖ ^ 2 / (2 * σ ^ 2))) ≤ (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * σ :=
    mul_le_mul_of_nonneg_left key hc.le
  nlinarith

lemma continuous_kernel (m σ : ℝ) (y : (EuclideanSpace ℝ (Fin d))) : Continuous (fun x0 => kernel d m σ x0 y) := by
  unfold kernel; fun_prop

lemma continuous_G (m σ : ℝ) (y : (EuclideanSpace ℝ (Fin d))) :
    Continuous (fun x0 => kernel d m σ x0 y • gv m σ x0 y) := by
  unfold gv; exact (continuous_kernel m σ y).smul (by fun_prop)


lemma integrable_kernel (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] (m σ : ℝ) (hσ : 0 < σ) (y : (EuclideanSpace ℝ (Fin d))) :
    Integrable (fun x0 => kernel d m σ x0 y) μ :=
  (integrable_const ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2))).mono'
    (continuous_kernel m σ y).aestronglyMeasurable
    (ae_of_all _ fun x0 => by
      rw [Real.norm_of_nonneg (kernel_pos m σ hσ x0 y).le]; exact kernel_le m σ hσ x0 y)

lemma hasGradientAt_marginal (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] (m σ : ℝ) (hσ : 0 < σ)
    (x : (EuclideanSpace ℝ (Fin d))) :
    HasGradientAt (marginal d μ m σ) (∫ x0, kernel d m σ x0 x • gv m σ x0 x ∂μ) x := by
  set c := (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2)
  have hGint : Integrable (fun x0 => kernel d m σ x0 x • gv m σ x0 x) μ :=
    (integrable_const (c / σ)).mono' (continuous_G m σ x).aestronglyMeasurable
      (ae_of_all _ fun x0 => norm_G_le m σ hσ x0 x)
  have hcont : Continuous (fun x0 =>
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (kernel d m σ x0 x • gv m σ x0 x)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous.comp (continuous_G m σ x)
  have hFint : Integrable (fun x0 =>
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (kernel d m σ x0 x • gv m σ x0 x)) μ :=
    (integrable_const (c / σ)).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun x0 => by
        rw [LinearIsometryEquiv.norm_map]; exact norm_G_le m σ hσ x0 x)
  have hD := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
    (F := fun y x0 => kernel d m σ x0 y)
    (F' := fun y x0 => InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (kernel d m σ x0 y • gv m σ x0 y))
    (x₀ := x) (bound := fun _ => c / σ) Filter.univ_mem
    (Filter.Eventually.of_forall fun y => (continuous_kernel m σ y).aestronglyMeasurable)
    (integrable_kernel μ m σ hσ x) hcont.aestronglyMeasurable
    (ae_of_all _ fun x0 y _ => by
      rw [LinearIsometryEquiv.norm_map]; exact norm_G_le m σ hσ x0 y)
    (integrable_const _)
    (ae_of_all _ fun x0 y _ => (hasGradientAt_kernel m σ hσ x0 y).hasFDerivAt)
  rw [hasGradientAt_iff_hasFDerivAt]
  have e : ∫ x0, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (kernel d m σ x0 x • gv m σ x0 x) ∂μ =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (∫ x0, kernel d m σ x0 x • gv m σ x0 x ∂μ) := by
    ext v
    rw [ContinuousLinearMap.integral_apply hFint]
    simp only [InnerProductSpace.toDual_apply_apply]
    rw [real_inner_comm, ← integral_inner hGint v]
    congr 1; ext x0; exact real_inner_comm _ _
  rw [← e]
  exact hD

theorem solution_aux : type_of% @OMA.S_mo_451877.main := by
  intro d μ _ m σ hσ x
  have hM : 0 < marginal d μ m σ x := by
    unfold marginal
    rw [integral_pos_iff_support_of_nonneg (fun x0 => (kernel_pos m σ hσ x0 x).le)
      (integrable_kernel μ m σ hσ x)]
    have : Function.support (fun x0 => kernel d m σ x0 x) = Set.univ :=
      Set.eq_univ_of_forall fun x0 => (kernel_pos m σ hσ x0 x).ne'
    rw [this, measure_univ]; exact one_pos
  refine ⟨hM, ?_⟩
  rw [(hasGradientAt_log (hasGradientAt_marginal μ m σ hσ x) hM.ne').gradient]
  have hg : ∀ x0, gradient (fun y => Real.log (kernel d m σ x0 y)) x = gv m σ x0 x := by
    intro x0
    have := hasGradientAt_log (hasGradientAt_kernel m σ hσ x0 x) (kernel_pos m σ hσ x0 x).ne'
    rw [smul_smul, inv_mul_cancel₀ (kernel_pos m σ hσ x0 x).ne', one_smul] at this
    exact this.gradient
  simp_rw [hg]
  rw [← integral_smul]
  congr 1; ext x0; rw [smul_smul, div_eq_inv_mul]

end OMA.Aux451877

theorem OMA.solution : type_of% @OMA.S_mo_451877.main := OMA.Aux451877.solution_aux
