import OMAStatements.S_mo_119668
import Mathlib

-- Problem: mo-119668
-- Upstream: https://mathoverflow.net/questions/119668
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory
open scoped InnerProductSpace
open OMA.S_mo_119668 InnerProductGeometry

namespace OMA.Aux_mo_119668
variable {n : ℕ} {x : E n}

lemma nz (A : SPD n) (hx : x ≠ 0) : A.val x ≠ 0 := by
  intro h
  simpa [h] using A.property.2 x hx

lemma opnz (A : SPD n) (hx : x ≠ 0) : A.val ≠ 0 := by
  intro h
  exact nz A hx (by rw [h]; rfl)

lemma proj (a b : E n) (ha : ‖a‖ = 1) :
    ‖b - ⟪a,b⟫_ℝ • a‖ = ‖b‖ * |Real.sin (angle a b)| := by
  have hc := cos_angle_mul_norm_mul_norm a b
  rw [ha, one_mul] at hc
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm a b, norm_smul,
    Real.norm_eq_abs, ha, mul_one, sq_abs, mul_pow, sq_abs, ← hc]
  linear_combination -‖b‖ ^ 2 * Real.sin_sq_add_cos_sq (angle a b)

lemma angular (A : SPD n) (hx : x ≠ 0) (v : E n) :
    angularKernel A x v = kernel A x v := by
  have h := norm_ne_zero_iff.mpr (nz A hx)
  have hs (w : E n) : ‖scaledImage A x w‖ = ‖A.val w‖ / ‖A.val x‖ := by
    rw [scaledImage, norm_smul, norm_inv, norm_norm, div_eq_inv_mul]
  unfold kernel projectedImage
  rw [proj _ _ (by rw [hs, div_self h]), hs]
  unfold scaledImage
  rw [angle_smul_smul (inv_ne_zero h)]
  rfl

lemma ray (A : SPD n) (hx : x ≠ 0) (v : E n) :
    kernel (rayRepresentative A) x v = kernel A x v := by
  have h := norm_ne_zero_iff.mpr (opnz A hx)
  have hs (w : E n) : scaledImage (rayRepresentative A) x w = scaledImage A x w := by
    simp only [scaledImage, rayRepresentative, smul_apply,
      norm_smul, norm_inv, norm_norm, mul_inv_rev, inv_inv, smul_smul,
      mul_assoc, mul_inv_cancel₀ h, mul_one]
  simp only [kernel, projectedImage, hs]

lemma cont (hx : x ≠ 0) (v : E n) : Continuous (fun A : SPD n => kernel A x v) := by
  have hs (w : E n) : Continuous (fun A : SPD n => scaledImage A x w) := by
    unfold scaledImage
    exact (continuous_subtype_val.clm_apply continuous_const).norm.inv₀
      (fun A => norm_ne_zero_iff.mpr (nz A hx)) |>.smul
        (continuous_subtype_val.clm_apply continuous_const)
  exact ((hs v).sub (((hs x).inner (𝕜 := ℝ) (hs v)).smul (hs x))).norm

lemma pos (A : SPD n) (hx : x ≠ 0) (v : E n) (hv : ⟪x,v⟫_ℝ = 0) (hne : v ≠ 0) :
    0 < kernel A x v := by
  apply norm_pos_iff.mpr
  intro h
  let c := ⟪scaledImage A x x, scaledImage A x v⟫_ℝ
  have he : scaledImage A x v = c • scaledImage A x x := sub_eq_zero.mp h
  unfold scaledImage at he
  rw [smul_comm c] at he
  have hv' : v = c • x := by
    by_contra hn
    apply nz A (sub_ne_zero.mpr hn)
    rw [map_sub, map_smul, sub_eq_zero]
    exact smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.mpr (nz A hx))) he
  apply hne
  apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
  calc
    _ = ⟪c • x,v⟫_ℝ := congrArg (fun w => ⟪w,v⟫_ℝ) hv'
    _ = 0 := by rw [real_inner_smul_left, hv, mul_zero]

lemma bound (A : SPD n) (hx : x ≠ 0) (v : E n) :
    ‖kernel A x v‖ ≤ ratio A x * ‖v‖ := by
  rw [Real.norm_of_nonneg (show 0 ≤ kernel A x v from norm_nonneg _), ← angular A hx]
  unfold angularKernel ratio
  refine (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (A.val.le_opNorm v) (norm_nonneg _)

lemma add (A : SPD n) (x u v : E n) :
    kernel A x (u + v) ≤ kernel A x u + kernel A x v := by
  have he : projectedImage A x (u + v) = projectedImage A x u + projectedImage A x v := by
    simp only [projectedImage, scaledImage, map_add, smul_add, inner_add_right, add_smul]
    abel
  unfold kernel
  rw [he]
  exact norm_add_le _ _

lemma hom (A : SPD n) (x v : E n) (c : ℝ) :
    kernel A x (c • v) = |c| * kernel A x v := by
  have he : scaledImage A x (c • v) = c • scaledImage A x v := by
    rw [scaledImage, map_smul, smul_comm, scaledImage]
  unfold kernel projectedImage
  rw [he, real_inner_smul_right, mul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]

end OMA.Aux_mo_119668

open OMA.Aux_mo_119668

theorem OMA.solution : type_of% @OMA.S_mo_119668.main := by
  intro n p q _ _ hle hne hp hq x hx
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
  have hm : Measurable (@rayRepresentative n) := by
    unfold rayRepresentative
    exact Continuous.measurable (Continuous.subtype_mk
      ((continuous_subtype_val.norm.inv₀
        (fun A : SPD n => norm_ne_zero_iff.mpr (opnz A hx0))).smul continuous_subtype_val) _)
  let P := Measure.map rayRepresentative p
  let Q := Measure.map rayRepresentative q
  let μ := P - Q
  have he : μ + Q = P := Measure.sub_add_cancel_of_le hle
  have hn : μ ≠ 0 := by
    intro hz
    rw [hz, zero_add] at he
    exact hne he
  have hl : μ ≤ P := he ▸ (Measure.le_add_right (le_refl μ) : μ ≤ μ + Q)
  let f := fun (v : E n) (A : SPD n) => kernel A x v
  have hi (m : Measure (SPD n)) (hr : Integrable (fun A => ratio A x) m) (v : E n) :
      Integrable (f v) (Measure.map rayRepresentative m) := by
    rw [integrable_map_measure (cont hx0 v).aestronglyMeasurable hm.aemeasurable]
    apply (hr.mul_const ‖v‖).mono' ((cont hx0 v).measurable.comp hm).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun A => by
      change ‖kernel (rayRepresentative A) x v‖ ≤ _
      rw [ray A hx0]
      exact bound A hx0 v
  have i (v : E n) : Integrable (f v) μ := (hi p (hp x hx) v).mono_measure hl
  have eq (m : Measure (SPD n)) (v : E n) :
      (∫ A, angularKernel A x v ∂m) = ∫ A, f v A ∂Measure.map rayRepresentative m := by
    rw [integral_map hm.aemeasurable (show AEStronglyMeasurable (f v)
      (Measure.map rayRepresentative m) from (cont hx0 v).aestronglyMeasurable)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun A =>
      (angular A hx0 v).trans (ray A hx0 v).symm)
  have L (v : E n) : lagrangian p q x v = ∫ A, f v A ∂μ := by
    rw [lagrangian, eq p, eq q]
    change (∫ A, f v A ∂P) - (∫ A, f v A ∂Q) = _
    rw [← he, integral_add_measure (i v) (hi q (hq x hx) v), add_sub_cancel_right]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [L]
    simp [f, kernel, projectedImage, scaledImage]
  · intro v hv hv0
    rw [L, integral_pos_iff_support_of_nonneg (fun A => (pos A hx0 v hv hv0).le) (i v)]
    have hs : Function.support (f v) = Set.univ :=
      Set.eq_univ_of_forall fun A => (pos A hx0 v hv hv0).ne'
    rw [hs]
    exact Measure.measure_univ_pos.mpr hn
  · intro c v _
    rw [L, L, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun A => hom A x v c)
  · intro u v _ _
    rw [L, L, L, ← integral_add (i u) (i v)]
    exact integral_mono (i _) ((i u).add (i v)) fun A => OMA.Aux_mo_119668.add A x u v
