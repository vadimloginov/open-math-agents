import OMAStatements.S_arxiv_2007_04501
import Mathlib

-- ID: arxiv-2007.04501
-- UTC: 2026-12-22T18:40:12Z
-- SHA: 54737cdbd3f1affb939b1a2f8322fca8c874c4ff
-- Model: GPT-6

open OMA.S_arxiv_2007_04501 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_04501.main := by
  intro χ hc _ hn _ _
  refine ⟨3, by norm_num, ?_⟩
  intro n x
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2))
  let F := fun y t : ℝ => χ t * Real.cos (y * t)
  let G := fun y t : ℝ => χ t * (-Real.sin (y * t) * (1 * t))
  have hχ := hc.continuous
  have hi : Integrable χ μ := hχ.integrableOn_Ioc
  have hf (y : ℝ) : Continuous (F y) := by unfold F; fun_prop
  have hg (y : ℝ) : Continuous (G y) := by unfold G; fun_prop
  have bound : ∀ᵐ t ∂μ, ∀ y ∈ (Set.univ : Set ℝ), ‖G y t‖ ≤ χ t := by
    filter_upwards [ae_restrict_mem (μ := volume)
      (measurableSet_Ioc (a := -(1 / 2 : ℝ)) (b := 1 / 2))] with t ht
    intro y _
    have ht' : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [G, Real.norm_eq_abs, abs_mul, abs_neg, one_mul, abs_of_nonneg (hn t)]
    exact mul_le_of_le_one_right (hn t)
      (mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) ht')
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (x₀ := x) (μ := μ) Filter.univ_mem
    (Filter.Eventually.of_forall fun y => (hf y).aestronglyMeasurable)
    ((hf x).integrableOn_Ioc) (hg x).aestronglyMeasurable bound hi
    (Filter.Eventually.of_forall fun t y _ =>
      (((hasDerivAt_id' y).mul_const t).cos.const_mul (χ t)))).2
  let k := (2 * Real.pi)⁻¹
  let D := k * ∫ t, G x t ∂μ
  have hd' : HasDerivAt (inverseCutoff χ) D x := hd.const_mul k
  have hk : 0 ≤ k := by unfold k; positivity
  have aux (f : ℝ → ℝ) (h : ∀ᵐ t ∂μ, ‖f t‖ ≤ χ t) :
      |k * ∫ t, f t ∂μ| ≤ inverseCutoff χ 0 := by
    rw [abs_mul, abs_of_nonneg hk]
    simp only [inverseCutoff, zero_mul, Real.cos_zero, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hi h) hk
  have hD : |D| ≤ inverseCutoff χ 0 :=
    aux _ (bound.mono fun t ht => ht x (Set.mem_univ _))
  have hF : |inverseCutoff χ x| ≤ inverseCutoff χ 0 := by
    apply aux (F x)
    apply Filter.Eventually.of_forall
    intro t
    unfold F; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn t)]
    exact mul_le_of_le_one_right (hn t) (Real.abs_cos_le_one _)
  have h0 := (abs_nonneg _).trans hF
  let a := Real.sqrt 2 ^ n
  let b := (a ^ 3)⁻¹
  let w := 17 / 12 * (2 : ℝ) ^ n
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hw : 0 ≤ w := by unfold w; positivity
  have hs := Real.abs_sin_le_one (w * x)
  have ht := Real.abs_cos_le_one (w * x)
  constructor
  · change |b * inverseCutoff χ x * Real.sin (w * x)| ≤ 3 * b * inverseCutoff χ 0
    rw [abs_mul, abs_mul, abs_of_nonneg hb]
    calc
      _ ≤ b * inverseCutoff χ 0 * 1 := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hb h0]
  · have hp : HasDerivAt (highProfile χ n)
        (b * D * Real.sin (w * x) + b * inverseCutoff χ x *
          (Real.cos (w * x) * (w * 1))) x :=
      (hd'.const_mul b).mul ((hasDerivAt_id' x).const_mul w).sin
    rw [hp.deriv]
    have ha2 : a ^ 2 = 2 ^ n := by
      unfold a
      rw [pow_right_comm, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hw' : 1 + w ≤ 3 * a ^ 2 := by
      rw [ha2]
      unfold w
      linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, mul_one, abs_of_nonneg hb, abs_of_nonneg hw]
    calc
      _ ≤ b * inverseCutoff χ 0 * 1 + b * inverseCutoff χ 0 * (1 * w) := by gcongr
      _ = b * inverseCutoff χ 0 * (1 + w) := by ring
      _ ≤ b * inverseCutoff χ 0 * (3 * a ^ 2) := by gcongr
      _ = 3 * a⁻¹ * inverseCutoff χ 0 := by
        unfold b
        field_simp
