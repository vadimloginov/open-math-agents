import OMAStatements.S_mo_426628
import Mathlib
-- ID: mo-426628
-- UTC: 2026-12-25T22:17:23Z
-- SHA: a8f1671ec2cbbed0a5564720bd011c1e57a89257
-- Model: GPT-6
open OMA.S_mo_426628
open scoped Manifold ENNReal
open MeasureTheory Metric
-- It remains to derive the uniform disk derivative estimate from Brody hyperbolicity.
theorem OMA.partial_1
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) 1 X]
    (m : Met E X) (c : ℝ) (f : ℂ → X)
    (h : ∀ z ∈ ball (0 : ℂ) 1, speed m f z ≤ c / (1 - ‖z‖ ^ 2)) :
        (∀ D : Set ℂ, MeasurableSet D → D ⊆ ball 0 1 → area m f D ≤ ENNReal.ofReal (c ^ 2 / 4) * hypArea D) ∧
        (∀ (D : Set ℂ) (g : ℕ), MeasurableSet D → D ⊆ ball 0 1 →
          hypArea D = ENNReal.ofReal (4 * Real.pi * (g - 1)) →
          area m f D ≤ ENNReal.ofReal (Real.pi * c ^ 2 * (g - 1))) := by
  have bound (D : Set ℂ) (hd : MeasurableSet D) (hs : D ⊆ ball 0 1) :
      area m f D ≤ ENNReal.ofReal (c ^ 2 / 4) * hypArea D := by
    unfold area hypArea
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' hd
    intro z hz
    have hn : 0 ≤ speed m f z := by
      unfold speed
      generalize mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f z (1 : ℂ) = v
      by_cases hv : v = 0
      · subst v
        have hh := m.smul (f z) 0 0
        simp at hh
        exact le_of_eq hh.symm
      exact (m.pos _ _ hv).le
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (c / (1 - ‖z‖ ^ 2)) ^ 2 := pow_le_pow_left₀ hn (h z (hs hz)) 2
      _ = _ := by rw [div_pow]; ring
  refine ⟨bound, ?_⟩
  intro D g hd hs he
  apply (bound D hd hs).trans
  rw [he, ← ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

-- Thus only the estimate at the origin still requires Brody reparametrization.
theorem OMA.partial_2
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) 1 X]
    (m : Met E X) (b : ℝ) (hb : 0 < b)
    (h : ∀ F : ℂ → X, MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E) F (ball 0 1) → speed m F 0 ≤ b)
    (f : ℂ → X) (hf : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f (ball 0 1))
    (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : speed m f z ≤ 2*b / (1 - ‖z‖^2) := by
  simp only [mem_ball, dist_zero_right] at hz
  let r := 1 - ‖z‖
  have hr : 0 < r := sub_pos.mpr hz
  let u := fun w : ℂ => z + (r : ℂ)*w
  have du : Differentiable ℂ u := by unfold u; fun_prop
  have hu : Set.MapsTo u (ball 0 1) (ball 0 1) := by
    intro w hw
    simp only [mem_ball, dist_zero_right] at hw ⊢
    apply (norm_add_le _ _).trans_lt
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    nlinarith [mul_lt_mul_of_pos_left hw hr, show r = 1 - ‖z‖ from rfl]
  have H := h _ (hf.comp du.mdifferentiable.mdifferentiableOn hu)
  have D : HasDerivAt u (r : ℂ) 0 := by
    simpa only [mul_one] using (((hasDerivAt_id' (0 : ℂ)).const_mul (r : ℂ)).const_add z)
  have d := hasMFDerivAt_iff_hasFDerivAt.mpr D.hasFDerivAt
  have hu0 : u 0 = z := by simp [u]
  have H' : r * speed m f z ≤ b := by
    unfold speed at H ⊢
    rw [mfderiv_comp _ (hf.mdifferentiableAt (isOpen_ball.mem_nhds (hu (mem_ball_self one_pos)))) (du.mdifferentiable 0), d.mfderiv] at H
    have aux (x : ℂ) : m.len ⟨f x, mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f x ((1 : ℂ) • (r : ℂ))⟩ = r * speed m f x := by
      rw [one_smul]
      have eq : (r : ℂ) = (r : ℂ) • (1 : ℂ) := (mul_one _).symm
      nth_rw 1 [eq]
      erw [map_smul, m.smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      rfl
    exact (show r * speed m f z ≤ b by rw [← hu0, ← aux]; exact H)
  apply (le_div_iff₀ (by nlinarith [norm_nonneg z] : 0 < 1 - ‖z‖^2)).mpr
  calc
    _ = r * speed m f z * (1 + ‖z‖) := by unfold r; ring
    _ ≤ b * (1 + ‖z‖) := mul_le_mul_of_nonneg_right H' (by positivity)
    _ ≤ _ := by nlinarith
