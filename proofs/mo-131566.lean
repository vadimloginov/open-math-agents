import OMAStatements.S_mo_131566
import Mathlib

-- Problem: mo-131566
-- Upstream: https://mathoverflow.net/questions/131566
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open MeasureTheory
open scoped Topology

namespace OMA.Aux_mo_131566

lemma moments {X : Type} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (c a : ℝ) (hc : 0 < c)
    (mass : ∀ t : ℝ, 0 < t → ∫ x, c * Real.exp (-t * f x) ∂μ = t ^ (-a)) :
    let u := fun x => c * Real.exp (-f x)
    ∫ x, u x ∂μ = 1 ∧ ∫ x, f x * u x ∂μ = a ∧ ∫ x, (-f x + a) * u x ∂μ = 0 := by
  let F := fun t : ℝ => fun x => c * Real.exp (-t * f x)
  let D := fun t : ℝ => fun x => -f x * F t x
  have hi (t : ℝ) (ht : 0 < t) : Integrable (F t) μ := by
    by_contra h
    have hz : (t ^ (-a)) = 0 := (mass t ht).symm.trans (integral_undef h)
    exact (Real.rpow_pos_of_pos ht _).ne' hz
  have hb : ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioi (3/4 : ℝ), ‖D t x‖ ≤ 4 * F (1/2) x := by
    filter_upwards with x
    intro t ht
    have hx := hn x
    change 3/4 < t at ht
    dsimp [D, F]
    rw [abs_mul, abs_neg, abs_of_nonneg hx, abs_of_pos (by positivity)]
    calc
      _ ≤ 4 * Real.exp (f x / 4) * (c * Real.exp (-t * f x)) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (f x / 4)]) (by positivity)
      _ = 4 * (c * Real.exp (f x / 4 + -t * f x)) := by rw [Real.exp_add]; ring
      _ ≤ _ := by
        gcongr
        nlinarith
  obtain ⟨hd, hd'⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (Ioi_mem_nhds (show (3:ℝ)/4 < 1 by norm_num))
    (Filter.Eventually.of_forall fun t => (show Continuous (F t) by unfold F; fun_prop).aestronglyMeasurable)
    (hi 1 one_pos) (show Continuous (D 1) by unfold D F; fun_prop).aestronglyMeasurable
    hb ((hi (1/2) (by norm_num)).const_mul 4) (by
      filter_upwards with x
      intro t _
      dsimp [D, F]
      convert! (((hasDerivAt_id' t).neg.mul_const (f x)).exp.const_mul c) using 1
      simp only [Pi.neg_apply]
      ring)
  have he : HasDerivAt (fun t => ∫ x, F t x ∂μ) (-a) 1 := by
    have hh : HasDerivAt (fun t : ℝ => t ^ (-a)) (-a) 1 := by
      simpa using (hasDerivAt_id' (1:ℝ)).rpow_const (p := -a) (by left; norm_num)
    exact hh.congr_of_eventuallyEq ((eventually_gt_nhds (zero_lt_one : (0:ℝ) < 1)).mono mass)
  have h1 : ∫ x, F 1 x ∂μ = 1 := by simpa [F] using mass 1 one_pos
  have h2 := hd'.unique he
  have h3 : ∫ x, (D 1 x + a * F 1 x) ∂μ = 0 := by
    rw [integral_add hd ((hi 1 one_pos).const_mul a), integral_const_mul, h1, h2]
    ring
  simp only [D, F, neg_mul, one_mul, integral_neg, neg_inj] at h1 h2 h3
  exact ⟨h1, h2, by simpa only [add_mul, neg_mul] using h3⟩

end OMA.Aux_mo_131566

theorem OMA.solution : type_of% @OMA.S_mo_131566.main := by
  constructor
  · intro M _ μ n τ f hτ u hu hfu hmass
    let b := 4 * Real.pi * τ
    have hb : 0 < b := by unfold b; positivity
    have hl (x : M) : u x * Real.log (u x) =
        -(f x * u x) + (-(n : ℝ) / 2 * Real.log b) * u x := by
      unfold u b
      rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hb, Real.log_exp]
      ring
    have hn : Integrable (fun x => -(f x * u x)) μ := hfu.neg
    simp_rw [hl, add_mul, neg_mul]
    rw [integral_add hn (hu.const_mul _), integral_add hn (hu.const_mul _),
      integral_const_mul, hmass, integral_const_mul, hmass]
    unfold b
    ring
  · intro n τ hτ f u
    apply OMA.Aux_mo_131566.moments volume f (by unfold f; fun_prop)
      (by intro x; unfold f; positivity) ((4 * Real.pi * τ) ^ (-(n : ℝ) / 2))
      (n / 2) (by positivity)
    intro t ht
    let b := t / (4 * τ)
    have hprod (x : Fin n → ℝ) : Real.exp (-t * f x) =
        ∏ i, Real.exp (-b * (x i)^2) := by
      rw [← Real.exp_sum, ← Finset.mul_sum]
      unfold f b
      congr 1
      ring
    simp_rw [hprod]
    rw [integral_const_mul, integral_fintype_prod_volume_eq_pow
      (fun y : ℝ => Real.exp (-b * y^2)), integral_gaussian, Fintype.card_fin,
      Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by unfold b; positivity)]
    rw [show Real.pi / b = 4 * Real.pi * τ / t by unfold b; field_simp,
      Real.div_rpow (by positivity) ht.le, show 1 / 2 * (n : ℝ) = n / 2 by ring,
      neg_div, Real.rpow_neg (by positivity), Real.rpow_neg ht.le]
    field_simp
