import OMAStatements.S_mo_277384
import Mathlib

-- Problem: mo-277384
-- Upstream: https://mathoverflow.net/questions/277384
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)




namespace OMA.Aux_mo_277384

open Set MeasureTheory OMA.S_mo_277384

private noncomputable def phase (t : ℝ) : ℝ := (t ^ 2)⁻¹

private noncomputable def spin (t : ℝ) : ℂ :=
  Complex.exp ((phase t : ℂ) * Complex.I)

private noncomputable def driver (t : ℝ) : ℂ := (t ^ 2 : ℝ) • spin t

private lemma norm_spin (t : ℝ) : ‖spin t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma spin_sub_le_two (s t : ℝ) : ‖spin t - spin s‖ ≤ 2 := by
  calc
    _ ≤ ‖spin t‖ + ‖spin s‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_spin, norm_spin]; norm_num

private lemma hasDerivAt_phase {t : ℝ} (ht : 0 < t) :
    HasDerivAt phase (-2 / t ^ 3) t := by
  convert ((hasDerivAt_pow 2 t).inv (pow_ne_zero _ ht.ne')) using 1 <;> first | rfl | (field_simp [ht.ne']; ring)

private lemma spin_sub_le_phase (s t : ℝ) :
    ‖spin t - spin s‖ ≤ |phase t - phase s| := by
  let z : ℂ := (phase t : ℂ) * Complex.I - (phase s : ℂ) * Complex.I
  have hz : z = Complex.I * ((phase t - phase s : ℝ) : ℂ) := by
    simp [z, Complex.ofReal_sub]
    ring
  have he : spin t - spin s = (Complex.exp z - 1) * spin s := by
    rw [sub_mul, one_mul]
    simp [spin, ← Complex.exp_add, z]
  rw [he, norm_mul, norm_spin, mul_one, hz]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private lemma spin_sub_le_local {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ‖spin t - spin s‖ ≤ 2 / s ^ 3 * (t - s) := by
  refine (spin_sub_le_phase s t).trans ?_
  have h := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := phase) (f' := fun u => -2 / u ^ 3) (C := 2 / s ^ 3)
    (fun u hu => (hasDerivAt_phase (hs.trans_le hu.1)).hasDerivWithinAt)
    (fun u hu => ?_) (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
  · simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] using h
  · have hu₀ := hs.trans_le hu.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hu₀ _), abs_of_neg (by norm_num : (-2 : ℝ) < 0), neg_neg]
    exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hs _) (pow_le_pow_left₀ hs.le hu.1 _)

private lemma norm_smul_sub_spin {a b s t : ℝ} (hb : 0 ≤ b) :
    ‖a • spin t - b • spin s‖ ≤ |a - b| + b * ‖spin t - spin s‖ := by
  have he : a • spin t - b • spin s =
      (a - b) • spin t + b • (spin t - spin s) := by
    rw [sub_smul, smul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_smul, norm_spin, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hb]

private lemma pow_two_sub_bound {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    |t ^ 2 - s ^ 2| ≤ 2 * (t - s) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hs hst _))]
  nlinarith [mul_nonneg (sub_nonneg.mpr hst) (show 0 ≤ 2 - (t+s) by linarith)]

private lemma pow_four_sub_bound {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    |t ^ 4 - s ^ 4| ≤ 4 * t * (t - s) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hs hst _))]
  have ht₀ := hs.trans hst
  have hs₁ : s ≤ 1 := hst.trans ht
  have hdiff : t ^ 4 - s ^ 4 = (t ^ 2 - s ^ 2) * (t ^ 2 + s ^ 2) := by ring
  rw [hdiff]
  calc
    _ ≤ (2 * (t-s)) * (2*t) := by
      apply mul_le_mul
      · simpa only [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hs hst 2))] using pow_two_sub_bound hs hst ht
      · nlinarith [mul_nonneg ht₀ (sub_nonneg.mpr ht), mul_nonneg hs (sub_nonneg.mpr hs₁)]
      · positivity
      · linarith
    _ = _ := by ring

private lemma le_rpow_of_unit {h a : ℝ} (hh : 0 ≤ h) (hh₁ : h ≤ 1) (ha : a ≤ 1) :
    h ≤ h ^ a := by
  rcases hh.eq_or_lt with rfl | hh
  · positivity
  simpa using Real.rpow_le_rpow_of_exponent_ge hh hh₁ ha

private lemma driver_holder_ordered {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    ‖driver t - driver s‖ ≤ 4 * (t - s) ^ (2 / 3 : ℝ) := by
  let r := (t - s) ^ (1 / 3 : ℝ)
  have hh : 0 ≤ t-s := sub_nonneg.mpr hst
  have hh₁ : t-s ≤ 1 := by linarith
  have hr : 0 ≤ r := Real.rpow_nonneg hh _
  have hr3 : r ^ 3 = t-s := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast hh]
    norm_num
  have hr2 : r ^ 2 = (t-s) ^ (2/3 : ℝ) := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast hh]
    norm_num
  -- Balance the uniform oscillation bound against the local increment bound.
  have hsmall : s ^ 2 * ‖spin t - spin s‖ ≤ 2 * r ^ 2 := by
    by_cases hsr : s ≤ r
    · calc
        _ ≤ s ^ 2 * 2 := mul_le_mul_of_nonneg_left (spin_sub_le_two s t) (sq_nonneg _)
        _ ≤ 2 * r ^ 2 := by linarith [pow_le_pow_left₀ hs hsr 2]
    · have hs' : 0 < s := hr.trans_lt (lt_of_not_ge hsr)
      calc
        _ ≤ s ^ 2 * (2 / s ^ 3 * (t-s)) :=
          mul_le_mul_of_nonneg_left (spin_sub_le_local hs' hst) (sq_nonneg _)
        _ = 2 * r ^ 2 * (r / s) := by rw [← hr3]; field_simp [hs'.ne']
        _ ≤ _ := by
          exact mul_le_of_le_one_right (by positivity) ((div_le_iff₀ hs').2 (by linarith))
  refine (norm_smul_sub_spin (sq_nonneg s)).trans ?_
  rw [hr2] at hsmall
  linarith [pow_two_sub_bound hs hst ht, le_rpow_of_unit hh hh₁ (by norm_num : (2/3 : ℝ) ≤ 1)]

private noncomputable def rep : ℂ ≃ₗᵢ[ℝ] E 2 := Complex.orthonormalBasisOneI.repr

private noncomputable def unit : E 1 := EuclideanSpace.single 0 1

private lemma unit_apply (i : Fin 1) : unit i = 1 := by
  rw [Fin.eq_zero i]
  simp [unit]

private lemma norm_unit : ‖unit‖ = 1 := by
  simp [unit]

private noncomputable def functional (z : ℂ) : MatrixMap 1 2 :=
  ((innerSL ℝ z).comp rep.symm.toContinuousLinearEquiv.toContinuousLinearMap).smulRight unit

private lemma functional_apply (z : ℂ) (w : E 2) :
    functional z w = inner ℝ z (rep.symm w) • unit := rfl

private lemma functional_sub (z w : ℂ) :
    functional (z - w) = functional z - functional w := by
  ext1 v
  simp only [functional_apply, sub_apply, inner_sub_left, sub_smul]

private lemma norm_functional_le (z : ℂ) : ‖functional z‖ ≤ ‖z‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro w
  rw [functional_apply, norm_smul, norm_unit, mul_one]
  simpa only [rep.symm.norm_map] using (norm_inner_le_norm (𝕜 := ℝ) z (rep.symm w))

private noncomputable def cap (t : ℝ) (x : E 1) : ℝ := min (max (x 0 - 1) 0) (t ^ 4)

private lemma cap_nonneg (t : ℝ) (x : E 1) : 0 ≤ cap t x :=
  le_min (le_max_right _ _) (by positivity)

private lemma cap_le (t : ℝ) (x : E 1) : cap t x ≤ t ^ 4 := min_le_right _ _

private lemma abs_min_sub_min_le (a b c : ℝ) : |min a c - min b c| ≤ |a-b| := by
  have bound (u v : ℝ) : min u c - min v c ≤ |u-v| := by
    have hu : u ≤ v + |u-v| := by linarith [le_abs_self (u-v)]
    have hc : c ≤ c + |u-v| := by linarith [abs_nonneg (u-v)]
    have h := min_le_min hu hc
    rw [min_add_add_right] at h
    linarith
  exact abs_sub_le_iff.2 ⟨bound a b, by simpa only [abs_sub_comm b a] using bound b a⟩

private lemma cap_time (s t : ℝ) (x : E 1) : |cap t x - cap s x| ≤ |t ^ 4 - s ^ 4| := by
  unfold cap
  rw [min_comm (max _ _) (t ^ 4), min_comm (max _ _) (s ^ 4)]
  exact abs_min_sub_min_le _ _ _

private lemma cap_space (t : ℝ) (x y : E 1) : |cap t x - cap t y| ≤ ‖x - y‖ := by
  unfold cap
  refine (abs_min_sub_min_le _ _ _).trans ((abs_max_sub_max_le_abs _ _ _).trans ?_)
  rw [sub_sub_sub_cancel_right]
  exact PiLp.norm_apply_le (x - y) 0

private noncomputable def vector (t a : ℝ) : ℂ := (-2 : ℝ) • (Complex.I * (a • spin t))

private lemma norm_vector (t a : ℝ) : ‖vector t a‖ = 2 * |a| := by
  simp [vector, norm_spin, Real.norm_eq_abs]

private lemma norm_vector_sub (s t a b : ℝ) :
    ‖vector t a - vector s b‖ = 2 * ‖a • spin t - b • spin s‖ := by
  rw [vector, vector, ← smul_sub, ← mul_sub, norm_smul, norm_mul, Complex.norm_I, one_mul]
  norm_num

private lemma vector_time_bound {s t a b : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hb : 0 ≤ b) (hb₁ : b ≤ s ^ 4) (hab : |a - b| ≤ |t ^ 4 - s ^ 4|) :
    ‖vector t a - vector s b‖ ≤ 12 * t * (t - s) := by
  rw [norm_vector_sub]
  have hterm : b * ‖spin t - spin s‖ ≤ 2 * t * (t - s) := by
    rcases hs.eq_or_lt with rfl | hs
    · have hzero : b = 0 := by norm_num at hb₁; linarith
      rw [hzero, zero_mul]
      positivity
    · calc
        _ ≤ s ^ 4 * (2 / s ^ 3 * (t-s)) :=
          mul_le_mul hb₁ (spin_sub_le_local hs hst) (norm_nonneg _) (by positivity)
        _ = 2 * s * (t-s) := by field_simp [hs.ne']
        _ ≤ _ := by gcongr
  linarith [norm_smul_sub_spin (s := s) (t := t) (a := a) hb,
    hab.trans (pow_four_sub_bound hs hst ht)]

private noncomputable def diffusion (t : ℝ) (x : E 1) : MatrixMap 1 2 :=
  functional (vector t (cap t x))

private lemma diffusion_bound {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : E 1) :
    ‖diffusion t x‖ ≤ 2 := by
  refine (norm_functional_le _).trans ?_
  rw [norm_vector, abs_of_nonneg (cap_nonneg _ _)]
  have hpow : t ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ ht.1 ht.2 4
  linarith [cap_le t x]

private lemma diffusion_space (t : ℝ) (x y : E 1) :
    ‖diffusion t x - diffusion t y‖ ≤ 2 * ‖x - y‖ := by
  unfold diffusion
  rw [← functional_sub]
  refine (norm_functional_le _).trans ?_
  rw [norm_vector_sub, ← sub_smul, norm_smul, norm_spin, mul_one, Real.norm_eq_abs]
  gcongr
  exact cap_space t x y

private lemma diffusion_time_ordered {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) (x : E 1) :
    ‖diffusion t x - diffusion s x‖ ≤ 12 * (t - s) := by
  unfold diffusion
  rw [← functional_sub]
  calc
    _ ≤ ‖vector t (cap t x) - vector s (cap s x)‖ := norm_functional_le _
    _ ≤ 12 * t * (t - s) :=
      vector_time_bound hs hst ht (cap_nonneg _ _) (cap_le _ _) (cap_time _ _ _)
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hst)]

private lemma diffusion_time {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (x : E 1) : ‖diffusion t x - diffusion s x‖ ≤ 12 * |t - s| := by
  rcases le_total s t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact diffusion_time_ordered hs.1 h ht.2 x
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact diffusion_time_ordered ht.1 h hs.2 x

private lemma admissible : Admissible 1 1 12 (fun _ _ => (0 : E 1)) diffusion := by
  refine ⟨measurable_const, ?_, ⟨2, fun t ht x => ⟨by norm_num, diffusion_bound ht x⟩⟩,
    ?_, ?_, ?_⟩
  · apply Continuous.measurable
    apply LipschitzWith.continuous (K := 14)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, Prod.dist_eq, NNReal.coe_ofNat, Subtype.dist_eq, Real.dist_eq, dist_eq_norm]
    have h₁ := diffusion_time y.1.property x.1.property x.2
    have h₂ := diffusion_space y.1 x.2 y.2
    have hadd := norm_sub_le (diffusion x.1 x.2 - diffusion y.1 x.2)
      (diffusion y.1 y.2 - diffusion y.1 x.2)
    rw [sub_sub_sub_cancel_right, norm_sub_rev (diffusion y.1 y.2)] at hadd
    linarith [le_max_left |(x.1 : ℝ) - y.1| ‖x.2 - y.2‖,
      le_max_right |(x.1 : ℝ) - y.1| ‖x.2 - y.2‖]
  · intro t ht x y
    simp
  · intro t ht x y
    exact (diffusion_space t x y).trans (by linarith [norm_nonneg (x-y)])
  · intro s hs t ht x
    simpa using diffusion_time hs ht x

private noncomputable def W (t : ℝ) : E 2 := rep (driver t)

private lemma W_zero : W 0 = 0 := by simp [W, driver]

private lemma W_holder : IsHolderPath 1 (2/3) W := by
  refine ⟨4, by norm_num, ?_⟩
  intro s hs t ht
  simp only [W, ← map_sub, rep.norm_map]
  rcases le_total s t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact driver_holder_ordered hs.1 h ht.2
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact driver_holder_ordered ht.1 h hs.2

private noncomputable def velocity (t : ℝ) : ℂ :=
  (2 * t : ℝ) • spin t + (-2 / t : ℝ) • (Complex.I * spin t)

private lemma driver_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt driver (velocity t) t := by
  have hc : HasDerivAt (fun u : ℝ => (phase u : ℂ)) ((-2 / t ^ 3 : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_phase ht)
  have he : HasDerivAt spin ((((-2 / t ^ 3 : ℝ) : ℂ) * Complex.I) * spin t) t :=
    (Complex.hasDerivAt_exp ((phase t : ℂ) * Complex.I)).scomp t (hc.mul_const Complex.I)
  have hw := (hasDerivAt_pow 2 t).smul he
  change HasDerivAt driver _ t at hw
  convert hw using 1
  unfold velocity
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Complex.real_smul]
  push_cast [div_eq_mul_inv]
  field_simp [ht.ne']; ring

private lemma norm_velocity {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    ‖velocity t‖ ≤ 4 / t := by
  have h := norm_add_le ((2*t : ℝ) • spin t) ((-2/t : ℝ) • (Complex.I * spin t))
  have h₁ : ‖(2 * t : ℝ) • spin t‖ = 2 * t := by
    rw [norm_smul, norm_spin, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h₂ : ‖(-2 / t : ℝ) • (Complex.I * spin t)‖ = -(-2 / t) := by
    rw [norm_smul, norm_mul, Complex.norm_I, norm_spin, one_mul, mul_one,
      Real.norm_eq_abs, abs_of_neg (div_neg_of_neg_of_pos (by norm_num) ht)]
  rw [h₁, h₂] at h
  refine h.trans ?_
  apply (le_div_iff₀ ht).2
  have hsq : t*t ≤ 1 := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht₁)]
  calc
    _ = 2 * (t*t) + 2 := by field_simp [ht.ne']
    _ ≤ _ := by linarith

private lemma integrand_velocity {t : ℝ} (ht : 0 < t) :
    inner ℝ (vector t (t ^ 4)) (velocity t) = 4 * t ^ 3 := by
  have hperp : inner ℝ (Complex.I * spin t) (spin t) = 0 := by
    rw [Complex.inner]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have hsame : inner ℝ (Complex.I * spin t) (Complex.I * spin t) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_mul, Complex.norm_I, norm_spin]
    norm_num
  have hv : vector t (t ^ 4) = (-2 * t ^ 4 : ℝ) • (Complex.I * spin t) := by
    simp [vector, Complex.real_smul, mul_assoc, mul_left_comm]
  simp only [hv, velocity, inner_add_right, real_inner_smul_left, real_inner_smul_right, hperp, hsame]
  field_simp [ht.ne']; ring

private lemma left_sum_step_error {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    ‖inner ℝ (vector s (s ^ 4)) (driver t - driver s) - (t ^ 4 - s ^ 4)‖ ≤
      48 * (t - s) ^ 2 := by
  rcases hs.eq_or_lt with rfl | hs
  · have hpow : t ^ 4 ≤ t ^ 2 := by
      have hh : t ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hst ht 2
      nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hh)]
    have hv : vector 0 (0 ^ 4) = 0 := by norm_num [vector]
    rw [hv, inner_zero_left, zero_sub, norm_neg, zero_pow (by decide : 4 ≠ 0),
      sub_zero, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ t ^ 4 by positivity), sub_zero]
    nlinarith [sq_nonneg t]
  · let f : ℝ → ℝ := fun u =>
      inner ℝ (vector s (s ^ 4)) (driver u - driver s) - (u ^ 4 - s ^ 4)
    -- Subtract the exact derivative before bounding the singular velocity.
    let f' : ℝ → ℝ := fun u =>
      inner ℝ (vector s (s ^ 4) - vector u (u ^ 4)) (velocity u)
    have hderiv (u : ℝ) (hu : u ∈ Icc s t) : HasDerivWithinAt f (f' u) (Icc s t) u := by
      have hu₀ := hs.trans_le hu.1
      have h := (innerSL ℝ (vector s (s ^ 4))).hasFDerivAt.comp_hasDerivAt u
        ((driver_deriv hu₀).sub_const (driver s))
      have h' := (hasDerivAt_pow 4 u).sub_const (s ^ 4)
      have hf : HasDerivAt f (inner ℝ (vector s (s ^ 4)) (velocity u) - 4 * u ^ 3) u :=
        h.sub h'
      rw [show f' u = inner ℝ (vector s (s ^ 4)) (velocity u) - 4 * u ^ 3 by
        simp only [f', inner_sub_left, integrand_velocity hu₀]]
      exact hf.hasDerivWithinAt
    have hnorm (u : ℝ) (hu : u ∈ Icc s t) : ‖f' u‖ ≤ 48 * (t-s) := by
      have hu₀ := hs.trans_le hu.1
      have hu₁ := hu.2.trans ht
      calc
        ‖f' u‖ ≤ ‖vector s (s ^ 4) - vector u (u ^ 4)‖ * ‖velocity u‖ :=
          norm_inner_le_norm _ _
        _ ≤ (12 * u * (u-s)) * (4/u) := by
          apply mul_le_mul _ (norm_velocity hu₀ hu₁) (norm_nonneg _)
            (by have := hu.1; positivity)
          rw [norm_sub_rev]
          exact vector_time_bound hs.le hu.1 hu₁ (by positivity) le_rfl le_rfl
        _ = 48 * (u-s) := by field_simp [hu₀.ne']; ring
        _ ≤ _ := by linarith [hu.2]
    have h := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hnorm
      (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
    have hfs : f s = 0 := by simp [f]
    rw [hfs, sub_zero, Real.norm_eq_abs (t-s), abs_of_nonneg (sub_nonneg.mpr hst)] at h
    exact h.trans_eq (by ring)

private noncomputable def rise (t : ℝ) : E 1 := (t ^ 4 : ℝ) • unit

private noncomputable def path (t : ℝ) : E 1 := unit + rise t

private lemma path_apply (t : ℝ) (i : Fin 1) : path t i = 1 + t ^ 4 := by
  change unit i + t ^ 4 * unit i = 1 + t ^ 4
  simp [unit_apply]

private lemma cap_path (t : ℝ) : cap t (path t) = t ^ 4 := by
  unfold cap
  rw [path_apply, add_comm, add_sub_cancel_right,
    max_eq_left (show 0 ≤ t ^ 4 by positivity), min_self]

private lemma diffusion_unit (t : ℝ) : diffusion t unit = 0 := by
  have hc : cap t unit = 0 := by
    simp [cap, unit_apply, min_eq_left (show 0 ≤ t ^ 4 by positivity)]
  ext1 w
  simp [diffusion, hc, functional_apply, vector]

private lemma partition_monotone {n : ℕ} {p : ℕ → ℝ}
    (h : ∀ i < n, p i < p (i + 1)) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    p i ≤ p j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
      exact (ih (Nat.le_of_succ_le hj)).trans (h j hj).le

private lemma rise_integral {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasYoungIntegral (fun s => diffusion s (path s)) W t (rise t) := by
  intro ε hε
  refine ⟨ε / 96, by positivity, ?_⟩
  intro n p hp₀ hpn hstep
  have hsum : ∑ i ∈ Finset.range n, (rise (p (i+1)) - rise (p i)) = rise t := by
    rw [Finset.sum_range_sub (fun i => rise (p i)), hpn, hp₀]
    simp [rise]
  have htel : ∑ i ∈ Finset.range n, (p (i+1) - p i) = t := by
    rw [Finset.sum_range_sub, hpn, hp₀, sub_zero]
  let e : ℕ → E 1 := fun i =>
    diffusion (p i) (path (p i)) (W (p (i+1)) - W (p i)) -
      (rise (p (i+1)) - rise (p i))
  have hest (i : ℕ) (hi : i ∈ Finset.range n) : ‖e i‖ ≤ (ε / 2) * (p (i+1) - p i) := by
    have hin := Finset.mem_range.mp hi
    have hmono {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n) : p j ≤ p k :=
      partition_monotone (fun j hj => (hstep j hj).1) hjk hk
    have hpi : 0 ≤ p i := by
      rw [← hp₀]
      exact hmono (Nat.zero_le _) hin.le
    have hpi1 : p (i+1) ≤ 1 := by
      have hh := hmono (j := i+1) (k := n) hin le_rfl
      rw [hpn] at hh
      exact hh.trans ht.2
    have hinc := (hstep i hin).1
    have hmesh := (hstep i hin).2
    have he : ‖e i‖ ≤ 48 * (p (i+1) - p i) ^ 2 := by
      dsimp only [e]
      rw [diffusion, cap_path, functional_apply, W, W, ← map_sub, rep.symm_apply_apply]
      unfold rise
      rw [← sub_smul, ← sub_smul, norm_smul, norm_unit, mul_one]
      exact left_sum_step_error hpi hinc.le hpi1
    exact he.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hmesh.le) (sub_nonneg.mpr hinc.le)])
  calc
    _ = ‖∑ i ∈ Finset.range n, e i‖ := by rw [← hsum, ← Finset.sum_sub_distrib]
    _ ≤ ∑ i ∈ Finset.range n, ‖e i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range n, (ε / 2) * (p (i+1) - p i) :=
      Finset.sum_le_sum hest
    _ = (ε / 2) * t := by rw [← Finset.mul_sum, htel]
    _ < ε := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr ht.2)]

private lemma constant_integral (t : ℝ) :
    HasYoungIntegral (fun s => diffusion s unit) W t 0 := by
  intro ε hε
  refine ⟨1, by norm_num, ?_⟩
  intro n p hp hpn hstep
  simpa [diffusion_unit] using hε

private lemma reflection_zero {z : ℝ → E 1} {t : ℝ} (ht : 0 ≤ t)
    (hz : ∀ s i, 0 ≤ z s i) (i : Fin 1) :
    IsLUB ((fun s => max 0 (-(z s i))) '' Icc 0 t) ((0 : E 1) i) := by
  have he : (fun s => max 0 (-(z s i))) '' Icc 0 t = {0} := by
    ext a
    constructor
    · rintro ⟨s, hs, rfl⟩
      simp [max_eq_left (neg_nonpos.mpr (hz s i))]
    · intro ha
      have ha' : a = 0 := ha
      exact ⟨0, left_mem_Icc.mpr ht, by simp [ha', max_eq_left (neg_nonpos.mpr (hz 0 i))]⟩
  rw [he]
  simp

private lemma solution_constant :
    IsSolution 1 (3/5) unit (fun _ _ => 0) diffusion W (fun _ => unit) := by
  refine ⟨⟨0, le_rfl, ?_⟩, fun _ => 0, fun _ => unit, fun _ => 0, ?_⟩
  · intro s hs t ht
    simp
  · intro t ht
    refine ⟨constant_integral t, by simp, reflection_zero ht.1 ?_, by simp⟩
    intro s i
    simp [unit_apply]

private lemma solution_path :
    IsSolution 1 (3/5) unit (fun _ _ => 0) diffusion W path := by
  refine ⟨⟨4, by norm_num, ?_⟩, rise, path, fun _ => 0, ?_⟩
  · intro s hs t ht
    have h₀ : 0 ≤ |t-s| := abs_nonneg _
    have h₁ : |t-s| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith [ht.2, hs.1], by linarith [hs.2, ht.1]⟩
    have hb : |t ^ 4 - s ^ 4| ≤ 4 * |t-s| := by
      have forward {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
          |b ^ 4 - a ^ 4| ≤ 4 * |b-a| := by
        rw [abs_of_nonneg (sub_nonneg.mpr hab)]
        exact (pow_four_sub_bound ha hab hb).trans
          (by nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hb)])
      rcases le_total s t with h | h
      · exact forward hs.1 h ht.2
      · rw [abs_sub_comm (t ^ 4), abs_sub_comm t]
        exact forward ht.1 h hs.2
    rw [path, path, add_sub_add_left_eq_sub, rise, rise, ← sub_smul,
      norm_smul, norm_unit, mul_one, Real.norm_eq_abs]
    exact hb.trans (mul_le_mul_of_nonneg_left (le_rpow_of_unit h₀ h₁ (by norm_num)) (by norm_num))
  · intro t ht
    refine ⟨rise_integral ht, by simp [path], reflection_zero ht.1 ?_, by simp⟩
    intro s i
    rw [path_apply]
    positivity

theorem counterexample : ¬ (type_of% @OMA.S_mo_277384.main) := by
  intro h
  have he := h 1 2 (by norm_num) (by norm_num) 1 (3/5) (2/3) 1 12
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    unit (fun i => by simp [unit_apply]) (fun _ _ => 0) diffusion admissible
    W W_zero W_holder (fun _ => unit) path solution_constant solution_path
  have hf := he (show (1 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
  have hh := congrArg (fun x : E 1 => x 0) hf
  norm_num [path_apply, unit_apply] at hh

end OMA.Aux_mo_277384

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277384.main) := by
  exact OMA.Aux_mo_277384.counterexample
