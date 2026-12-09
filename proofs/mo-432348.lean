import OMAStatements.S_mo_432348
import Mathlib

-- Problem: mo-432348
-- Upstream: https://mathoverflow.net/questions/432348
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux432348

open Complex in
def F (m : ℕ) (u : ℝ) : ℂ := (u : ℂ) ^ m * Complex.exp (-(1 - Complex.I) * u)

lemma norm_F (m : ℕ) (u : ℝ) : ‖F m u‖ = |u| ^ m * Real.exp (-u) := by
  simp [F, Complex.norm_exp]

lemma int_real (m : ℕ) : IntegrableOn (fun u : ℝ => u ^ m * Real.exp (-u)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_rpow (s := (m : ℝ)) (p := 1)
    (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith) one_pos
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
  simp [Real.rpow_natCast]

lemma cont_F (m : ℕ) : Continuous (F m) := by
  unfold F; fun_prop

lemma int_F (m : ℕ) : IntegrableOn (F m) (Ioi 0) := by
  refine Integrable.mono' (int_real m) (cont_F m).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [norm_F, abs_of_pos hu]

lemma tendsto_F (m : ℕ) : Tendsto (F m) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  rw [norm_F, abs_of_pos hu]

lemma deriv_F (m : ℕ) (u : ℝ) :
    HasDerivAt (F (m + 1)) (((m : ℂ) + 1) * F m u - (1 - Complex.I) * F (m + 1) u) u := by
  have h1 : HasDerivAt (fun z : ℂ => z ^ (m + 1) * Complex.exp (-(1 - Complex.I) * z))
      (((m + 1 : ℕ) : ℂ) * (u : ℂ) ^ (m + 1 - 1) * Complex.exp (-(1 - Complex.I) * u) +
        (u : ℂ) ^ (m + 1) * (Complex.exp (-(1 - Complex.I) * u) * (-(1 - Complex.I)))) (u : ℂ) := by
    have ha := hasDerivAt_pow (m + 1) (u : ℂ)
    have hb : HasDerivAt (fun z : ℂ => Complex.exp (-(1 - Complex.I) * z))
        (Complex.exp (-(1 - Complex.I) * u) * (-(1 - Complex.I))) (u : ℂ) := by
      have := ((hasDerivAt_id (u : ℂ)).const_mul (-(1 - Complex.I))).cexp
      simpa using this
    exact ha.mul hb
  have h2 : HasDerivAt (F (m + 1)) _ u := h1.comp_ofReal
  refine h2.congr_deriv ?_
  simp only [F, Nat.add_sub_cancel]; push_cast; ring

lemma Z_succ (m : ℕ) :
    (1 - Complex.I) * ∫ u in Ioi (0 : ℝ), F (m + 1) u = ((m : ℂ) + 1) * ∫ u in Ioi (0 : ℝ), F m u := by
  have hint : IntegrableOn (fun u => ((m : ℂ) + 1) * F m u - (1 - Complex.I) * F (m + 1) u) (Ioi 0) :=
    ((int_F m).const_mul _).sub ((int_F (m + 1)).const_mul _)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (cont_F (m + 1)).continuousWithinAt
    (fun x _ => deriv_F m x) hint (tendsto_F (m + 1))
  rw [integral_sub ((int_F m).const_mul _) ((int_F (m + 1)).const_mul _),
    integral_const_mul, integral_const_mul] at h
  have h0 : F (m + 1) 0 = 0 := by simp [F]
  rw [h0, sub_zero] at h
  linear_combination -h

lemma Z_zero : (1 - Complex.I) * ∫ u in Ioi (0 : ℝ), F 0 u = 1 := by
  have h := integral_exp_mul_complex_Ioi (a := -(1 - Complex.I)) (by simp) 0
  have : (fun u : ℝ => F 0 u) = fun x : ℝ => Complex.exp (-(1 - Complex.I) * x) := by
    funext u; simp [F]
  rw [this, h]
  have hne : (1 - Complex.I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp

lemma Z_formula (m : ℕ) :
    (1 - Complex.I) ^ (m + 1) * ∫ u in Ioi (0 : ℝ), F m u = (m.factorial : ℂ) := by
  induction m with
  | zero => simpa using Z_zero
  | succ m ih =>
    rw [pow_succ, mul_assoc, Z_succ, Nat.factorial_succ]
    push_cast
    linear_combination ((m : ℂ) + 1) * ih

lemma Z_im (n : ℕ) : (∫ u in Ioi (0 : ℝ), F (4 * n + 3) u).im = 0 := by
  have h := Z_formula (4 * n + 3)
  have h4 : (1 - Complex.I) ^ (4 * n + 3 + 1) = (((-4 : ℝ) ^ (n + 1) : ℝ) : ℂ) := by
    have : (1 - Complex.I) ^ 4 = -4 := by
      have h2 : (1 - Complex.I) ^ 2 = -2 * Complex.I := by
        ring_nf; simp; ring
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, h2]; ring_nf; simp
    rw [show 4 * n + 3 + 1 = 4 * (n + 1) by ring, pow_mul, this]; push_cast; ring
  rw [h4] at h
  have him := congrArg Complex.im h
  rw [Complex.im_ofReal_mul] at him
  simp only [Complex.natCast_im] at him
  have hne : ((-4 : ℝ) ^ (n + 1)) ≠ 0 := by positivity
  exact (mul_eq_zero.mp him).resolve_left hne

lemma F_im (m : ℕ) (u : ℝ) : (F m u).im = u ^ m * (Real.exp (-u) * Real.sin u) := by
  have : F m u = ((u ^ m : ℝ) : ℂ) * Complex.exp (-(1 - Complex.I) * u) := by
    simp [F]
  rw [this, Complex.im_ofReal_mul, Complex.exp_im]
  simp

lemma sin_int (n : ℕ) :
    ∫ u in Ioi (0 : ℝ), u ^ (4 * n + 3) * (Real.exp (-u) * Real.sin u) = 0 := by
  have h := integral_im (int_F (4 * n + 3))
  simp only [RCLike.im_to_complex] at h
  rw [Z_im] at h
  simp only [F_im] at h
  exact h

lemma key (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ n * (Real.exp (-t ^ ((1 : ℝ) / 4)) * Real.sin (t ^ ((1 : ℝ) / 4))) = 0 := by
  rw [← integral_comp_rpow_Ioi_of_pos (p := 4) (by norm_num)]
  have : ∀ x ∈ Ioi (0 : ℝ), ((4 : ℝ) * x ^ ((4 : ℝ) - 1)) •
      ((x ^ (4 : ℝ)) ^ n * (Real.exp (-(x ^ (4 : ℝ)) ^ ((1 : ℝ) / 4)) *
        Real.sin ((x ^ (4 : ℝ)) ^ ((1 : ℝ) / 4)))) =
      4 * (x ^ (4 * n + 3) * (Real.exp (-x) * Real.sin x)) := by
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
    have e1 : (x ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) = x := by
      rw [← Real.rpow_mul hx0]; norm_num
    have e2 : x ^ ((4 : ℝ) - 1) = x ^ 3 := by
      rw [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have e3 : x ^ (4 : ℝ) = x ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e1, e2, e3, smul_eq_mul]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi this, integral_const_mul, sin_int, mul_zero]

def E (t : ℝ) : ℝ := Real.exp (-t ^ ((1 : ℝ) / 4))
def S (t : ℝ) : ℝ := Real.sin (t ^ ((1 : ℝ) / 4))

lemma cont_q : Continuous (fun t : ℝ => t ^ ((1 : ℝ) / 4)) :=
  Real.continuous_rpow_const (by norm_num)

lemma cont_E : Continuous E := by
  have := cont_q; unfold E; fun_prop

lemma cont_S : Continuous S := by
  have := cont_q; unfold S; fun_prop

lemma int_E (k : ℕ) : IntegrableOn (fun t : ℝ => t ^ k * E t) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_rpow (s := (k : ℝ)) (p := 1 / 4)
    (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith) (by norm_num)
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
  simp [Real.rpow_natCast, E]

lemma int_ES (k : ℕ) : IntegrableOn (fun t : ℝ => t ^ k * (E t * S t)) (Ioi 0) := by
  have hc : Continuous (fun t : ℝ => t ^ k * (E t * S t)) := by
    have := cont_E; have := cont_S; fun_prop
  refine Integrable.mono' (int_E k) hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hE : 0 ≤ E t := (Real.exp_pos _).le
  have ht' : 0 ≤ t ^ k := pow_nonneg (le_of_lt ht) k
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ht', abs_of_nonneg hE]
  have : |S t| ≤ 1 := Real.abs_sin_le_one _
  have := mul_nonneg ht' hE
  nlinarith

lemma key' (k : ℕ) : ∫ t in Ioi (0 : ℝ), t ^ k * (E t * S t) = 0 := key k

def f (t : ℝ) : ℝ := 1 / 24 * E t
def g (t : ℝ) : ℝ := 1 / 24 * (E t * (1 + S t))

lemma g_eq (k : ℕ) (t : ℝ) : t ^ k * g t = t ^ k * f t + 1 / 24 * (t ^ k * (E t * S t)) := by
  simp only [f, g]; ring

lemma int_f (k : ℕ) : IntegrableOn (fun t : ℝ => t ^ k * f t) (Ioi 0) := by
  have : IntegrableOn (fun t : ℝ => 1 / 24 * (t ^ k * E t)) (Ioi 0) := (int_E k).const_mul _
  refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [f]; ring

lemma int_g (k : ℕ) : IntegrableOn (fun t : ℝ => t ^ k * g t) (Ioi 0) := by
  simp only [g_eq]
  exact (int_f k).add ((int_ES k).const_mul _)

lemma mom_eq (k : ℕ) : ∫ t in Ioi (0 : ℝ), t ^ k * g t = ∫ t in Ioi (0 : ℝ), t ^ k * f t := by
  simp only [g_eq]
  rw [integral_add (int_f k) ((int_ES k).const_mul _), integral_const_mul, key']
  simp

lemma total_f : ∫ t in Ioi (0 : ℝ), f t = 1 := by
  simp only [f, E]
  rw [integral_const_mul, integral_exp_neg_rpow (by norm_num)]
  rw [show (1 : ℝ) / (1 / 4) + 1 = ((4 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

end OMA.Aux432348

open OMA.Aux432348 in
theorem OMA.solution : type_of% @OMA.S_mo_432348.main := by
  refine ⟨f, g, ⟨?_, total_f, int_f⟩, ⟨?_, ?_, int_g⟩, ?_, ?_⟩
  · intro t _
    have : 0 ≤ E t := (Real.exp_pos _).le
    simp only [f]; positivity
  · intro t _
    have h1 : 0 ≤ E t := (Real.exp_pos _).le
    have h2 : 0 ≤ 1 + S t := by have := Real.neg_one_le_sin (t ^ ((1 : ℝ) / 4)); simp only [S]; linarith
    simp only [g]; positivity
  · have := mom_eq 0
    simp only [pow_zero, one_mul] at this
    rw [this]; exact total_f
  · intro k; exact (mom_eq k).symm
  · intro k
    have hcf : Continuous (fun t : ℝ => t ^ k * f t * (1 - t)) := by
      have := cont_E; unfold f; fun_prop
    have hcg : Continuous (fun t : ℝ => t ^ k * g t * (1 - t)) := by
      have := cont_E; have := cont_S; unfold g; fun_prop
    unfold OMA.S_mo_432348.event
    rw [← sub_pos, ← intervalIntegral.integral_sub (hcg.intervalIntegrable _ _)
      (hcf.intervalIntegrable _ _)]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hcg.sub hcf).intervalIntegrable _ _) ?_ one_pos
    intro t ht
    have hq0 : 0 < t ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos ht.1 _
    have hq1 : t ^ ((1 : ℝ) / 4) < 1 := Real.rpow_lt_one ht.1.le ht.2 (by norm_num)
    have hs : 0 < S t := Real.sin_pos_of_pos_of_lt_pi hq0 (by linarith [Real.pi_gt_three])
    have hE : 0 < E t := Real.exp_pos _
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have htk : 0 < t ^ k := pow_pos ht.1 k
    have : t ^ k * g t * (1 - t) - t ^ k * f t * (1 - t) = 1 / 24 * (t ^ k * (E t * S t) * (1 - t)) := by
      simp only [f, g]; ring
    rw [this]; positivity
