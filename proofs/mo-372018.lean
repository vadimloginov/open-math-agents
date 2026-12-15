import OMAStatements.S_mo_372018
import Mathlib

-- Problem: mo-372018
-- Upstream: https://mathoverflow.net/questions/372018
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory ProbabilityTheory


namespace OMA.Aux_mo_372018
open OMA.S_mo_372018

lemma lap (u v : ℝ) (hu : 0 < u) (f : ℝ → ℂ)
    (hf : ∀ t : ℝ, 0 < t → f t = Complex.exp ((-(u : ℂ) + v * Complex.I) * t)) :
    (∫ t in Set.Ioi (0 : ℝ), f t).re = u / (u ^ 2 + v ^ 2) := by
  have h : (-(u : ℂ) + v * Complex.I).re < 0 := by simp [hu]
  rw [setIntegral_congr_fun measurableSet_Ioi (show Set.EqOn f
    (fun t : ℝ => Complex.exp ((-(u : ℂ) + v * Complex.I) * t)) (Set.Ioi 0) from
      fun t ht => hf t ht), integral_exp_mul_complex_Ioi h]
  simp [div_eq_mul_inv, Complex.inv_re, Complex.normSq_apply, sq]

lemma ker (ξ : Space) (hx : ξ.1 ≠ 0) :
    kernel ξ = (ξ.1 ^ 2 / 2) / ((ξ.1 ^ 2 / 2) ^ 2 + (radius ξ - ξ.2.2) ^ 2) := by
  unfold kernel
  apply lap _ _ (by positivity)
  intro t ht
  have e : (∫ b : ℝ, phase ξ t b ∂gaussianReal 0 t.toNNReal) =
      phase ξ t 0 * charFun (gaussianReal 0 t.toNNReal) (-ξ.1) := by
    rw [charFun_apply_real, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with b
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e, charFun_gaussianReal, Real.coe_toNNReal _ ht.le]
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma det (ξ : Space) (ε : ℝ) (he : 0 < ε) :
    deterministic ε ξ = ε / (ε ^ 2 + (radius ξ - ξ.2.2) ^ 2) := by
  unfold deterministic
  apply lap _ _ he
  intro t _
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma shift (ψ : Space → ℂ) (ξ : Space) (t b : ℝ) :
    Complex.exp ((t * radius ξ : ℝ) * Complex.I) *
      transform (fun x => ψ (x - (b, 0, t))) ξ = phase ξ t b * transform ψ ξ := by
  have : Measure.IsAddLeftInvariant (volume : Measure Space) := by
    constructor
    intro x
    exact ((measurePreserving_add_left volume x.1).prod
      ((measurePreserving_add_left volume x.2.1).prod (measurePreserving_add_left volume x.2.2))).map_eq
  unfold transform phase
  rw [← integral_add_left_eq_self _ ((b, 0, t) : Space), ← integral_const_mul,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [add_sub_cancel_left, Prod.fst_add, Prod.snd_add, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma bounds (a z r : ℝ) (ha : |a| ≤ 1) (hz : 1 ≤ z) (hr : r ≤ 1) (hp : 0 < r) :
    let d := radius (r, a * r, z) - z
    0 ≤ d ∧ d ≤ r ^ 2 ∧ r ^ 2 ≤ d * (2 * z + 1) := by
  let R := radius (r, a * r, z)
  have hs : R ^ 2 = r ^ 2 + (a*r)^2 + z^2 := Real.sq_sqrt (by positivity)
  have hn : 0 ≤ R := Real.sqrt_nonneg _
  have h : z ≤ R := by nlinarith [sq_nonneg (a*r)]
  have hs' : (a*r)^2 ≤ r^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [sq_abs a, abs_nonneg a])
  change 0 ≤ R - z ∧ R - z ≤ r^2 ∧ r^2 ≤ (R-z)*(2*z+1)
  have u : R-z ≤ r^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ R+z-2 by linarith)]
  exact ⟨by linarith, u, by nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1-(R-z) by nlinarith), sq_nonneg (a*r)]⟩

lemma lower (a z δ : ℝ) (ha : |a| ≤ 1) (hz : 1 ≤ z) (hp : 0 < δ) (hl : δ ≤ 1) :
    (2 / 5) * Real.log (1 / δ) ≤ ∫ r in δ..1, r * kernel (r, a * r, z) := by
  have pos : ∀ r ∈ Set.uIcc δ 1, 0 < r := by
    rw [Set.uIcc_of_le hl]
    exact fun _ h => hp.trans_le h.1
  let d := fun r : ℝ => radius (r, a*r, z) - z
  have cd : Continuous d := by unfold d radius; fun_prop
  let f := fun r : ℝ => r * ((r^2/2) / ((r^2/2)^2 + d r ^ 2))
  have eq : (∫ r in δ..1, r * kernel (r, a*r, z)) = ∫ r in δ..1, f r := by
    apply intervalIntegral.integral_congr
    intro r hr
    exact congrArg (r * ·) (ker (r, a*r, z) (pos r hr).ne')
  rw [eq, ← integral_inv (a := δ) (b := 1) (fun h => (pos 0 h).false),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hl
  · apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.mul (continuousOn_id.inv₀ fun r hr => (pos r hr).ne')
  · apply ContinuousOn.intervalIntegrable
    unfold f
    refine continuousOn_id.mul (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    intro r hr
    have := pos r hr
    positivity
  intro r hr
  have h := hp.trans_le hr.1
  obtain ⟨h0,h1,_⟩ := bounds a z r ha hz hr.2 h
  have hd : d r ^ 2 ≤ (r^2)^2 := pow_le_pow_left₀ h0 h1 2
  unfold f
  field_simp
  nlinarith

lemma upper (a z δ ε : ℝ) (ha : |a| ≤ 1) (hz : 1 ≤ z) (hp : 0 < δ)
    (hl : δ ≤ 1) (he : 0 < ε) :
    (∫ r in δ..1, r * deterministic ε (r, a * r, z)) ≤ 2 * z + 1 := by
  let c := 2*z+1
  have hc : 0 < c := by unfold c; linarith
  let d := fun r : ℝ => radius (r, a*r, z) - z
  have cd : Continuous d := by unfold d radius; fun_prop
  let g := fun r : ℝ => r * (ε / (ε^2 + (r^2/c)^2))
  have hg : IntervalIntegrable g volume δ 1 := by
    apply Continuous.intervalIntegrable
    unfold g
    fun_prop (disch := intros; positivity)
  simp_rw [det _ ε he]
  change (∫ r in δ..1, r * (ε / (ε^2 + d r ^ 2))) ≤ c
  apply le_trans (b := ∫ r in δ..1, g r)
  · apply intervalIntegral.integral_mono_on hl _ hg
    · intro r hr
      have h := hp.trans_le hr.1
      have hd : r^2/c ≤ d r := (div_le_iff₀ hc).mpr (bounds a z r ha hz hr.2 h).2.2
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left he.le (by positivity)
        (add_le_add_right (pow_le_pow_left₀ (by positivity) hd 2) _)) h.le
    · apply Continuous.intervalIntegrable
      fun_prop (disch := intros; positivity)
  let F := fun r : ℝ => c/2 * Real.arctan (r^2/(c*ε))
  have hf : ∀ r ∈ Set.uIcc δ 1, HasDerivAt F (g r) r := by
    intro r _
    convert ((((hasDerivAt_id' r).pow 2).div_const (c*ε)).arctan.const_mul (c/2)) using 1
    all_goals try rfl
    unfold g
    simp only [Pi.pow_apply]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf hg]
  unfold F
  rw [← mul_sub]
  have h1 := Real.arctan_lt_pi_div_two (1^2/(c*ε))
  have h2 := Real.arctan_nonneg.mpr (show 0 ≤ δ^2/(c*ε) by positivity)
  nlinarith [mul_le_mul_of_nonneg_left
    (show Real.arctan (1^2/(c*ε)) - Real.arctan (δ^2/(c*ε)) ≤ 2 by
      linarith [Real.pi_lt_four]) hc.le]

end OMA.Aux_mo_372018

open OMA.Aux_mo_372018

theorem OMA.solution : type_of% @OMA.S_mo_372018.main := by
  exact ⟨shift, ker, lower, upper⟩
