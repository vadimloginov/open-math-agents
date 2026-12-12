import OMAStatements.S_mo_510832
import Mathlib

-- Problem: mo-510832
-- Upstream: https://mathoverflow.net/questions/510832
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_510832
open OMA.S_mo_510832 Complex Filter intervalIntegral

noncomputable def wave (d u : ℝ) := exp (I * d * (u : ℂ))

lemma avg (d : ℝ) :
    Tendsto (fun T : ℝ => ((2*T : ℝ) : ℂ)⁻¹ * ∫ u in (-T)..T, wave d u)
      atTop (nhds (if d = 0 then 1 else 0)) := by
  split
  next hd =>
    subst d
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simp [wave, real_smul, sub_neg_eq_add, ← two_mul]
    field_simp [show (T : ℂ) ≠ 0 by exact_mod_cast hT.ne']
  next hd =>
    have hn : I * (d : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hd)
    have hw (u : ℝ) : ‖wave d u‖ = 1 := by simp [wave, norm_exp]
    have hi (T : ℝ) : (∫ u in (-T)..T, wave d u) =
        wave d T / (I*d) - wave d (-T) / (I*d) := by
      apply integral_eq_sub_of_hasDerivAt (f := fun u => wave d u / (I*d))
      · intro u _
        convert ((((hasDerivAt_id' u).ofReal_comp.const_mul (I*d)).cexp).div_const
          (I*d)) using 1
        all_goals first | rfl | simp [wave, mul_div_cancel_right₀ _ hn]
      · unfold wave
        exact Continuous.intervalIntegrable (by fun_prop) _ _
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun T : ℝ => (2*T)⁻¹ * (1 / ‖I*d‖ + 1 / ‖I*d‖))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [norm_mul, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), hi]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (norm_sub_le _ _).trans (by simp [hw])
    · simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num))).mul_const
          (1 / ‖I*d‖ + 1 / ‖I*d‖)

lemma substLog {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : ContinuousOn f (Set.uIcc a b)) :
    (∫ u in Real.log a..Real.log b, f (Real.exp u)) =
    ∫ x in a..b, x⁻¹ • f x := by
  have hp : ∀ x ∈ Set.uIcc a b, 0 < x := fun _ hx => (lt_min ha hb).trans_le hx.1
  have hc : ContinuousOn (fun u => f (Real.exp u)) (Real.log '' Set.uIcc a b) := by
    apply hf.comp Real.continuous_exp.continuousOn
    rintro _ ⟨x,hx,rfl⟩
    rwa [Real.exp_log (hp x hx)]
  rw [← integral_deriv_smul_comp' (f' := fun x => x⁻¹)
    (fun x hx => Real.hasDerivAt_log (hp x hx).ne')
    (continuousOn_id.inv₀ fun x hx => (hp x hx).ne') hc]
  apply integral_congr
  intro x hx
  simp [Real.exp_log (hp x hx)]

noncomputable def coeff (τ a b : ℝ) :=
  wave a τ / ((1/2 + I*a)*(1/2 - I*b))

lemma expandSum (S : Finset ℝ) (τ u : ℝ) :
    explicitSum S (u+τ) * starRingEnd ℂ (explicitSum S u) =
    ∑ a ∈ S, ∑ b ∈ S, coeff τ a b * wave (a-b) u := by
  simp only [explicitSum, map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [coeff, wave, map_div₀, map_add, map_one, map_ofNat, map_mul, conj_I,
    conj_ofReal, ← exp_conj, ofReal_add, ofReal_sub]
  rw [div_mul_div_comm, div_mul_eq_mul_div, ← exp_add, ← exp_add]
  ring_nf

lemma corr (S : Finset ℝ) (τ : ℝ) :
    Tendsto (fun T => autocorr (explicitSum S) T τ) atTop
      (nhds (∑ a ∈ S, wave a τ / (1/4 + (a : ℂ)^2))) := by
  have he (T : ℝ) : autocorr (explicitSum S) T τ =
      ∑ a ∈ S, ∑ b ∈ S, coeff τ a b *
        (((2*T : ℝ) : ℂ)⁻¹ * ∫ u in (-T)..T, wave (a-b) u) := by
    unfold autocorr
    simp only [expandSum]
    rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [intervalIntegral.integral_const_mul, mul_left_comm]
      · intro b _
        unfold wave
        exact Continuous.intervalIntegrable (by fun_prop) _ _
    · intro a _
      unfold wave
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  simp only [he]
  apply tendsto_finsetSum
  intro a ha
  have h := tendsto_finsetSum S fun b _ => (avg (a-b)).const_mul (coeff τ a b)
  convert h using 2
  rw [Finset.sum_eq_single_of_mem a ha]
  · simp only [sub_self, if_true, mul_one, coeff]
    rw [show (1/2 + I*a)*(1/2 - I*a) = 1/4 + (a : ℂ)^2 by
      linear_combination -(a : ℂ)^2 * I_sq]
  · intro b _ hb
    simp [sub_ne_zero.mpr (Ne.symm hb)]

lemma sqrtExp {x : ℝ} (hx : 0 < x) :
    (Real.sqrt x : ℂ) = exp ((Real.log x : ℂ) * (1/2)) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, ofReal_exp]
  push_cast
  rfl

lemma modeNorm (α γ u : ℝ) :
    ‖critMode α γ u‖ = Real.exp ((1/2 - α)*u) := by
  simp [critMode, norm_exp]

end OMA.Aux_mo_510832

open OMA.Aux_mo_510832 OMA.S_mo_510832 Complex intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_510832.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, corr⟩
  · intro x γ hx
    rw [cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← ofReal_log hx.le,
      sqrtExp hx, ← exp_sub]
    congr 1
    ring
  · intro α γ
    have h : (∃ M : ℝ, ∀ u : ℝ, ‖critMode α γ u‖ ≤ M) → α = 1/2 := by
      rintro ⟨M,hM⟩
      by_contra hn
      specialize hM (M / (1/2 - α))
      rw [modeNorm, mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hn))] at hM
      linarith [Real.add_one_le_exp M]
    exact ⟨⟨fun H => h ⟨1, fun u => (H u).le⟩, by rintro rfl; simp [modeNorm]⟩,
      h, by rintro rfl; exact ⟨1, by simp [modeNorm]⟩⟩
  · intro f a b ha hb hf
    rw [substLog f ha hb hf]
    simp [div_eq_mul_inv, mul_comm]
  · intro g t a b ha hb hg
    let f := fun x : ℝ => g x / (Real.sqrt x : ℂ) * exp (-I * t * (Real.log x : ℂ))
    have hp : ∀ x ∈ Set.uIcc a b, 0 < x := fun _ hx => (lt_min ha hb).trans_le hx.1
    have hf : ContinuousOn f (Set.uIcc a b) := by
      unfold f
      apply ContinuousOn.mul
      · exact hg.div (by fun_prop) fun x hx => by
          exact_mod_cast (Real.sqrt_pos.2 (hp x hx)).ne'
      · have hl := continuousOn_id.log (s := Set.uIcc a b) (fun x hx => (hp x hx).ne')
        change ContinuousOn Real.log _ at hl
        fun_prop
    refine Eq.trans ?_ ((substLog f ha hb hf).trans ?_)
    · apply integral_congr
      intro u _
      simp [f]
    · apply integral_congr
      intro x hx
      have h := hp x hx
      dsimp only
      rw [cpow_def_of_ne_zero (by exact_mod_cast h.ne'), ← ofReal_log h.le,
        real_smul, ofReal_inv]
      unfold f
      rw [sqrtExp h, show (Real.log x : ℂ) * (-(1/2) - I*t) =
        -I*t*(Real.log x : ℂ) - (Real.log x : ℂ)*(1/2) by ring, exp_sub]
      ring
  · intro x γ hx
    convert (((Real.hasDerivAt_log hx.ne').ofReal_comp.const_mul (I*γ)).cexp) using 1
    rw [ofReal_inv, div_eq_mul_inv, mul_comm]
