import OMAStatements.S_mo_322437
import Mathlib

-- Problem: mo-322437
-- Upstream: https://mathoverflow.net/questions/322437
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_322437
open OMA.S_mo_322437 Filter Topology Set

noncomputable def wave (x : ℝ) := x ^ 2 * Real.sin (1 / x)

lemma wave_zero : HasDerivAt wave 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h : Tendsto (fun t : ℝ => t * Real.sin (1 / t)) (𝓝[≠] 0) (𝓝 0) := by
    apply squeeze_zero_norm (a := fun t => ‖t‖)
    · intro t
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)
    · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ) (a := (0 : ℝ)))).norm
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  simp [wave, smul_eq_mul]
  field_simp

lemma wave_d (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt wave (2*x*Real.sin (1/x) - Real.cos (1/x)) x := by
  have h := (hasDerivAt_id' x).fun_pow 2
  have g := ((hasDerivAt_const x (1 : ℝ)).fun_div (hasDerivAt_id' x) hx).sin
  convert h.fun_mul g using 1
  all_goals try rfl
  norm_num
  field_simp
  ring

lemma chart_d (x : ℝ) {v : ℝ} (h : HasDerivAt wave v x) :
    HasDerivAt d1ChartMap
      (1 + 1/10 * ((v*(1+x^2) - wave x * (2*x))/(1+x^2)^2)) x := by
  have he : d1ChartMap = fun t => t + 1/10 * (wave t / (1+t^2)) := by
    funext t
    unfold d1ChartMap wave
    ring
  rw [he]
  have g := ((hasDerivAt_id' x).fun_pow 2).const_add 1
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using (hasDerivAt_id' x).fun_add ((h.fun_div g (by dsimp; positivity)).const_mul (1/10))

lemma bad_d (x : ℝ) {v : ℝ} (h : HasDerivAt wave v x) :
    HasDerivAt d1NonInjMap (1 + 2*v) x := by
  unfold d1NonInjMap
  simpa [wave, mul_assoc] using (hasDerivAt_id' x).fun_add (h.const_mul 2)

lemma wave_diff : Differentiable ℝ wave := by
  intro x
  by_cases hx : x = 0
  · subst x; exact wave_zero.differentiableAt
  exact (wave_d x hx).differentiableAt

lemma chart_diff : Differentiable ℝ d1ChartMap :=
  fun x => (chart_d x (wave_diff x).hasDerivAt).differentiableAt

lemma chart_zero : deriv d1ChartMap 0 = 1 := by
  simpa [wave] using (chart_d 0 wave_zero).deriv

lemma chart_pos (x : ℝ) : 0 < deriv d1ChartMap x := by
  by_cases hx : x = 0
  · rw [hx, chart_zero]; norm_num
  rw [(chart_d x (wave_d x hx)).deriv]
  unfold wave
  have hs : 2*x*Real.sin (1/x) ≥ -(1+x^2) := by
    nlinarith [sq_nonneg (x + Real.sin (1/x)), Real.sin_sq_add_cos_sq (1/x),
      sq_nonneg (Real.cos (1/x))]
  have hc := mul_le_mul_of_nonneg_right (Real.cos_le_one (1/x))
    (show 0 ≤ 1+x^2 by positivity)
  have hd : 0 < 1+x^2 := by positivity
  field_simp
  nlinarith [sq_nonneg (x^2)]

lemma oscillation (s : Set ℝ) (hs : s ∈ 𝓝 0) :
    ∃ x ∈ s, x ≠ 0 ∧ Real.sin (1/x) = 0 ∧ Real.cos (1/x) = 1 := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
    (show 0 < 2 * Real.pi by positivity)
  obtain ⟨n, hn, hp⟩ := (((tendsto_inv_atTop_zero.comp ht).eventually_mem hs).and
    (ht.eventually (eventually_gt_atTop 0))).exists
  refine ⟨(n * (2 * Real.pi) : ℝ)⁻¹, hn, inv_ne_zero hp.ne', ?_⟩
  rw [one_div, inv_inv, Real.cos_nat_mul_two_pi]
  refine ⟨?_, rfl⟩
  have h := Real.sin_sq_add_cos_sq (n * (2 * Real.pi))
  rw [Real.cos_nat_mul_two_pi] at h
  nlinarith

lemma discontinuous : ¬ Continuous (deriv d1ChartMap) := by
  intro h
  have hn : {x : ℝ | 19/20 < deriv d1ChartMap x} ∈ 𝓝 0 :=
    h.continuousAt.eventually (lt_mem_nhds (by rw [chart_zero]; norm_num))
  obtain ⟨x, ⟨hx, hx'⟩, hne, hs, hc⟩ := oscillation _
    (inter_mem hn (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one))
  change 19/20 < deriv d1ChartMap x at hx
  rw [(chart_d x (wave_d x hne)).deriv, wave, hs, hc] at hx
  have hd : 0 < 1+x^2 := by positivity
  field_simp at hx
  have h2 : x^2 < 1 := by nlinarith [hx'.1, hx'.2]
  nlinarith [mul_pos (sub_pos.mpr h2) hd]

lemma surj : Function.Surjective d1ChartMap := by
  have hb (x : ℝ) : |d1ChartMap x - x| ≤ 1 := by
    unfold d1ChartMap
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity : 0 ≤
      (1/10 : ℝ) * (x^2 / (1+x^2)))]
    apply le_trans (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _))
    have h : x^2 / (1+x^2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  intro y
  obtain ⟨x, _, he⟩ := intermediate_value_Icc (show y-1 ≤ y+1 by linarith)
    chart_diff.continuous.continuousOn (show y ∈ Icc _ _ from
      ⟨by linarith [(abs_le.mp (hb (y-1))).2], by linarith [(abs_le.mp (hb (y+1))).1]⟩)
  exact ⟨x, he⟩

lemma failure (ε : ℝ) (he : 0 < ε) : ¬ InjOn d1NonInjMap (Ioo (-ε) ε) := by
  intro hi
  have hd : Differentiable ℝ d1NonInjMap :=
    fun x => (bad_d x (wave_diff x).hasDerivAt).differentiableAt
  have hn := Ioo_mem_nhds (neg_neg_of_pos he) he
  rcases hd.continuous.continuousOn.strictMonoOn_of_injOn_Ioo
      (neg_lt_self he) hi with hm | ha
  · obtain ⟨x, hx, hne, hs, hc⟩ := oscillation _ hn
    have hh := hm.monotoneOn.derivWithin_nonneg (x := x)
    rw [derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx),
      (bad_d x (wave_d x hne)).deriv, hs, hc] at hh
    norm_num at hh
  · have hh := ha.antitoneOn.derivWithin_nonpos (x := 0)
    rw [derivWithin_of_mem_nhds hn, (bad_d 0 wave_zero).deriv] at hh
    norm_num at hh

end OMA.Aux_mo_322437

open OMA.S_mo_322437 OMA.Aux_mo_322437 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_322437.main := by
  refine ⟨?_, ⟨fun x => (bad_d x (wave_diff x).hasDerivAt).differentiableAt,
    by simpa using bad_d 0 wave_zero, failure⟩, ?_, ?_⟩
  · let φ := (StrictMono.orderIsoOfSurjective d1ChartMap
      (strictMono_of_deriv_pos chart_pos) surj).toHomeomorph
    have hi (y : ℝ) : HasDerivAt φ.symm (deriv d1ChartMap (φ.symm y))⁻¹ y :=
      HasDerivAt.of_local_left_inverse φ.symm.continuous.continuousAt
        (chart_diff (φ.symm y)).hasDerivAt (chart_pos _).ne'
        (Eventually.of_forall φ.apply_symm_apply)
    refine ⟨φ, fun _ => rfl, chart_diff, fun y => (hi y).differentiableAt,
      fun h => discontinuous (h.continuous_deriv le_rfl), ?_⟩
    intro h
    apply discontinuous
    have eq : deriv φ.symm ∘ φ = (deriv d1ChartMap)⁻¹ := by
      funext x
      rw [Function.comp_apply, (hi _).deriv, φ.symm_apply_apply]
      rfl
    have hc := (h.continuous_deriv le_rfl).comp φ.continuous
    rw [eq] at hc
    simpa using hc.inv₀ (fun x => inv_ne_zero (chart_pos x).ne')
  · intro h
    apply discontinuous
    simpa [Function.comp_def] using h.snd.comp
      (continuous_id.prodMk (continuous_const (y := (1 : ℝ))))
  · intro E _ _ F _ _ k hk f hf
    apply contDiff_iff_continuous_differentiable.mpr
    constructor
    · intro m hm
      have : m ≤ k - 1 := by exact_mod_cast hm
      exact (hf m (by omega)).continuous
    · intro m hm
      have : m < k - 1 := by exact_mod_cast hm
      exact hf m (by omega)
