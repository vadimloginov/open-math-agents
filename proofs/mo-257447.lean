import OMAStatements.S_mo_257447
import Mathlib

-- Problem: mo-257447
-- Upstream: https://mathoverflow.net/questions/257447
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux257447

open MeasureTheory Set Filter Topology Polynomial

lemma zero_of_orth {W : ℝ} (hW : 0 < W) {v : ℝ → ℝ} (hv : ContinuousOn v (Icc (-W) W))
    (hm : ∀ q : ℝ[X], ∫ y in (-W)..W, q.eval y * v y = 0) :
    ∀ y ∈ Icc (-W) W, v y = 0 := by
  have hle : -W ≤ W := by linarith
  have hv' : ContinuousOn v (uIcc (-W) W) := by rwa [uIcc_of_le hle]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -W) (b := W)).exists_bound_of_continuousOn hv
  set I := ∫ y in (-W)..W, v y * v y with hI
  have key : ∀ ε > 0, |I| ≤ ε * M * (2 * W) := by
    intro ε hε
    obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn (-W) W v hv ε hε
    have h1 : I = ∫ y in (-W)..W, (v y - q.eval y) * v y := by
      have hint1 : IntervalIntegrable (fun y => v y * v y) volume (-W) W :=
        (hv'.mul hv').intervalIntegrable
      have hint2 : IntervalIntegrable (fun y => q.eval y * v y) volume (-W) W :=
        ((q.continuous.continuousOn).mul hv').intervalIntegrable
      simp_rw [sub_mul]
      rw [intervalIntegral.integral_sub hint1 hint2, hm q, sub_zero]
    rw [h1]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -W) (b := W)
      (C := ε * M) (f := fun y => (v y - q.eval y) * v y) (by
        intro x hx
        rw [uIoc_of_le hle] at hx
        have hx' : x ∈ Icc (-W) W := Ioc_subset_Icc_self hx
        rw [norm_mul]
        have h2 : ‖v x - q.eval x‖ ≤ ε := by
          rw [Real.norm_eq_abs, abs_sub_comm]; exact (hq x hx').le
        exact mul_le_mul h2 (hM x hx') (norm_nonneg _) hε.le)
    rw [Real.norm_eq_abs] at this
    calc _ ≤ ε * M * |W - -W| := this
      _ = ε * M * (2 * W) := by rw [abs_of_pos (by linarith)]; ring
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨by linarith, by linarith⟩)
  have hI0 : I = 0 := by
    by_contra hne
    have hpos : 0 < |I| := abs_pos.mpr hne
    set C := M * (2 * W) + 1 with hC
    have hCpos : 0 < C := by positivity
    have := key (|I| / (2 * C)) (by positivity)
    have h3 : |I| / (2 * C) * M * (2 * W) ≤ |I| / 2 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (-W) W)] fun y => v y * v y :=
    Eventually.of_forall fun y => mul_self_nonneg (v y)
  have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hle hnn
    (hv'.mul hv').intervalIntegrable).mp hI0
  have hae' : (fun y => v y * v y) =ᵐ[volume.restrict (Icc (-W) W)] 0 := by
    rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have heq := Measure.eqOn_Icc_of_ae_eq volume (by linarith : -W ≠ W) hae' (hv.mul hv)
    continuousOn_const
  intro y hy
  exact mul_self_eq_zero.mp (heq hy)

noncomputable def G (W : ℝ) (u : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∫ y in (-W)..W, (-y) ^ k * Real.exp (-(x * y)) * u y

lemma hasDerivAt_G {W : ℝ} (hW : 0 < W) {u : ℝ → ℝ} (hu : ContinuousOn u (Icc (-W) W))
    (k : ℕ) (x₀ : ℝ) : HasDerivAt (G W u k) (G W u (k+1) x₀) x₀ := by
  have hle : -W ≤ W := by linarith
  have hu' : ContinuousOn u (uIcc (-W) W) := by rwa [uIcc_of_le hle]
  have hcont : ∀ (j : ℕ) (x : ℝ),
      ContinuousOn (fun y => (-y) ^ j * Real.exp (-(x * y)) * u y) (uIcc (-W) W) := by
    intro j x
    exact ((continuous_neg.pow j).mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).neg))).continuousOn.mul hu'
  have hmeas : ∀ (j : ℕ) (x : ℝ), AEStronglyMeasurable
      (fun y => (-y) ^ j * Real.exp (-(x * y)) * u y) (volume.restrict (uIoc (-W) W)) := by
    intro j x
    exact ((hcont j x).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x y => (-y) ^ k * Real.exp (-(x * y)) * u y)
    (F' := fun x y => (-y) ^ (k+1) * Real.exp (-(x * y)) * u y)
    (x₀ := x₀) (s := Metric.ball x₀ 1)
    (bound := fun y => W ^ (k+1) * Real.exp ((|x₀| + 1) * W) * |u y|)
    (Metric.ball_mem_nhds x₀ one_pos)
    (Eventually.of_forall fun x => hmeas k x)
    ((hcont k x₀).intervalIntegrable)
    (hmeas (k+1) x₀)
    (by
      refine Eventually.of_forall fun t ht x hx => ?_
      rw [uIoc_of_le hle] at ht
      have hta : |t| ≤ W := abs_le.mpr ⟨ht.1.le, ht.2⟩
      have hx' : |x| ≤ |x₀| + 1 := by
        have h1 := Metric.mem_ball.mp hx
        rw [Real.dist_eq] at h1
        have h2 := abs_sub_abs_le_abs_sub x x₀
        linarith
      simp only [norm_mul, Real.norm_eq_abs, abs_pow, abs_neg, Real.abs_exp]
      gcongr
      calc -(x * t) ≤ |x * t| := neg_le_abs _
        _ = |x| * |t| := abs_mul _ _
        _ ≤ (|x₀| + 1) * W := mul_le_mul hx' hta (abs_nonneg _) (by positivity))
    ((continuousOn_const.mul hu'.abs).intervalIntegrable)
    (by
      refine Eventually.of_forall fun t _ x _ => ?_
      have hd : HasDerivAt (fun x : ℝ => -(x * t)) (-t) x := (hasDerivAt_mul_const t).neg
      have h := (hd.exp.const_mul ((-t) ^ k)).mul_const (u t)
      exact h.congr_deriv (by ring))
  exact this.2

lemma G_eq_poly {W : ℝ} (hW : 0 < W) {u : ℝ → ℝ} (hu : ContinuousOn u (Icc (-W) W)) (p : ℝ[X])
    (h0 : ∀ x ∈ Ioo (-1:ℝ) 1, G W u 0 x = p.eval x) :
    ∀ k : ℕ, ∀ x ∈ Ioo (-1:ℝ) 1, G W u k x = (derivative^[k] p).eval x := by
  intro k
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    intro x hx
    have hev : G W u k =ᶠ[𝓝 x] fun x => (derivative^[k] p).eval x :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) ih
    rw [← (hasDerivAt_G hW hu k x).deriv, hev.deriv_eq, Polynomial.deriv,
      Function.iterate_succ_apply']

lemma main_aux (W : ℝ) (hW : 0 < W) (g : ℝ → ℝ) (hg : ContinuousOn g (Icc (-W) W)) (p : ℝ[X])
    (hp : ∀ x ∈ Icc (-1 : ℝ) 1,
      p.eval x = ∫ y in (-W)..W, Real.exp (-(x * y)) / Real.cosh y * g y) :
    ∀ y ∈ Icc (-W) W, g y = 0 := by
  have hle : -W ≤ W := by linarith
  set u : ℝ → ℝ := fun y => g y / Real.cosh y with hu_def
  have hu : ContinuousOn u (Icc (-W) W) :=
    hg.div Real.continuous_cosh.continuousOn (fun y _ => (Real.cosh_pos y).ne')
  have hu' : ContinuousOn u (uIcc (-W) W) := by rwa [uIcc_of_le hle]
  have h0 : ∀ x ∈ Ioo (-1:ℝ) 1, G W u 0 x = p.eval x := by
    intro x hx
    rw [hp x (Ioo_subset_Icc_self hx), G]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [pow_zero, one_mul, hu_def]
    ring
  have hG := G_eq_poly hW hu p h0
  set N := p.natDegree + 1 with hN
  have hmom : ∀ j : ℕ, ∫ y in (-W)..W, y ^ (j + N) * u y = 0 := by
    intro j
    have h1 := hG (j + N) 0 ⟨by norm_num, by norm_num⟩
    rw [iterate_derivative_eq_zero (by omega), eval_zero, G] at h1
    have h2 : (fun y => (-y) ^ (j + N) * Real.exp (-(0 * y)) * u y) =
        fun y => (-1) ^ (j + N) * (y ^ (j + N) * u y) := by
      funext y
      rw [neg_pow, zero_mul, neg_zero, Real.exp_zero]
      ring
    rw [h2, intervalIntegral.integral_const_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (by norm_num))
  set v : ℝ → ℝ := fun y => y ^ N * u y with hv_def
  have hv : ContinuousOn v (Icc (-W) W) := (continuous_pow N).continuousOn.mul hu
  have horth : ∀ q : ℝ[X], ∫ y in (-W)..W, q.eval y * v y = 0 := by
    intro q
    have h3 : (fun y => q.eval y * v y) = fun y =>
        ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * (y ^ (i + N) * u y) := by
      funext y
      rw [eval_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hv_def]
      ring
    rw [h3, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [intervalIntegral.integral_const_mul, hmom i, mul_zero]
    · intro i _
      exact (continuousOn_const.mul ((continuous_pow _).continuousOn.mul hu')).intervalIntegrable
  have hv0 := zero_of_orth hW hv horth
  have hu0 : ∀ y ∈ Icc (-W) W, y ≠ 0 → u y = 0 := by
    intro y hy hy0
    have := hv0 y hy
    simp only [hv_def] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hy0)
  have hu00 : u 0 = 0 := by
    have hca : ContinuousAt u 0 := hu.continuousAt (Icc_mem_nhds (by linarith) hW)
    have ht : Tendsto u (𝓝[≠] 0) (𝓝 (u 0)) := hca.tendsto.mono_left nhdsWithin_le_nhds
    have hev : u =ᶠ[𝓝[≠] 0] fun _ => 0 := by
      have : Icc (-W) W ∈ 𝓝[≠] (0:ℝ) :=
        mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) hW)
      filter_upwards [this, self_mem_nhdsWithin] with y hy hy0
      exact hu0 y hy hy0
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' hev.symm)
  intro y hy
  have huy : u y = 0 := by
    by_cases hy0 : y = 0
    · rw [hy0]; exact hu00
    · exact hu0 y hy hy0
  have : g y = u y * Real.cosh y := by
    simp only [hu_def]; field_simp [(Real.cosh_pos y).ne']
  rw [this, huy, zero_mul]

end OMA.Aux257447

theorem OMA.solution : type_of% @OMA.S_mo_257447.main := by
  intro W hW g hg p hp
  exact OMA.Aux257447.main_aux W hW g hg p hp
