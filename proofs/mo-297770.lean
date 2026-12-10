import OMAStatements.S_mo_297770
import Mathlib

-- Problem: mo-297770
-- Upstream: https://mathoverflow.net/questions/297770
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_297770

open MeasureTheory Set Filter Polynomial Polynomial.Chebyshev
open scoped ENNReal NNReal Topology

private noncomputable def μ : Measure ℝ :=
  (ENNReal.ofReal Real.pi)⁻¹ • measureT

private theorem measureT_univ : measureT univ = ENNReal.ofReal Real.pi := by
  have h : (measureT univ).toReal = Real.pi := by
    simpa [integral_const, measureReal_def] using integral_eval_T_real_measureT_zero
  have hp : 0 < (measureT univ).toReal := h.symm ▸ Real.pi_pos
  rw [← h, ENNReal.ofReal_toReal (ENNReal.toReal_pos_iff.mp hp).2.ne]

private theorem μ_prob : IsProbabilityMeasure μ := by
  constructor
  rw [μ, Measure.smul_apply, smul_eq_mul, measureT_univ]
  exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top

private theorem μ_ac : μ ≪ volume := by
  unfold μ measureT
  exact ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans
    (withDensity_absolutelyContinuous _ _)).smul_left _

private theorem μ_support : μ (Icc (-1 : ℝ) 1)ᶜ = 0 := by
  rw [μ, Measure.smul_apply, measureT, Measure.restrict_apply measurableSet_Icc.compl]
  have h : (Icc (-1 : ℝ) 1)ᶜ ∩ Ioc (-1 : ℝ) 1 = ∅ :=
    Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_compl_left_iff_subset.mpr Ioc_subset_Icc_self)
  rw [h, measure_empty, smul_zero]

private theorem integral_μ (f : ℝ → ℝ) :
    ∫ x, f x ∂μ = Real.pi⁻¹ * ∫ x, f x ∂measureT := by
  rw [μ, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.pi_pos.le,
    smul_eq_mul]

private theorem integrable_μ {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ :=
  (integrable_measureT hf.continuousOn).smul_measure (ENNReal.inv_ne_top.mpr (by positivity))

private noncomputable def scale (n : ℕ) : ℝ :=
  if n = 0 then 1 else Real.sqrt 2

private theorem scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  split <;> positivity

private theorem scale_le (n : ℕ) : scale n ≤ 2 := by
  unfold scale
  split
  · norm_num
  · exact Real.sqrt_le_left (by norm_num) |>.mpr (by norm_num)

private noncomputable def φ (n : ℕ) : Polynomial ℝ :=
  C (scale n) * T ℝ n

private theorem φ_degree (n : ℕ) : (φ n).natDegree = n := by
  rw [φ, natDegree_C_mul (scale_pos n).ne', natDegree_T]
  simp

private theorem φ_orth (i j : ℕ) :
    ∫ x, (φ i).eval x * (φ j).eval x ∂μ = if i = j then 1 else 0 := by
  have hf (x : ℝ) : (φ i).eval x * (φ j).eval x =
      (scale i * scale j) * ((T ℝ i).eval x * (T ℝ j).eval x) := by
    simp only [φ, eval_mul, eval_C]
    ring
  simp_rw [hf]
  rw [integral_μ, integral_const_mul]
  by_cases hij : i = j
  · subst j
    by_cases hi : i = 0
    · subst i
      rw [if_pos rfl]
      simp [scale, measureReal_def, measureT_univ, ENNReal.toReal_ofReal Real.pi_pos.le, Real.pi_pos.ne']
    · rw [if_pos rfl, integral_T_real_mul_self_measureT_of_ne_zero hi]
      simp only [scale, if_neg hi]
      rw [← pow_two, Real.sq_sqrt (by norm_num)]
      field_simp
  · simp [hij, integral_eval_T_real_mul_eval_T_real_measureT_of_ne hij]

private noncomputable def coeff (g : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ x, g x * (φ n).eval x ∂μ

private noncomputable def projection (a : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, a i * (φ i).eval x

private theorem continuous_partial (a : ℕ → ℝ) (n : ℕ) : Continuous (projection a n) := by
  unfold projection
  fun_prop

private theorem coeff_sq_le_error {g : ℝ → ℝ} (hg : Continuous g) (n : ℕ) :
    coeff g n ^ 2 ≤ ∫ x, (g x - projection (coeff g) n x) ^ 2 ∂μ := by
  let a := coeff g n
  let h := fun x => g x - projection (coeff g) n x
  let b := fun x => (φ n).eval x
  have hc : Continuous h := hg.sub (continuous_partial _ _)
  have hb : Continuous b := by dsimp [b]; fun_prop
  have hcross : ∫ x, h x * b x ∂μ = a := by
    change ∫ x, (g x - projection (coeff g) n x) * b x ∂μ = a
    simp_rw [sub_mul]
    rw [integral_sub (f := fun x => g x * b x)
      (g := fun x => projection (coeff g) n x * b x)
      (integrable_μ (hg.mul hb)) (integrable_μ ((continuous_partial _ _).mul hb))]
    change a - (∫ x, projection (coeff g) n x * b x ∂μ) = a
    suffices (∫ x, projection (coeff g) n x * b x ∂μ) = 0 by rw [this, sub_zero]
    simp only [projection, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ (fun i _ => integrable_μ (by dsimp [b]; fun_prop))]
    apply Finset.sum_eq_zero
    intro i hi
    have hin : i ≠ n := (Finset.mem_range.mp hi).ne
    rw [integral_const_mul]
    simp [b, φ_orth, hin]
  have hnorm : ∫ x, b x ^ 2 ∂μ = 1 := by
    simp [b, pow_two, φ_orth]
  have hpoint (x : ℝ) : (h x - a * b x) ^ 2 =
      (h x ^ 2 - (2 * a) * (h x * b x)) + a ^ 2 * b x ^ 2 := by ring
  have hint : 0 ≤ ∫ x, (h x - a * b x) ^ 2 ∂μ :=
    integral_nonneg (fun x => sq_nonneg _)
  simp_rw [hpoint] at hint
  rw [integral_add (integrable_μ (by fun_prop)) (integrable_μ (by fun_prop)),
    integral_sub (integrable_μ (by fun_prop)) (integrable_μ (by fun_prop)),
    integral_const_mul, integral_const_mul, hcross, hnorm] at hint
  change a ^ 2 ≤ ∫ x, h x ^ 2 ∂μ
  linarith

private theorem chebyshev_bound {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : ‖z‖ ≤ t) (n : ℕ) :
    ‖(T ℂ n).eval z‖ ≤ (1 + 2 * t) ^ n := by
  let L : ℝ := 1 + 2 * t
  change _ ≤ L ^ n
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hstep : 2 * t * L + 1 ≤ L ^ 2 := by
    calc
      2 * t * L + 1 ≤ 2 * t * L + L := by linarith
      _ = L ^ 2 := by dsimp [L]; ring
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa [L] using (show ‖z‖ ≤ 1 + 2 * t by linarith)
  | more n hn hn1 =>
    have hrec : (T ℂ (↑(n + 2) : ℤ)).eval z =
        2 * z * (T ℂ (↑(n + 1) : ℤ)).eval z - (T ℂ n).eval z := by
      push_cast
      rw [T_add_two]
      simp
    rw [hrec]
    calc
      _ ≤ ‖2 * z * (T ℂ (↑(n + 1) : ℤ)).eval z‖ + ‖(T ℂ n).eval z‖ :=
        norm_sub_le _ _
      _ ≤ 2 * t * L ^ (n + 1) + L ^ n := by
        simp only [norm_mul, Complex.norm_ofNat]
        gcongr
      _ = L ^ n * (2 * t * L + 1) := by rw [pow_succ]; ring
      _ ≤ L ^ n * L ^ 2 := by gcongr
      _ = L ^ (n + 2) := (pow_add _ _ _).symm

private theorem analytic_projection {a : ℕ → ℝ} {M q t : ℝ}
    (hM : 0 ≤ M) (hq : 0 ≤ q) (ht : 0 < t) (hqt : q * (1 + 2 * t) < 1)
    (ha : ∀ n, |a n| ≤ M * q ^ n) :
    AnalyticAt ℝ (fun x => ∑' i, a i * (φ i).eval x) 0 ∧
      ContinuousOn (fun x => ∑' i, a i * (φ i).eval x) (Metric.ball (0 : ℝ) t) ∧
      ∀ x ∈ Metric.ball (0 : ℝ) t,
        Tendsto (fun n => projection a n x) atTop (𝓝 (∑' i, a i * (φ i).eval x)) := by
  let P (n : ℕ) := (φ n).map Complex.ofRealHom
  let F (n : ℕ) (z : ℂ) := (a n : ℂ) * (P n).eval z
  let B := Metric.ball (0 : ℂ) t
  have hsum : Summable (fun n : ℕ => (2 * M) * (q * (1 + 2 * t)) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hqt).mul_left _
  have hbound (n : ℕ) (z : ℂ) (hz : z ∈ B) :
      ‖F n z‖ ≤ (2 * M) * (q * (1 + 2 * t)) ^ n := by
    have hz' : ‖z‖ ≤ t := (mem_ball_zero_iff.mp hz).le
    have hT := chebyshev_bound ht.le hz' n
    have hP : (P n).eval z = (scale n : ℂ) * (T ℂ n).eval z := by
      simp [P, φ, Polynomial.map_mul, map_T]
    calc
      _ = |a n| * (scale n * ‖(T ℂ n).eval z‖) := by
        dsimp only [F]
        rw [hP]
        simp [Real.norm_eq_abs, abs_of_nonneg (scale_pos n).le]
      _ ≤ (M * q ^ n) * (2 * (1 + 2 * t) ^ n) := by
        exact mul_le_mul (ha n) (mul_le_mul (scale_le n) hT (norm_nonneg _) (by norm_num))
          (mul_nonneg (scale_pos n).le (norm_nonneg _)) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have hdiff : DifferentiableOn ℂ (fun z => ∑' n, F n z) B :=
    Complex.differentiableOn_tsum_of_summable_norm hsum
      (fun i => by dsimp only [F]; fun_prop) Metric.isOpen_ball hbound
  have hhol : AnalyticAt ℂ (fun z => ∑' n, F n z) 0 :=
    hdiff.analyticAt (Metric.ball_mem_nhds _ ht)
  have hF (n : ℕ) (x : ℝ) : F n (x : ℂ) = (↑(a n * (φ n).eval x) : ℂ) := by
    simp only [F, P, eval_map]
    change (a n : ℂ) * eval₂ Complex.ofRealHom (Complex.ofRealHom x) (φ n) = _
    rw [eval₂_at_apply]
    push_cast
    rfl
  have hreal (x : ℝ) (hx : x ∈ Metric.ball (0 : ℝ) t) :
      ∑' n, a n * (φ n).eval x = (∑' n, F n (x : ℂ)).re ∧
      Summable (fun n => a n * (φ n).eval x) := by
    have hx' : (x : ℂ) ∈ B := by
      simpa only [B, mem_ball_zero_iff, Complex.norm_real] using hx
    have hs := Summable.of_norm_bounded hsum (fun n => hbound n _ hx')
    have hr := hs.hasSum.map Complex.reCLM Complex.reCLM.continuous
    change HasSum (fun n => (F n (x : ℂ)).re) ((∑' n, F n (x : ℂ)).re) at hr
    have hr' : HasSum (fun n => a n * (φ n).eval x) ((∑' n, F n (x : ℂ)).re) := by
      simpa only [hF, Complex.ofReal_re] using hr
    exact ⟨hr'.tsum_eq, hr'.summable⟩
  constructor
  · have hh : AnalyticAt ℝ (fun x : ℝ => (∑' n, F n (x : ℂ)).re) 0 := by
      have hrestriction : AnalyticAt ℝ ((fun z => ∑' n, F n z) ∘ Complex.ofRealCLM) 0 :=
        (hhol.restrictScalars (𝕜 := ℝ)).comp_of_eq
          (Complex.ofRealCLM.analyticAt 0) (by simp)
      exact (Complex.reCLM.analyticAt _).comp hrestriction
    exact hh.congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Metric.ball _ _, Metric.ball_mem_nhds _ ht, fun x hx => (hreal x hx).1.symm⟩)
  · constructor
    · have hmaps : MapsTo Complex.ofRealCLM (Metric.ball (0 : ℝ) t) B := by
        intro x hx
        simpa only [B, mem_ball_zero_iff, Complex.ofRealCLM_apply, Complex.norm_real] using hx
      exact (Complex.reCLM.continuous.comp_continuousOn
        (hdiff.continuousOn.comp Complex.ofRealCLM.continuous.continuousOn hmaps)).congr
        (fun x hx => (hreal x hx).1)
    · intro x hx
      exact (hreal x hx).2.hasSum.tendsto_sum_nat

private theorem volume_restrict_ac {t : ℝ} (ht : t < 1) :
    volume.restrict (Metric.ball (0 : ℝ) t) ≪ μ.restrict (Metric.ball (0 : ℝ) t) := by
  let B := Metric.ball (0 : ℝ) t
  have hB : B ⊆ Ioo (-1 : ℝ) 1 := by
    intro x hx
    have habs : |x| < t := by simpa [B, mem_ball_zero_iff, Real.norm_eq_abs] using hx
    exact abs_lt.mp (habs.trans ht)
  let d (x : ℝ) : ℝ≥0∞ :=
    ENNReal.ofNNReal (.mk (√(1 - x ^ 2)⁻¹) (by positivity))
  have hd : Measurable d := by dsimp only [d]; fun_prop
  have hpos (x : ℝ) (hx : x ∈ B) : d x ≠ 0 := by
    have hx' := hB hx
    have hsq : 0 < 1 - x ^ 2 := by
      have hleft : 0 < x + 1 := by linarith [hx'.1]
      nlinarith [mul_pos (sub_pos.mpr hx'.2) hleft]
    apply ENNReal.coe_ne_zero.mpr
    apply NNReal.coe_ne_zero.mp
    change Real.sqrt ((1 - x ^ 2)⁻¹) ≠ 0
    exact (Real.sqrt_pos.mpr (inv_pos.mpr hsq)).ne'
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  change (μ.restrict B) s = 0 at hz
  rw [Measure.restrict_apply hs, μ, Measure.smul_apply, smul_eq_mul] at hz
  have hz' : measureT (s ∩ B) = 0 :=
    (mul_eq_zero.mp hz).resolve_left (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
  change (volume.withDensity d).restrict (Ioc (-1 : ℝ) 1) (s ∩ B) = 0 at hz'
  rw [Measure.restrict_apply (hs.inter Metric.isOpen_ball.measurableSet),
    Set.inter_eq_left.mpr (Set.inter_subset_right.trans (hB.trans Ioo_subset_Ioc_self)),
    withDensity_apply_eq_zero hd] at hz'
  rw [Measure.restrict_apply hs]
  apply measure_mono_null _ hz'
  exact fun x hx => ⟨hpos x hx.2, hx⟩

private theorem eqOn_of_error {g : ℝ → ℝ} (hg : Continuous g) {a : ℕ → ℝ} {t C q : ℝ}
    (ht : t < 1) (hq : 0 ≤ q) (hq' : q < 1)
    (herror : ∀ n, (∫ x, (g x - projection a n x) ^ 2 ∂μ) ≤ C * q ^ n)
    (hlim : ∀ x ∈ Metric.ball (0 : ℝ) t,
      Tendsto (fun n => projection a n x) atTop (𝓝 (∑' i, a i * (φ i).eval x)))
    (hcont : ContinuousOn (fun x => ∑' i, a i * (φ i).eval x) (Metric.ball (0 : ℝ) t)) :
    EqOn (fun x => ∑' i, a i * (φ i).eval x) g (Metric.ball (0 : ℝ) t) := by
  let B := Metric.ball (0 : ℝ) t
  let G (x : ℝ) := ∑' i, a i * (φ i).eval x
  let E (n : ℕ) (x : ℝ) := ENNReal.ofReal ((g x - projection a n x) ^ 2)
  let L (x : ℝ) := ENNReal.ofReal ((g x - G x) ^ 2)
  have he (n : ℕ) : Continuous (fun x => (g x - projection a n x) ^ 2) :=
    (hg.sub (continuous_partial a n)).pow 2
  have he' (n : ℕ) : Measurable (E n) :=
    ENNReal.continuous_ofReal.measurable.comp (he n).measurable
  have hpt : (fun x => liminf (fun n => E n x) atTop) =ᵐ[μ.restrict B] L := by
    filter_upwards [ae_restrict_mem (μ := μ) (s := B) Metric.isOpen_ball.measurableSet] with x hx
    have hx' : Tendsto (fun n => (g x - projection a n x) ^ 2) atTop
        (𝓝 ((g x - G x) ^ 2)) := (tendsto_const_nhds.sub (hlim x hx)).pow 2
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx').liminf_eq
  have hbound (n : ℕ) : (∫⁻ x, E n x ∂μ.restrict B) ≤ ENNReal.ofReal (C * q ^ n) := by
    calc
      _ ≤ ∫⁻ x, E n x ∂μ := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ENNReal.ofReal (∫ x, (g x - projection a n x) ^ 2 ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal (integrable_μ (he n))
          (Filter.Eventually.of_forall fun x => sq_nonneg _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (herror n)
  have hzero : Tendsto (fun n => ENNReal.ofReal (C * q ^ n)) atTop (𝓝 0) := by
    have hc : Tendsto (fun n => C * q ^ n) atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul C
    change Tendsto (ENNReal.ofReal ∘ fun n => C * q ^ n) atTop (𝓝 0)
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hc
  have hi : ∫⁻ x, L x ∂μ.restrict B = 0 := by
    apply le_antisymm _ bot_le
    rw [← lintegral_congr_ae hpt]
    calc
      _ ≤ liminf (fun n => ∫⁻ x, E n x ∂μ.restrict B) atTop := lintegral_liminf_le he'
      _ ≤ liminf (fun n => ENNReal.ofReal (C * q ^ n)) atTop :=
        Filter.liminf_le_liminf (Filter.Eventually.of_forall hbound)
      _ = 0 := hzero.liminf_eq
  have hm : Measurable G := Measurable.tsum (fun i => by fun_prop)
  have hL : Measurable L :=
    ENNReal.continuous_ofReal.measurable.comp ((hg.measurable.sub hm).pow_const 2)
  have hae : G =ᵐ[μ.restrict B] g := by
    filter_upwards [(lintegral_eq_zero_iff hL).mp hi] with x hx
    have hx' : (g x - G x) ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hx
    nlinarith
  exact Measure.eqOn_open_of_ae_eq ((volume_restrict_ac ht).ae_eq hae)
    Metric.isOpen_ball hcont hg.continuousOn

private theorem no_exponential_error {g : ℝ → ℝ} (hg : Continuous g)
    (hnonanalytic : ¬ AnalyticAt ℝ g 0) (C r : ℝ) (hr : 1 < r) :
    ¬ ∀ n : ℕ, (∫ x, (g x - projection (coeff g) n x) ^ 2 ∂μ) ≤ C * (1 / r) ^ n := by
  intro herror
  have hC : 0 ≤ C := by
    calc
      0 ≤ coeff g 0 ^ 2 := sq_nonneg _
      _ ≤ ∫ x, (g x - projection (coeff g) 0 x) ^ 2 ∂μ := coeff_sq_le_error hg 0
      _ ≤ C := by simpa using herror 0
  have hr0 : 0 < r := by linarith
  have hrpos : 0 < 1 / r := one_div_pos.mpr hr0
  have hrlt : 1 / r < 1 := (div_lt_iff₀ hr0).mpr (by simpa using hr)
  let q := Real.sqrt (1 / r)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hqlt : q < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by simpa using hrlt)
  let t := (1 - q) / 4
  have ht : 0 < t := by dsimp [t]; linarith
  have htlt : t < 1 := by dsimp [t]; linarith
  have hqt : q * (1 + 2 * t) < 1 := by
    have h1 : q * (1 + 2 * t) ≤ q + 2 * t := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hqlt.le) ht.le]
    have h2 : q + 2 * t < 1 := by dsimp [t]; linarith
    exact h1.trans_lt h2
  have hcoeff (n : ℕ) : |coeff g n| ≤ Real.sqrt C * q ^ n := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    have hsq : q ^ 2 = 1 / r := Real.sq_sqrt hrpos.le
    rw [mul_pow, Real.sq_sqrt hC, ← pow_mul, Nat.mul_comm n 2, pow_mul, hsq]
    exact (coeff_sq_le_error hg n).trans (herror n)
  obtain ⟨ha, hcont, hlim⟩ :=
    analytic_projection (Real.sqrt_nonneg C) hq ht hqt hcoeff
  have heq := eqOn_of_error hg htlt hrpos.le hrlt herror hlim hcont
  apply hnonanalytic
  exact ha.congr (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Metric.ball _ _, Metric.ball_mem_nhds _ ht, heq⟩)

private noncomputable def cutoff : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private noncomputable def witness (x : ℝ) : ℝ := cutoff x * expNegInvGlue x

private theorem witness_smooth (m : ℕ) : ContDiff ℝ m witness :=
  cutoff.contDiff.mul expNegInvGlue.contDiff

private theorem witness_not_analytic : ¬ AnalyticAt ℝ witness 0 := by
  intro ha
  apply expNegInvGlue.not_analyticAt_zero
  apply ha.congr
  filter_upwards [cutoff.eventuallyEq_one] with x hx
  simp [witness, hx]

end OMA.Aux_mo_297770

theorem OMA.solution : type_of% @OMA.S_mo_297770.main := by
  open OMA.Aux_mo_297770 in
  exact ⟨μ, φ, μ_prob, μ_ac, μ_support, φ_degree, φ_orth, witness, witness_smooth,
    no_exponential_error (witness_smooth 0).continuous witness_not_analytic⟩
