import OMAStatements.S_mo_497566
import Mathlib

-- Problem: mo-497566
-- Upstream: https://mathoverflow.net/questions/497566
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_497566

open Metric

private noncomputable def ballAverage (μ : Measure ℝ) (r x : ℝ) : ℝ≥0∞ :=
  μ (ball x r) / ENNReal.ofReal (2 * r)

private theorem measurable_ballPairs (r : ℝ) :
    MeasurableSet {p : ℝ × ℝ | dist p.1 p.2 < r} :=
  measurableSet_lt (by fun_prop) measurable_const

private theorem measurable_average {Ω : Type} [MeasurableSpace Ω] (κ : Kernel Ω ℝ)
    (hκ : ∀ ω, IsFiniteMeasure (κ ω)) (r : ℝ) :
    Measurable (fun p : Ω × ℝ => ballAverage (κ p.1) r p.2) := by
  let κ' := κ.comap Prod.fst (measurable_fst : Measurable (Prod.fst : Ω × ℝ → Ω))
  have hm : MeasurableSet {p : (Ω × ℝ) × ℝ | dist p.1.2 p.2 < r} :=
    (measurable_fst.snd.prodMk measurable_snd) (measurable_ballPairs r)
  have he (p : Ω × ℝ) :
      Prod.mk p ⁻¹' {p : (Ω × ℝ) × ℝ | dist p.1.2 p.2 < r} = ball p.2 r := by
    ext x
    simp [dist_comm, Metric.mem_ball]
  have h := Kernel.measurable_kernel_prodMk_left_of_finite (κ := κ') hm
    (fun p => by simpa [κ', Kernel.comap_apply] using hκ p.1)
  simp only [he, κ', Kernel.comap_apply] at h
  exact h.div_const _

private theorem measurable_average_fixed (μ : Measure ℝ) [IsFiniteMeasure μ] (r : ℝ) :
    Measurable (ballAverage μ r) := by
  have he (x : ℝ) : Prod.mk x ⁻¹' {p : ℝ × ℝ | dist p.1 p.2 < r} = ball x r := by
    ext y
    simp [dist_comm, Metric.mem_ball]
  have h := measurable_measure_prodMk_left (ν := μ) (measurable_ballPairs r)
  simp only [he] at h
  exact h.div_const _

-- Every ball centered in K is contained in its thickening. Tonelli counts its full volume.
private theorem compact_le_average (μ : Measure ℝ) [IsFiniteMeasure μ]
    {K : Set ℝ} (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    μ K ≤ ∫⁻ x in cthickening r K, ballAverage μ r x := by
  let T := cthickening r K
  let d := ENNReal.ofReal (2 * r)
  have hd : d ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  let F : ℝ × ℝ → ℝ≥0∞ :=
    {p : ℝ × ℝ | dist p.1 p.2 < r}.indicator (fun _ => d⁻¹)
  have hF : Measurable F := measurable_const.indicator (measurable_ballPairs r)
  have hleft (x : ℝ) : (∫⁻ y, F (x, y) ∂(μ.restrict K)) =
      (μ.restrict K) (ball x r) / d := by
    have h : (fun y => F (x, y)) = (ball x r).indicator (fun _ => d⁻¹) := by
      ext y
      simp only [F, indicator, mem_ofPred_eq, mem_ball, dist_comm x y]
    rw [h, lintegral_indicator_const measurableSet_ball, div_eq_mul_inv, mul_comm]
  have hright (y : ℝ) (hy : y ∈ K) : (∫⁻ x, F (x, y) ∂(volume.restrict T)) = 1 := by
    have h : (fun x => F (x, y)) = (ball y r).indicator (fun _ => d⁻¹) := by
      ext x
      rfl
    have hsub : ball y r ⊆ T :=
      (ball_subset_thickening hy r).trans (thickening_subset_cthickening _ _)
    rw [h, lintegral_indicator_const measurableSet_ball, Measure.restrict_apply measurableSet_ball,
      inter_eq_left.mpr hsub, Real.volume_ball]
    exact ENNReal.inv_mul_cancel hd ENNReal.ofReal_ne_top
  calc
    μ K = ∫⁻ _ : ℝ, 1 ∂(μ.restrict K) := by simp
    _ = ∫⁻ y, ∫⁻ x, F (x, y) ∂(volume.restrict T) ∂(μ.restrict K) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
      exact (hright y hy).symm
    _ = ∫⁻ x, ∫⁻ y, F (x, y) ∂(μ.restrict K) ∂(volume.restrict T) :=
      (lintegral_lintegral_swap (μ := volume.restrict T) (ν := μ.restrict K)
        (f := fun x y => F (x, y))
        hF.aemeasurable).symm
    _ ≤ ∫⁻ x in T, ballAverage μ r x := by
      apply lintegral_mono
      intro x
      change (∫⁻ y, F (x, y) ∂(μ.restrict K)) ≤ ballAverage μ r x
      rw [hleft]
      exact ENNReal.div_le_div_right (Measure.restrict_le_self (s := K) (μ := μ) (ball x r)) _

private theorem compact_le_energy (μ : Measure ℝ) [IsFiniteMeasure μ]
    {K S : Set ℝ} (hK : IsCompact K) {r : ℝ} (hr : 0 < r)
    (hsub : cthickening r K ⊆ S) :
    μ K ≤ (∫⁻ x in S, ballAverage μ r x ^ 2) ^ (1 / 2 : ℝ) *
      volume (cthickening r K) ^ (1 / 2 : ℝ) := by
  let T := cthickening r K
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict T)
    Real.HolderConjugate.two_two (measurable_average_fixed μ r).aemeasurable
    (g := fun _ => 1) measurable_const.aemeasurable
  simp only [Pi.mul_apply, mul_one, ENNReal.rpow_two, one_pow, lintegral_const, one_mul,
    Measure.restrict_apply_univ] at hHolder
  exact (compact_le_average μ hK hr).trans
    (hHolder.trans (mul_le_mul_left
      (ENNReal.rpow_le_rpow (lintegral_mono_set hsub) (by norm_num : (0 : ℝ) ≤ 1 / 2)) _))

private noncomputable def radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem radius_pos (n : ℕ) : 0 < radius n := by
  unfold radius
  positivity

private theorem radius_le_one (n : ℕ) : radius n ≤ 1 := by
  unfold radius
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact (div_le_one (by positivity)).mpr (by linarith)

private theorem radius_tendsto : Tendsto radius atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem ac_of_local_energy (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h : ∀ R : ℕ, liminf (fun n => ∫⁻ x in ball (0 : ℝ) R,
      ballAverage μ (radius n) x ^ 2) atTop < ⊤) :
    μ ≪ volume := by
  have hzero (K : Set ℝ) (hK : IsCompact K) (hnull : volume K = 0) : μ K = 0 := by
    obtain ⟨R, hR⟩ := (isBounded_iff_subset_ball (0 : ℝ)).mp (hK.isBounded.cthickening (δ := 1))
    obtain ⟨N, hN⟩ := exists_nat_gt R
    let E : ℕ → ℝ≥0∞ := fun n => ∫⁻ x in ball (0 : ℝ) N, ballAverage μ (radius n) x ^ 2
    obtain ⟨C, hC, hCt⟩ := exists_between (h N)
    -- The energy bound holds along arbitrarily small radii.
    have hfreq : ∃ᶠ n in atTop, E n < C := frequently_lt_of_liminf_lt (by isBoundedDefault) hC
    have hlim : Tendsto (fun n => volume (cthickening (radius n) K)) atTop (𝓝 0) := by
      rw [← hnull]
      exact (tendsto_measure_cthickening_of_isCompact hK).comp radius_tendsto
    have hlim' : Tendsto (fun n => C ^ (1 / 2 : ℝ) *
        volume (cthickening (radius n) K) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have hp := (ENNReal.continuous_rpow_const (y := 1 / 2)).continuousAt.tendsto.comp hlim
      have hp0 : Tendsto (fun n => volume (cthickening (radius n) K) ^ (1 / 2 : ℝ))
          atTop (𝓝 0) := by
        simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using hp
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := C ^ (1 / 2 : ℝ)) hp0
        (Or.inr (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hCt.ne).ne)
    by_contra hn
    have hsmall := Tendsto.eventually_lt_const (pos_iff_ne_zero.mpr hn) hlim'
    obtain ⟨n, hnC, hnK⟩ := (hfreq.and_eventually hsmall).exists
    have hsub : cthickening (radius n) K ⊆ ball (0 : ℝ) N :=
      (cthickening_mono (radius_le_one n) K).trans (hR.trans (ball_subset_ball hN.le))
    exact (not_lt_of_ge ((compact_le_energy μ hK (radius_pos n) hsub).trans
      (mul_le_mul_left (ENNReal.rpow_le_rpow hnC.le (by norm_num)) _))) hnK
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hs0
  by_contra hn
  obtain ⟨K, hKs, hK, hlt⟩ := hs.exists_isCompact_lt_add (measure_ne_top μ s) hn
  have hk0 : volume K = 0 := measure_mono_null hKs hs0
  simp [hzero K hK hk0] at hlt

private theorem average_square_bound {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (κ : Kernel Ω ℝ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (∫⁻ ω, ballAverage (κ ω) r x ^ 2 ∂P) ≤
      (∫⁻ ω, κ ω (Ioc (x - r) (x - r + 2 * r)) *
        κ ω (Ioc (x - r) (x - r + 2 * r)) ∂P) / ENNReal.ofReal ((2 * r) ^ 2) := by
  let I := Ioc (x - r) (x - r + 2 * r)
  have hsub : ball x r ⊆ I := by
    have he : x - r + 2 * r = x + r := by ring
    rw [Real.ball_eq_Ioo]
    change Ioo (x - r) (x + r) ⊆ Ioc (x - r) (x - r + 2 * r)
    rw [he]
    exact Ioo_subset_Ioc_self
  have hpow (z : ℝ≥0∞) :
      (z / ENNReal.ofReal (2 * r)) ^ 2 = z ^ 2 * (ENNReal.ofReal ((2 * r) ^ 2))⁻¹ := by
    rw [div_eq_mul_inv, mul_pow, ENNReal.ofReal_pow (by positivity), ENNReal.inv_pow]
  calc
    (∫⁻ ω, ballAverage (κ ω) r x ^ 2 ∂P) ≤ ∫⁻ ω, (κ ω I / ENNReal.ofReal (2 * r)) ^ 2 ∂P := by
      apply lintegral_mono
      intro ω
      exact pow_le_pow_left' (ENNReal.div_le_div_right (measure_mono hsub) _) 2
    _ = _ := by
      simp only [hpow]
      rw [lintegral_mul_const _ ((Kernel.measurable_coe κ measurableSet_Ioc).pow_const 2)]
      simp only [div_eq_mul_inv, pow_two]

private theorem ae_local_energy {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (κ : Kernel Ω ℝ) (hκ : ∀ ω, IsFiniteMeasure (κ ω))
    {C : ℝ≥0∞} (hC : C < ⊤)
    (h : ∀ᶠ n in atTop, ∀ x : ℝ, (∫⁻ ω, ballAverage (κ ω) (radius n) x ^ 2 ∂P) ≤ C) :
    ∀ᵐ ω ∂P, ∀ R : ℕ, liminf (fun n => ∫⁻ x in ball (0 : ℝ) R,
      ballAverage (κ ω) (radius n) x ^ 2) atTop < ⊤ := by
  apply ae_all_iff.mpr
  intro R
  let ν : Measure ℝ := volume.restrict (ball (0 : ℝ) R)
  let F : ℕ → Ω × ℝ → ℝ≥0∞ := fun n p => ballAverage (κ p.1) (radius n) p.2 ^ 2
  have hF (n : ℕ) : Measurable (F n) := (measurable_average κ hκ (radius n)).pow_const 2
  let E : ℕ → Ω → ℝ≥0∞ := fun n ω => ∫⁻ x, F n (ω, x) ∂ν
  have hE (n : ℕ) : Measurable (E n) := (hF n).lintegral_prod_right'
  have hb : ∀ᶠ n in atTop, (∫⁻ ω, E n ω ∂P) ≤ C * ν univ := by
    filter_upwards [h] with n hn
    calc
      (∫⁻ ω, E n ω ∂P) = ∫⁻ x, ∫⁻ ω, F n (ω, x) ∂P ∂ν :=
        lintegral_lintegral_swap (f := fun ω x => F n (ω, x)) (hF n).aemeasurable
      _ ≤ ∫⁻ _ : ℝ, C ∂ν := lintegral_mono hn
      _ = C * ν univ := lintegral_const C
  have hFatou := lintegral_liminf_le (μ := P) (u := atTop) hE
  have hν : ν univ < ⊤ := by
    simp only [ν, Measure.restrict_apply_univ, Real.volume_ball]
    exact ENNReal.ofReal_lt_top
  have hlim : liminf (fun n => ∫⁻ ω, E n ω ∂P) atTop ≤ C * ν univ :=
    le_trans liminf_le_limsup (limsup_le_of_le (by isBoundedDefault) hb)
  have hf : (∫⁻ ω, liminf (fun n => E n ω) atTop ∂P) < ⊤ :=
    (hFatou.trans hlim).trans_lt (ENNReal.mul_lt_top hC hν)
  exact ae_lt_top (Measurable.liminf hE) hf.ne

end OMA.Aux_mo_497566

open OMA.Aux_mo_497566 in
theorem OMA.solution : type_of% @OMA.S_mo_497566.main := by
  classical
  intro Ω _ P _ κ hmean hlim
  have hmass : Measurable (fun ω => κ ω univ) := Kernel.measurable_coe κ MeasurableSet.univ
  have hfinite : ∀ᵐ ω ∂P, κ ω univ < ⊤ := by
    refine ae_lt_top hmass ?_
    rw [hmean univ MeasurableSet.univ, measure_univ]
    exact ENNReal.one_ne_top
  -- Replace the kernel by zero on the null set of infinite measures.
  let A : Set Ω := {ω | κ ω univ < ⊤}
  have hA : MeasurableSet A := measurableSet_lt hmass measurable_const
  let η := Kernel.piecewise hA κ 0
  have hη (ω : Ω) : IsFiniteMeasure (η ω) := by
    simp only [η, Kernel.piecewise_apply]
    split_ifs with hω
    · exact ⟨hω⟩
    · simpa only [zero_apply] using (inferInstance : IsFiniteMeasure (0 : Measure ℝ))
  have hη_le (ω : Ω) : η ω ≤ κ ω := by
    simp only [η, Kernel.piecewise_apply]
    split_ifs
    · exact le_rfl
    · rw [zero_apply]
      exact bot_le
  let Q : ℝ → ℝ≥0∞ := fun ε => ⨆ (a : ℝ) (b : ℝ),
    (∫⁻ ω, κ ω (Ioc a (a + ε)) * κ ω (Ioc b (b + ε)) ∂P) / ENNReal.ofReal (ε ^ 2)
  obtain ⟨C, hC, hCt⟩ := exists_between hlim
  have hQ : ∀ᶠ ε in 𝓝[>] 0, Q ε < C := eventually_lt_of_limsup_lt hC
  have hr : Tendsto (fun n => 2 * radius n) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa only [mul_zero] using radius_tendsto.const_mul 2
    · exact mul_pos (by norm_num) (radius_pos n)
  have hbound : ∀ᶠ n in atTop, ∀ x : ℝ,
      (∫⁻ ω, ballAverage (η ω) (radius n) x ^ 2 ∂P) ≤ C := by
    filter_upwards [hr.eventually hQ] with n hn x
    have hcomp : (∫⁻ ω, ballAverage (η ω) (radius n) x ^ 2 ∂P) ≤
        ∫⁻ ω, ballAverage (κ ω) (radius n) x ^ 2 ∂P := by
      apply lintegral_mono
      intro ω
      exact pow_le_pow_left' (ENNReal.div_le_div_right (hη_le ω _) _) 2
    refine hcomp.trans ((average_square_bound P κ (radius_pos n) x).trans ?_)
    refine le_trans ?_ hn.le
    change _ ≤ ⨆ (a : ℝ) (b : ℝ),
      (∫⁻ ω, κ ω (Ioc a (a + 2 * radius n)) * κ ω (Ioc b (b + 2 * radius n)) ∂P) /
        ENNReal.ofReal ((2 * radius n) ^ 2)
    apply le_iSup_of_le (x - radius n)
    exact le_iSup (fun b : ℝ =>
      (∫⁻ ω, κ ω (Ioc (x - radius n) (x - radius n + 2 * radius n)) *
        κ ω (Ioc b (b + 2 * radius n)) ∂P) / ENNReal.ofReal ((2 * radius n) ^ 2)) (x - radius n)
  filter_upwards [hfinite, ae_local_energy P η hη hCt hbound] with ω hω hE
  have := hη ω
  have hac := ac_of_local_energy (η ω) hE
  have hEq : η ω = κ ω := by
    simp only [η, Kernel.piecewise_apply, if_pos (show ω ∈ A from hω)]
  rwa [← hEq]
