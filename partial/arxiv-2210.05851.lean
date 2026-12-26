import OMAStatements.S_arxiv_2210_05851
import Mathlib
-- ID: arxiv-2210.05851
-- UTC: 2026-12-26T11:56:12Z
-- SHA: daf3ad60a775f656d20559ceb9e5ea645ac7224f
-- Model: GPT-6
-- The missing step is the uniform distribution bound for all N ≥ 1.
open OMA.S_arxiv_2210_05851 MeasureTheory Set
open scoped ENNReal

theorem OMA.partial_1 {m : ℕ} (a : Domain m → ℝ)
    (ha : Continuous a) (hs : tsupport a ⊆ unitDomain m) :
    ∃ B : ℝ, 0 < B ∧ ∀ (φ : Domain m → ℝ) (N : ℝ) (f : Space m → ℂ)
      (x : Space (m+1)), ‖oscillatory φ a N f x‖ₑ ≤
        ENNReal.ofReal B * eLpNorm f ⊤ volume := by
  let D := Metric.ball (0 : Space m) 1
  have hc : IsCompact (tsupport a) := by
    refine ((isCompact_closedBall (0 : Space (m+1)) 1).prod
      (isCompact_closedBall (0 : Space m) 1)).of_isClosed_subset (isClosed_tsupport _) ?_
    exact fun p hp => ⟨Metric.ball_subset_closedBall (hs hp).1,
      Metric.ball_subset_closedBall (hs hp).2⟩
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn ha.continuousOn
  have hd : volume D ≠ ∞ := measure_ball_lt_top.ne
  refine ⟨|A| * (volume D).toReal + 1, by positivity, ?_⟩
  intro φ N f x
  unfold oscillatory
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  let K := ENNReal.ofReal |A| * eLpNorm f ⊤ volume
  calc
    _ ≤ ∫⁻ z, D.indicator (fun _ => K) z ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [enorm_ae_le_eLpNormEssSup f volume] with z hz
      by_cases h : a (x,z) = 0
      · simp [h]
      have ht : (x,z) ∈ tsupport a := subset_tsupport a h
      rw [indicator_of_mem (show z ∈ D from (hs ht).2)]
      have hex : ‖Complex.exp (Complex.I * (N : ℂ) * (φ (x,z) : ℂ))‖ₑ = 1 := by
        simp [← ofReal_norm, Complex.norm_exp, Complex.mul_re]
      rw [enorm_mul, enorm_mul, hex, one_mul, mul_comm]
      apply mul_le_mul' _ hz
      rw [← ofReal_norm, Complex.norm_real]
      exact ENNReal.ofReal_le_ofReal ((hA _ ht).trans (le_abs_self _))
    _ = ENNReal.ofReal (|A| * (volume D).toReal) * eLpNorm f ⊤ volume := by
      rw [lintegral_indicator (show MeasurableSet D from Metric.isOpen_ball.measurableSet),
        setLIntegral_const, ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_toReal hd]
      unfold K
      ac_rfl
    _ ≤ _ := by gcongr; linarith

theorem OMA.partial_2 {α : Type} [MeasurableSpace α] {μ : Measure α}
    (T : α → ℂ) {M D r : ℝ≥0∞} (hM : M ≠ ⊤) (hT : ∀ x, ‖T x‖ₑ ≤ M)
    {q : ℝ} (hq : 0 < q)
    (h : ∀ j : ℕ, μ {x | M * ENNReal.ofReal ((1/2 : ℝ)^(j+1)) < ‖T x‖ₑ} ≤ D * r^j) :
    eLpNorm T (ENNReal.ofReal q) μ ≤
      M * (D * (1 - ENNReal.ofReal (1/2) ^ q * r)⁻¹) ^ q⁻¹ := by
  let L := fun j : ℕ => M * ENNReal.ofReal ((1/2 : ℝ)^j)
  let E := fun j : ℕ => {x | L (j+1) < ‖T x‖ₑ}
  let U := fun j : ℕ => toMeasurable μ (E j)
  let G := fun j : ℕ => (U j).indicator (fun _ => (L j) ^ q)
  have hu : ∀ j, MeasurableSet (U j) := fun j => measurableSet_toMeasurable _ _
  have bound : ∀ x, ‖T x‖ₑ ^ q ≤ ∑' j, G j x := by
    intro x
    by_cases hz : T x = 0
    · simp [hz, ENNReal.zero_rpow_of_pos hq]
    have hx : 0 < ‖T x‖ := norm_pos_iff.mpr hz
    have hl := ENNReal.toReal_mono hM (hT x)
    rw [toReal_enorm] at hl
    have hm := hx.trans_le hl
    obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near_of_lt_one (div_pos hx hm)
      ((div_le_one hm).mpr hl) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    have he : x ∈ E j := by
      change L (j+1) < ‖T x‖ₑ
      unfold L
      rw [← ENNReal.ofReal_toReal hM, ← ENNReal.ofReal_mul hm.le, ← ofReal_norm]
      exact ENNReal.ofReal_lt_ofReal_iff hx |>.mpr (by rw [mul_comm]; exact (lt_div_iff₀ hm).mp hj)
    refine le_trans ?_ (ENNReal.le_tsum (f := fun i => G i x) j)
    unfold G
    rw [indicator_of_mem (show x ∈ U j from subset_toMeasurable μ _ he)]
    apply ENNReal.rpow_le_rpow _ hq.le
    unfold L
    rw [← ENNReal.ofReal_toReal hM, ← ENNReal.ofReal_mul hm.le, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by rw [mul_comm]; exact (div_le_iff₀ hm).mp hj')
  have hb : (∫⁻ x, ‖T x‖ₑ ^ q ∂μ) ≤ M ^ q * (D * (1 - ENNReal.ofReal (1/2) ^ q * r)⁻¹) := by
    refine (lintegral_mono bound).trans ?_
    rw [lintegral_tsum (f := G) (fun j => (measurable_const.indicator (hu j)).aemeasurable),
      ← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro j
    unfold G
    rw [lintegral_indicator (hu j), setLIntegral_const, show μ (U j) = μ (E j) from
      measure_toMeasurable _]
    refine (mul_le_mul_right (h j) _).trans ?_
    unfold L
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2),
      ← ENNReal.rpow_natCast_mul, mul_comm (j : ℝ) q, ENNReal.rpow_mul_natCast, mul_pow]
    exact le_of_eq (by ac_rfl)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq.le, one_div]
  exact (ENNReal.rpow_le_rpow hb (by positivity : 0 ≤ q⁻¹)).trans (by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ q⁻¹), ENNReal.rpow_rpow_inv hq.ne'])

theorem OMA.partial_3 {m : ℕ} (φ a : Domain m → ℝ)
    (ha : Continuous a) (hs : tsupport a ⊆ unitDomain m) {q : ℝ} (hq : 0 < q)
    (weak : ∀ B : ℝ, 0 < B → ∃ D r : ℝ≥0∞, D ≠ ⊤ ∧ ENNReal.ofReal (1/2) ^ q * r < 1 ∧
      ∀ N : ℝ, 1 ≤ N → ∀ f : Space m → ℂ, MemLp f ⊤ volume → ∀ j : ℕ,
        volume {x | ENNReal.ofReal B * eLpNorm f ⊤ volume *
          ENNReal.ofReal ((1/2 : ℝ)^(j+1)) < ‖oscillatory φ a N f x‖ₑ} ≤
          (D * ENNReal.ofReal N ^ (-((m : ℝ)+1))) * r ^ j) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℝ), 1 ≤ N → ∀ f : Space m → ℂ, MemLp f ⊤ volume →
        eLpNorm (oscillatory φ a N f) (ENNReal.ofReal q) volume ≤
          ENNReal.ofReal (C * N ^ (-((m : ℝ) + 1) / q)) *
            eLpNorm f ⊤ volume := by
  obtain ⟨B,hB,hT⟩ := OMA.partial_1 a ha hs
  obtain ⟨D,r,hD,hr,hw⟩ := weak B hB
  let K := (D * (1 - ENNReal.ofReal (1/2) ^ q * r)⁻¹) ^ q⁻¹
  have hk : K ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top hD (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hr).ne'))
  refine ⟨B * K.toReal + 1, by positivity, ?_⟩
  intro N hN f hf
  have hn : 0 < N := by linarith
  refine (OMA.partial_2 _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.2.ne)
    (hT φ N f) hq (hw N hN f hf)).trans ?_
  have hpow : ((ENNReal.ofReal N) ^ (-((m : ℝ) + 1))) ^ q⁻¹ =
      ENNReal.ofReal (N ^ (-((m : ℝ)+1) / q)) := by
    rw [← ENNReal.rpow_mul, div_eq_mul_inv, ENNReal.ofReal_rpow_of_pos hn]
  rw [mul_right_comm D, ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ q⁻¹), hpow]
  calc
    _ = ENNReal.ofReal ((B * K.toReal) * N ^ (-((m : ℝ)+1) / q)) *
          eLpNorm f ⊤ volume := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ B * K.toReal), ENNReal.ofReal_mul hB.le,
        ENNReal.ofReal_toReal hk]
      unfold K
      ac_rfl
    _ ≤ _ := by gcongr; linarith

