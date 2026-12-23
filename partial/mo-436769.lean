import OMAStatements.S_mo_436769
import Mathlib
-- ID: mo-436769
-- UTC: 2026-12-23T04:14:00Z
-- Source: 190b27e6e2329de54021762320049ca659578529
-- Local statement commit: e8dcca2c13c01b2c37933abdf99319515315da94
-- Model: GPT-6
-- The general discounted hitting law remains to be proved.
open MeasureTheory ProbabilityTheory Set OMA.S_mo_436769
open scoped ENNReal NNReal

theorem OMA.partial_1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (σ c : ℝ)
    (hσ : 0 < σ) (hc : 0 < c) :
    ∀ᵐ ω ∂P, ∃ t, price W σ t ω < c := by
  rw [ae_iff, ← measureReal_eq_zero_iff]
  let E := {ω | ¬ ∃ t, price W σ t ω < c}
  change P.real E = 0
  by_contra hn
  have hp := lt_of_le_of_ne (measureReal_nonneg (μ := P) (s := E)) (Ne.symm hn)
  obtain ⟨t, ht⟩ := exists_nat_gt ((-Real.log (P.real E) - Real.log c / 2) * 8 / σ^2)
  rw [div_lt_iff₀ (by positivity)] at ht
  let T : ℝ≥0 := t
  let b := (Real.log c + σ^2 * (t : ℝ) / 2) / σ
  have sub : E ⊆ {ω | b ≤ W T ω} := by
    intro ω h
    change ¬ ∃ t, price W σ t ω < c at h
    have hh := le_of_not_gt (fun hl => h ⟨T,hl⟩)
    unfold price at hh
    rw [← Real.log_le_iff_le_exp hc, show (T : ℝ) = t by simp [T]] at hh
    exact (div_le_iff₀ hσ).mpr (by linarith)
  have he := mgf_gaussianReal (hW.hasLaw_eval T).map_eq (σ / 2)
  have hi : Integrable (fun ω => Real.exp (σ / 2 * W T ω)) P := by
    rw [← mgf_pos_iff, he]
    positivity
  have h := (measureReal_mono sub).trans (measure_ge_le_exp_mul_mgf b (by positivity) hi)
  rw [he, ← Real.exp_add, ← Real.log_le_iff_le_exp hp, show (T : ℝ) = t by simp [T]] at h
  unfold b at h
  field_simp at h
  nlinarith

theorem OMA.partial_2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (σ a : ℝ)
    (hσ : 0 < σ) (ha : 0 < a) (ha' : a < 1) :
    ∀ᵐ ω ∂P, firstDrawdownTime W σ a ω ≠ ⊤ := by
  filter_upwards [hW.cont, hW.eval_zero_ae_eq_zero,
    OMA.partial_1 P W hW σ (1-a) hσ (by linarith)] with ω hw h0 h
  obtain ⟨t,ht⟩ := h
  let f := fun s => price W σ s ω
  have hf : Continuous f := by unfold f price; fun_prop
  have hf0 : f 0 = 1 := by simp [f,price,h0]
  obtain ⟨r, hr, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (show 0 ≤ t by simp)) hf.continuousOn
  have hmax : 1 ≤ f r := hf0 ▸ hm (show (0 : ℝ≥0) ∈ Icc 0 t by simp)
  change f t < 1 - a at ht
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc' hr.2 hf.continuousOn
    (show f r - a ∈ Icc (f t) (f r) from ⟨by linarith, by linarith⟩)
  have hp : 0 < s := lt_of_le_of_lt hr.1 (lt_of_le_of_ne hs.1 (by intro e; rw [← e] at eq; linarith))
  have em : runningMaximum W σ s ω = f r := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨r,⟨hr.1,hs.1⟩,rfl⟩,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact hm ⟨hu.1,hu.2.trans hs.2⟩
  apply ne_of_lt
  apply lt_of_le_of_lt _ (ENNReal.coe_lt_top (r := s))
  unfold firstDrawdownTime
  apply sInf_le
  exact ⟨s, ⟨hp, by rw [em]; change f r - f s = a; linarith⟩, rfl⟩

theorem OMA.partial_3 (σ a u : ℝ) (ha : 0 < a) (hu : 0 ≤ u) :
    explicitTransform σ a 0 u =
      Real.exp (-(u * (max 1 a - a))) / (max 1 a * (1 + a * u)) := by
  let b := max 1 a
  have hb : 0 < b := lt_of_lt_of_le ha (le_max_right _ _)
  have hc : -(u + 1/a) < 0 := by exact neg_lt_zero.mpr (by positivity)
  have hm (z : ℝ) (hz : 0 < z) : maximumCoefficient a 1 z = 1/a := by
    simp [maximumCoefficient]
    field_simp
  have hd (z : ℝ) (hz : 0 < z) : drawdownCoefficient a 1 z = 1/a := by
    simp [drawdownCoefficient]
    field_simp
  have he (m : ℝ) (h : b < m) :
      (∫ z in b..m, maximumCoefficient a 1 z) = (m-b) * (1/a) := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h.le]
    exact fun z hz => hm z (hb.trans_le hz.1)
  simp only [explicitTransform, mul_zero, zero_div, add_zero, Real.sqrt_one]
  rw [show (1+1 : ℝ)/2 = 1 by norm_num, Real.rpow_neg_one]
  change b⁻¹ * _ = _
  have eq :
      (∫ m in Ioi b, Real.exp (-(u * (m-a))) * drawdownCoefficient a 1 m *
        Real.exp (-(∫ z in b..m, maximumCoefficient a 1 z))) =
      (∫ m in Ioi b, (Real.exp (u*a + b/a) / a) * Real.exp (-(u + 1/a) * m)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro m h
    dsimp only
    rw [he m h, hd m (hb.trans h), mul_one_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [eq, integral_const_mul, integral_exp_mul_Ioi hc, neg_div_neg_eq, div_mul_div_comm, ← Real.exp_add]
  rw [show u*a+b/a + -(u+1/a)*b = -(u*(b-a)) by ring]
  change _ = Real.exp (-(u * (b-a))) / (b * _)
  have hpu : 0 < u + 1/a := by positivity
  have hp : 0 < 1+a*u := by positivity
  field_simp
  ring

theorem OMA.partial_4 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (σ a : ℝ)
    (hσ : 0 < σ) (ha : 0 < a) (ha' : a < 1) :
    jointLaplace P W σ a 0 0 = explicitTransform σ a 0 0 := by
  rw [OMA.partial_3 σ a 0 ha le_rfl, max_eq_left ha'.le]
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_zero, add_zero, mul_one, div_one]
  unfold jointLaplace
  calc
    _ = ∫ _ : Ω, (1 : ℝ) ∂P := by
      apply integral_congr_ae
      filter_upwards [OMA.partial_2 P W hW σ a hσ ha ha'] with ω h
      simp [h]
    _ = 1 := by simp

/-- Discounted power martingale identity tested against a measurable function of the past. -/
theorem OMA.partial_5 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (σ q β : ℝ)
    (hβ : σ^2 * β * (β-1) = 2*q) (s t : ℝ≥0)
    (F : (Iic s → ℝ) → ℝ) (hF : Measurable F)
    (hm : AEMeasurable (fun ω => F (fun i => W i ω)) P) :
    (∫ ω, Real.exp (-q * ↑(s+t)) * price W σ (s+t) ω ^ β * F (fun i => W i ω) ∂P) =
    (∫ ω, Real.exp (-q * ↑s) * price W σ s ω ^ β * F (fun i => W i ω) ∂P) := by
  let L (r : ℝ≥0) (z : ℝ) := Real.exp ((β*σ)*z - (β*σ)^2 * r / 2)
  have he (r : ℝ≥0) (ω : Ω) :
      Real.exp (-q * ↑r) * price W σ r ω ^ β = L r (W r ω) := by
    unfold price L
    rw [← Real.exp_mul, ← Real.exp_add]
    congr 1
    linear_combination (r : ℝ) / 2 * hβ
  let D (ω : Ω) := W (s+t) ω - W s ω
  let G (ω : Ω) := L s (W s ω) * F (fun i => W i ω)
  have hind : IndepFun (fun ω => L t (D ω)) G P := by
    exact (hW.indepFun_shift s).comp
      (φ := fun f : ℝ≥0 → ℝ => L t (f t))
      (ψ := fun f : Iic s → ℝ => L s (f ⟨s, by simp⟩) * F f)
      (by unfold L; fun_prop) (by unfold L; fun_prop)
  have md : AEMeasurable D P :=
    (hW.aemeasurable (s+t)).sub (hW.aemeasurable s)
  have mg : AEMeasurable G P := by
    apply AEMeasurable.mul _ hm
    exact (show Measurable (L s) by unfold L; fun_prop).comp_aemeasurable (hW.aemeasurable s)
  have ml := (show Measurable (L t) by unfold L; fun_prop).comp_aemeasurable md
  have one : (∫ ω, L t (D ω) ∂P) = 1 := by
    simp only [L, Real.exp_sub]
    rw [integral_div]
    change mgf D P (β * σ) / _ = _
    have hl : P.map D = gaussianReal 0 t := ((hW.shift s).hasLaw_eval t).map_eq
    rw [mgf_gaussianReal hl, zero_mul, zero_add, mul_comm (t : ℝ), div_self (Real.exp_pos _).ne']
  have mul (ω : Ω) : L (s+t) (W (s+t) ω) = L t (D ω) * L s (W s ω) := by
    unfold L D
    rw [← Real.exp_add, NNReal.coe_add]
    congr 1
    ring
  simp_rw [he, mul, mul_assoc]
  change (∫ ω, L t (D ω) * G ω ∂P) = ∫ ω, G ω ∂P
  rw [hind.integral_fun_mul_eq_mul_integral ml.aestronglyMeasurable mg.aestronglyMeasurable,
    one, one_mul]

theorem OMA.partial_6 (σ q : ℝ) (hσ : 0 < σ) (hq : 0 ≤ q) :
    let d := Real.sqrt (1 + 8*q/σ^2)
    ∀ β ∈ ({(1+d)/2,(1-d)/2} : Set ℝ), σ^2*β*(β-1) = 2*q := by
  intro d β h
  have he : d^2 = 1 + 8*q/σ^2 := Real.sq_sqrt (by positivity)
  have hd : σ^2 * d^2 = σ^2 + 8*q := by rw [he]; field_simp
  rcases h with rfl | h
  · linear_combination hd / 4
  · obtain rfl : β = (1-d)/2 := h
    linear_combination hd / 4

/-- Local elimination of the two discounted power balances. The factors involving m
are frozen at the level where the derivative is taken. -/
theorem OMA.partial_7 (a d m : ℝ) (ha : 0 < a) (hd : 0 < d) (hm : a < m)
    (A H : ℝ → ℝ)
    (balance : ∀ β ∈ ({(1+d)/2,(1-d)/2} : Set ℝ),
      HasDerivAt (fun z => A z + (1-a/m)^β * H z) (-β/m * A m) m) :
    HasDerivAt A (-maximumCoefficient a d m * A m) m ∧
    HasDerivAt H (drawdownCoefficient a d m * A m) m := by
  let ρ := 1-a/m
  let p := (1+d)/2
  let r := (1-d)/2
  have hp := balance p (by simp [p])
  have hr := balance r (by simp [r])
  have hm0 := ha.trans hm
  have hρ : 0 < ρ := sub_pos.mpr ((div_lt_one hm0).mpr hm)
  have hlt : ρ < 1 := sub_lt_self _ (div_pos ha hm0)
  have hpow : 0 < 1-ρ^d := sub_pos.mpr (Real.rpow_lt_one hρ.le hlt hd)
  have hpr : ρ^p = ρ^r * ρ^d := by rw [← Real.rpow_add hρ]; congr 1; unfold p r; ring
  have he : ρ^r - ρ^p = ρ^r * (1-ρ^d) := by rw [hpr]; ring
  have hne : ρ^r - ρ^p ≠ 0 := by rw [he]; positivity
  have hh : HasDerivAt H (drawdownCoefficient a d m * A m) m := by
    have hg := (hr.fun_sub hp).div_const (ρ^r - ρ^p)
    have eq : (fun z => ((A z + ρ^r * H z) - (A z + ρ^p * H z)) / (ρ^r - ρ^p)) = H := by
      ext z
      apply (div_eq_iff hne).mpr
      ring
    rw [eq] at hg
    convert hg using 1 <;> try rfl
    change d * ρ^(-r) / (m * (1-ρ^d)) * A m = _
    rw [Real.rpow_neg hρ.le, he]
    have er : p = r + d := by unfold p r; ring
    rw [er]
    field_simp
    ring
  refine ⟨?_,hh⟩
  have hg := hr.fun_sub (hh.const_mul (ρ^r))
  have eq : (fun z => (A z + ρ^r * H z) - ρ^r * H z) = A := by ext; ring
  rw [eq] at hg
  convert hg using 1 <;> try rfl
  change -((p-r*ρ^d)/(m*(1-ρ^d))) * A m =
    -r/m * A m - ρ^r * (d*ρ^(-r)/(m*(1-ρ^d))*A m)
  rw [Real.rpow_neg hρ.le, show p = r + d by unfold p r; ring]
  field_simp
  ring

/-- Integrating factor for the discounted survival law. -/
theorem OMA.partial_8 (a d b : ℝ) (ha : 0 < a) (hd : 0 < d) (hb : a ≤ b)
    (A : ℝ → ℝ) (hc : ContinuousOn A (Ici b))
    (hA : ∀ m > b, HasDerivAt A (-maximumCoefficient a d m * A m) m)
    (m : ℝ) (hm : b < m) :
    A m = A b * Real.exp (-(∫ z in b..m, maximumCoefficient a d z)) := by
  let f := maximumCoefficient a d
  let F (t : ℝ) := ∫ z in b..t, f z
  have cf : ContinuousOn f (Ici b) := by
    intro z hz
    have haz : a ≤ z := hb.trans hz
    have hz0 := ha.trans_le haz
    have hr : 0 ≤ 1 - a/z := sub_nonneg.mpr ((div_le_one hz0).mpr haz)
    have hl := Real.rpow_lt_one hr (sub_lt_self 1 (div_pos ha hz0)) hd
    have hn : z * (1-(1-a/z)^d) ≠ 0 := mul_ne_zero hz0.ne' (sub_pos.mpr hl).ne'
    apply ContinuousAt.continuousWithinAt
    unfold f maximumCoefficient
    dsimp only
    fun_prop (disch := first | assumption | positivity)
  have cI (t : ℝ) (ht : b ≤ t) : ContinuousOn f (uIcc b t) := by
    rw [uIcc_of_le ht]
    exact cf.mono Icc_subset_Ici_self
  have cF : ContinuousOn F (Icc b m) := by
    rw [← uIcc_of_le hm.le]
    exact intervalIntegral.continuousOn_primitive_interval ((cI m hm.le).integrableOn_compact isCompact_uIcc)
  have cG : ContinuousOn (fun z => A z * Real.exp (F z)) (Icc b m) :=
    (hc.mono Icc_subset_Ici_self).mul (Real.continuous_exp.comp_continuousOn cF)
  have hG (t : ℝ) (ht : t ∈ Ioo b m) :
      HasDerivAt (fun z => A z * Real.exp (F z)) 0 t := by
    have cO := cf.mono (Ioi_subset_Ici_self (a := b))
    have hF : HasDerivAt F (f t) t := intervalIntegral.integral_hasDerivAt_right
      (cI t ht.1.le).intervalIntegrable (cO.stronglyMeasurableAtFilter isOpen_Ioi t ht.1)
      (cf.continuousAt (Ici_mem_nhds ht.1))
    have h := (hA t ht.1).mul hF.exp
    convert h using 1 <;> try rfl
    unfold f
    ring
  obtain ⟨z,_,e⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) hm cG hG
  have he := (div_eq_zero_iff.mp e.symm).resolve_right (sub_pos.mpr hm).ne'
  have he' := sub_eq_zero.mp he
  have hz : F b = 0 := by simp [F]
  rw [hz,Real.exp_zero,mul_one] at he'
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (eq_div_iff (Real.exp_pos _).ne').mpr he'
open Filter Topology

/-- Differentiate the two-barrier estimate without assuming that either distribution
has a density. The error is bounded by the oscillation of the power times the mass. -/
theorem OMA.partial_9 (a b m β : ℝ) (ha : 0 < a) (hb : a ≤ b) (hm : b < m)
    (A H : ℝ → ℝ) (hA : ContinuousAt A m) (hH : ContinuousAt H m)
    (est : ∀ z > b, |z^β * A z - m^β * A m + (m-a)^β * (H z-H m)| ≤
      |((z-a)^β - (m-a)^β) * (H z-H m)|) :
    HasDerivAt (fun z => A z + (1-a/m)^β * H z) (-β/m * A m) m := by
  have hm0 := ha.trans (hb.trans_lt hm)
  have hma := sub_pos.mpr (hb.trans_lt hm)
  let E (z : ℝ) := z^β * A z - m^β * A m + (m-a)^β * (H z-H m)
  have hf := ((hasDerivAt_id' m).sub_const a).rpow_const (p := β) (Or.inl hma.ne')
  have hlim := (hf.tendsto_slope.mul ((hH.tendsto.mono_left nhdsWithin_le_nhds).sub_const (H m)))
  have he : Tendsto (fun z => E z / (z-m)) (𝓝[≠] m) (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      _ (by simpa only [sub_self, mul_zero, abs_zero] using hlim.abs)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hm)] with z hz
    simp only [slope_def_field, div_mul_eq_mul_div, abs_div]
    exact div_le_div_of_nonneg_right (est z hz) (abs_nonneg _)
  have hg := (hasDerivAt_id' m).rpow_const (p := β) (Or.inl hm0.ne')
  have hl := (he.sub (hg.tendsto_slope.mul (hA.tendsto.mono_left nhdsWithin_le_nhds))).div_const (m^β)
  rw [hasDerivAt_iff_tendsto_slope]
  have hpow : (1-a/m)^β = (m-a)^β / m^β := by
    rw [← Real.div_rpow hma.le hm0.le, sub_div, div_self hm0.ne']
  have heq : (0 - 1 * β * m^(β-1) * A m) / m^β = -β / m * A m := by
    rw [Real.rpow_sub_one hm0.ne']
    field_simp; ring
  rw [heq] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hzm : z ≠ m := hz
  simp only [slope_def_field, E, hpow]
  field_simp
  ring

theorem OMA.partial_10 (a b m u v : ℝ) (hm : b < m) (H K : ℝ → ℝ)
    (hH : HasDerivAt H v m)
    (est : ∀ z > b, |K z - K m - Real.exp (-(u*(m-a))) * (H z-H m)| ≤
      |(Real.exp (-(u*(z-a))) - Real.exp (-(u*(m-a)))) * (H z-H m)|) :
    HasDerivAt K (Real.exp (-(u*(m-a))) * v) m := by
  let f := fun z : ℝ => Real.exp (-(u*(z-a)))
  have hf : Continuous f := by unfold f; fun_prop
  have ht := ((hf.continuousAt (x := m)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {m}ᶜ))).sub_const (f m)
  have he : Tendsto (fun z => slope K m z - f m * slope H m z) (𝓝[≠] m) (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      _ (by simpa only [sub_self, zero_mul, abs_zero] using (ht.mul hH.tendsto_slope).abs)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hm)] with z hz
    simp only [slope_def_field, ← mul_div_assoc, ← sub_div, abs_div]
    exact div_le_div_of_nonneg_right (est z hz) (abs_nonneg _)
  rw [hasDerivAt_iff_tendsto_slope]
  simpa only [sub_add_cancel, zero_add] using he.add (hH.tendsto_slope.const_mul (f m))

/-- Reduction to estimates on finite intervals of running maxima.
A is discounted survival to an upper level. H and K are the cumulative discounted
drawdown laws, respectively without and with the terminal price factor. -/
theorem OMA.partial_11 (σ a q u L : ℝ) (ha : 0 < a) (hq : 0 ≤ q)
    (A H K : ℝ → ℝ) :
    let b := max 1 a
    let d := Real.sqrt (1 + 8*q/σ^2)
    ContinuousOn A (Ici b) → ContinuousOn H (Ioi b) → ContinuousWithinAt K (Ici b) b →
    A b = b ^ (-((1+d)/2)) → K b = 0 → Tendsto K atTop (𝓝 L) →
    (∀ m > b, ∀ z > b, ∀ β ∈ ({(1+d)/2,(1-d)/2} : Set ℝ),
      |z^β * A z - m^β * A m + (m-a)^β * (H z-H m)| ≤
      |((z-a)^β - (m-a)^β) * (H z-H m)|) →
    (∀ m > b, ∀ z > b, |K z - K m - Real.exp (-(u*(m-a))) * (H z-H m)| ≤
      |(Real.exp (-(u*(z-a))) - Real.exp (-(u*(m-a)))) * (H z-H m)|) →
    L = explicitTransform σ a q u := by
  intro b d cA cH cK hA hK hL est wt
  have hb : a ≤ b := le_max_right _ _
  have hd : 0 < d := by unfold d; positivity
  have diff (m : ℝ) (hm : b < m) := OMA.partial_7 a d m ha hd (hb.trans_lt hm) A H
    (fun β hβ => OMA.partial_9 a b m β ha hb hm A H (cA.continuousAt (Ici_mem_nhds hm))
      (cH.continuousAt (Ioi_mem_nhds hm)) (fun z hz => est m hm z hz β hβ))
  let g (m : ℝ) := b ^ (-((1+d)/2)) * (Real.exp (-(u*(m-a))) * drawdownCoefficient a d m *
    Real.exp (-(∫ z in b..m, maximumCoefficient a d z)))
  have dg (m : ℝ) (hm : m ∈ Ioi b) : HasDerivAt K (g m) m := by
    have e := OMA.partial_10 a b m u _ hm H K (diff m hm).2 (wt m hm)
    rw [OMA.partial_8 a d b ha hd hb A cA (fun z hz => (diff z hz).1) m hm, hA] at e
    convert e using 1 ; try rfl
    unfold g
    ring
  have pos (m : ℝ) (hm : m ∈ Ioi b) : 0 ≤ g m := by
    have ham := hb.trans_lt (show b < m from hm)
    have hm0 := ha.trans ham
    have hb0 := ha.trans_le hb
    have hr := sub_pos.mpr ((div_lt_one hm0).mpr ham)
    have ht := sub_pos.mpr (Real.rpow_lt_one hr.le (sub_lt_self 1 (div_pos ha hm0)) hd)
    unfold g drawdownCoefficient
    dsimp only
    positivity
  have eq := integral_Ioi_of_hasDerivAt_of_nonneg cK dg pos hL
  rw [hK, sub_zero] at eq
  unfold g at eq
  rw [integral_const_mul] at eq
  exact eq.symm
open scoped Interval
theorem OMA.partial_12 (ν : Measure ℝ) [IsFiniteMeasure ν] (m z : ℝ)
    (f : ℝ → ℝ) (hf : IntervalIntegrable f ν m z)
    (hmono : MonotoneOn f (uIcc m z) ∨ AntitoneOn f (uIcc m z)) :
    |(∫ x in m..z, f x ∂ν) - f m * (∫ _ in m..z, (1:ℝ) ∂ν)| ≤
      |(f z - f m) * (∫ _ in m..z, (1:ℝ) ∂ν)| := by
  have hc : IntervalIntegrable (fun _ => f m) ν m z := intervalIntegrable_const
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  simp only [mul_one, ← intervalIntegral.integral_sub hf hc]
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ |∫ _ in m..z, |f z - f m| ∂ν| := by
      apply intervalIntegral.norm_integral_le_abs_of_norm_le _ intervalIntegrable_const
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      have hi := uIoc_subset_uIcc ht
      rw [Real.norm_eq_abs]
      have h : f t ∈ uIcc (f m) (f z) := by
        rcases hmono with h|h
        · exact h.mapsTo_uIcc hi
        · exact h.mapsTo_uIcc hi
      simp only [mem_uIcc] at h
      rcases h with h|h
      · rw [abs_of_nonneg (sub_nonneg.mpr h.1), abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))]
        linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr h.2), abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
        linarith
    _ = _ := by simp only [intervalIntegral.integral_const', smul_eq_mul, abs_mul, abs_abs]

/-- It suffices to obtain the stopped power identities on strictly interior
intervals. No integrability at the lower endpoint of the negative power is needed. -/
theorem OMA.partial_13 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℝ≥0 → Ω → ℝ) (σ a q u : ℝ) (ha : 0 < a) (hq : 0 ≤ q) (hu : 0 ≤ u)
    (ν : Measure ℝ) [IsFiniteMeasure ν] [NullSingletonClass ν] (A : ℝ → ℝ) :
    let b := max 1 a
    let d := Real.sqrt (1 + 8*q/σ^2)
    ContinuousOn A (Ici b) → A b = b ^ (-((1+d)/2)) →
    jointLaplace P W σ a q u = (∫ x in Ioi b, Real.exp (-(u*(x-a))) ∂ν) →
    (∀ m > b, ∀ z > b, ∀ β ∈ ({(1+d)/2,(1-d)/2} : Set ℝ),
      m^β * A m - z^β * A z = ∫ x in m..z, (x-a)^β ∂ν) →
    jointLaplace P W σ a q u = explicitTransform σ a q u := by
  intro b d cA hA law stop
  let f (x : ℝ) := Real.exp (-(u*(x-a)))
  let H (m : ℝ) := ∫ _ in b..m, (1 : ℝ) ∂ν
  let K (m : ℝ) := ∫ x in b..m, f x ∂ν
  have cf : Continuous f := by unfold f; fun_prop
  have hb : a ≤ b := le_max_right _ _
  have fi : IntegrableOn f (Ioi b) ν := by
    refine (integrable_const (μ := ν.restrict (Ioi b)) (1 : ℝ)).mono'
      cf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hh := sub_nonneg.mpr (hb.trans (le_of_lt (show b < x from hx)))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu hh))
  have ci : ∀ m z, IntervalIntegrable f ν m z := fun _ _ => cf.intervalIntegrable _ _
  have hi : ∀ m z, IntervalIntegrable (fun _ => (1:ℝ)) ν m z := fun _ _ => intervalIntegrable_const
  have cH : Continuous H := intervalIntegral.continuous_primitive hi b
  have cK : Continuous K := intervalIntegral.continuous_primitive ci b
  refine OMA.partial_11 σ a q u _ ha hq A H K cA cH.continuousOn
    cK.continuousWithinAt hA (by simp [K,b]) ?_ ?_ ?_
  · rw [law]
    exact intervalIntegral_tendsto_integral_Ioi b fi tendsto_id
  · intro m hm z hz β hβ
    have hpos : ∀ x ∈ uIcc m z, 0 < x-a := by
      intro x hx
      exact sub_pos.mpr (lt_of_lt_of_le (lt_min (hb.trans_lt hm) (hb.trans_lt hz)) hx.1)
    let g (x : ℝ) := (x-a)^β
    have gi : IntervalIntegrable g ν m z := by
      apply ContinuousOn.intervalIntegrable
      intro x hx
      exact ((continuousAt_id.sub continuousAt_const).rpow_const
        (Or.inl (hpos x hx).ne')).continuousWithinAt
    have mono : MonotoneOn g (uIcc m z) ∨ AntitoneOn g (uIcc m z) := by
      rcases le_total 0 β with h|h
      · exact Or.inl (fun x hx y _ hxy => Real.rpow_le_rpow (hpos x hx).le (by linarith) h)
      · exact Or.inr (fun x hx y _ hxy => Real.rpow_le_rpow_of_nonpos (hpos x hx) (by linarith) h)
    unfold H
    rw [intervalIntegral.integral_interval_sub_left (hi b z) (hi b m),
      ← neg_sub, stop m hm z hz β hβ, neg_add_eq_sub, abs_sub_comm]
    exact OMA.partial_12 ν m z g gi mono
  · intro m _ z _
    unfold H K
    rw [intervalIntegral.integral_interval_sub_left (hi b z) (hi b m),
      intervalIntegral.integral_interval_sub_left (ci b z) (ci b m)]
    apply OMA.partial_12 ν m z f (ci m z)
    right
    intro x _ y _ hxy
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy a) hu))

theorem OMA.partial_14 {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (σ a : ℝ) (ω : Ω)
    (hw : Continuous (W · ω)) (h0 : W 0 ω = 0)
    (ht : firstDrawdownTime W σ a ω ≠ ⊤) :
    max 1 a ≤ price W σ (firstDrawdownTime W σ a ω).toNNReal ω + a := by
  let f (s : ℝ≥0) := price W σ s ω
  have hf : Continuous f := by unfold f price; fun_prop
  let D := (fun t : ℝ≥0 => (t : ℝ≥0∞)) ''
    {t : ℝ≥0 | 0 < t ∧ runningMaximum W σ t ω - price W σ t ω = a}
  have e : firstDrawdownTime W σ a ω = sInf D := rfl
  have hn : D.Nonempty := by
    by_contra h
    rw [e, not_nonempty_iff_eq_empty.mp h, sInf_empty] at ht
    contradiction
  have hlim := ((hf.tendsto _).comp (ENNReal.tendsto_toNNReal ht)).add_const a
  apply max_le _ (le_add_of_nonneg_left (Real.exp_pos _).le)
  have hc : firstDrawdownTime W σ a ω ∈ closure D := sInf_mem_closure hn
  by_contra! h
  obtain ⟨t, hlt, ht'⟩ := mem_closure_iff_nhds.mp hc _ (hlim (Iio_mem_nhds h))
  obtain ⟨s,⟨hs,he⟩,rfl⟩ := ht'
  change f (s : ℝ≥0∞).toNNReal + a < 1 at hlt
  rw [ENNReal.toNNReal_coe] at hlt
  have hu : f 0 ≤ runningMaximum W σ s ω :=
    le_csSup (isCompact_Icc.image hf).bddAbove ⟨0,⟨le_rfl,hs.le⟩,rfl⟩
  have hz : f 0 = 1 := by simp [f,price,h0]
  change runningMaximum W σ s ω - f s = a at he
  linarith

/-- Identify the weighted terminal law as a pushforward on the maximum axis. -/
theorem OMA.partial_15 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (σ a q u : ℝ) :
    let τ := firstDrawdownTime W σ a
    let Y := fun ω => price W σ (τ ω).toNNReal ω + a
    let w := fun ω => if τ ω = ⊤ then (0 : ℝ≥0∞) else ENNReal.ofReal (Real.exp (-(q*(τ ω).toReal)))
    let ν := (P.withDensity w).map Y
    AEMeasurable w P → AEMeasurable Y P → ν {max 1 a} = 0 →
    jointLaplace P W σ a q u = ∫ x in Ioi (max 1 a), Real.exp (-(u*(x-a))) ∂ν := by
  intro τ Y w ν hw hy hn
  have hmap := hy.mono_ac (withDensity_absolutelyContinuous P w)
  have htop : ∀ᵐ ω ∂P, w ω < ∞ := ae_of_all _ fun ω => by
    unfold w; split <;> simp
  rw [← integral_Ici_eq_integral_Ioi' hn, ← integral_indicator measurableSet_Ici]
  unfold ν
  rw [integral_map hmap (by apply Measurable.aestronglyMeasurable; apply Measurable.indicator _ measurableSet_Ici; fun_prop),
    integral_withDensity_eq_integral_toReal_smul₀ hw htop]
  apply integral_congr_ae
  filter_upwards [hW.cont,hW.eval_zero_ae_eq_zero] with ω hc h0
  by_cases ht : τ ω = ⊤
  · simp [w,ht,τ] at *
  · rw [indicator_of_mem (show Y ω ∈ Ici (max 1 a) from OMA.partial_14 W σ a ω hc h0 ht)]
    change (if τ ω = ⊤ then 0 else Real.exp (-(q*(τ ω).toReal + u*price W σ (τ ω).toNNReal ω))) = _
    simp [w,Y,ht,Real.exp_add, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]

/-- The outstanding stochastic step consists of measurability, absence of atoms,
and optional sampling of the two discounted powers. The upper power starts at
price one, while the lower power is used only between two interior barriers. -/
theorem OMA.partial_16 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (σ a q : ℝ) (ha : 0 < a) (hq : 0 ≤ q) :
    let τ := firstDrawdownTime W σ a
    let Y := fun ω => price W σ (τ ω).toNNReal ω + a
    let w := fun ω => if τ ω = ⊤ then (0 : ℝ≥0∞) else ENNReal.ofReal (Real.exp (-(q*(τ ω).toReal)))
    let ν := (P.withDensity w).map Y
    let b := max 1 a
    let d := Real.sqrt (1 + 8*q/σ^2)
    let p := (1+d)/2
    let r := (1-d)/2
    AEMeasurable w P → AEMeasurable Y P → NullSingletonClass ν →
    (∃ A : ℝ → ℝ,
      (∀ m ≥ b, m^p * A m + (∫ x in b..m, (x-a)^p ∂ν) = 1) ∧
      (∀ m > b, ∀ z > b, m^r * A m - z^r * A z = ∫ x in m..z, (x-a)^r ∂ν)) →
    ∀ u : ℝ, 0 ≤ u → jointLaplace P W σ a q u = explicitTransform σ a q u := by
  intro τ Y w ν b d p r hw hy hn ex u hu
  obtain ⟨A,hp,hr⟩ := ex
  have : IsFiniteMeasure (P.withDensity w) := by
    constructor
    rw [withDensity_apply w MeasurableSet.univ, Measure.restrict_univ]
    have hle : w ≤ fun _ => (1:ℝ≥0∞) := by
      intro ω
      unfold w
      split
      · simp
      · exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (mul_nonneg hq ENNReal.toReal_nonneg)))
    exact lt_of_le_of_lt (lintegral_mono hle) (by simp)
  have : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hb : 0 < b := lt_of_lt_of_le ha (le_max_right _ _)
  have pp : 0 < p := by unfold p d; positivity
  let g (x : ℝ) := (x-a)^p
  have cg : Continuous g := by unfold g; fun_prop (disch := positivity)
  have gi : ∀ m z, IntervalIntegrable g ν m z := fun _ _ => cg.intervalIntegrable _ _
  let J (m : ℝ) := ∫ x in b..m, g x ∂ν
  have cj : Continuous J := intervalIntegral.continuous_primitive gi b
  have eq (m : ℝ) (hm : b ≤ m) : A m = (1-J m)/m^p := by
    have hm0 := hb.trans_le hm
    rw [eq_div_iff (by positivity), mul_comm]
    exact eq_sub_of_add_eq (hp m hm)
  have ca : ContinuousOn A (Ici b) := by
    have cp : Continuous (fun x : ℝ => x^p) := by fun_prop (disch := positivity)
    apply ContinuousOn.congr (f := fun m => (1-J m)/m^p)
    · apply ContinuousOn.div (continuous_const.sub cj).continuousOn cp.continuousOn
      intro m hm
      exact (Real.rpow_pos_of_pos (hb.trans_le hm) _).ne'
    · exact fun m hm => eq m hm
  have ini : A b = b ^ (-p) := by rw [eq b le_rfl,Real.rpow_neg hb.le]; simp [J]
  have law := OMA.partial_15 P W hW σ a q u hw hy (measure_singleton (max 1 a))
  refine OMA.partial_13 P W σ a q u ha hq hu ν A ca ini law ?_
  intro m hm z hz β hβ
  rcases hβ with rfl | h
  · rw [← intervalIntegral.integral_interval_sub_left (gi b z) (gi b m)]
    have h1 := hp m hm.le
    have h2 := hp z hz.le
    unfold g
    unfold p d at h1 h2
    linarith
  · obtain rfl : β = r := h
    exact hr m hm z hz

/-- Evaluating a Brownian path at a random time requires only a.e. measurability
of the time, by approximation with finite-valued times. -/
theorem OMA.partial_17 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (σ a q : ℝ)
    (τ : Ω → ℝ≥0∞) (ht : AEMeasurable τ P) :
    AEMeasurable (fun ω => if τ ω = ⊤ then (0 : ℝ≥0∞)
      else ENNReal.ofReal (Real.exp (-(q*(τ ω).toReal)))) P ∧
    AEMeasurable (fun ω => price W σ (τ ω).toNNReal ω + a) P := by
  constructor
  · have hm : Measurable (fun t : ℝ≥0∞ => if t = ⊤ then (0 : ℝ≥0∞)
        else ENNReal.ofReal (Real.exp (-(q*t.toReal)))) := by
      exact Measurable.ite (measurableSet_singleton ⊤) measurable_const (by fun_prop)
    exact hm.comp_aemeasurable ht
  have he (f : SimpleFunc Ω ℝ≥0) : AEMeasurable (fun ω => W (f ω) ω) P := by
    classical
    have e : (fun ω => W (f ω) ω) = (fun ω => ∑ i ∈ f.range, (f ⁻¹' {i}).indicator (W i) ω) := by
      ext ω
      simp [Set.indicator]
    rw [e]
    exact Finset.aemeasurable_fun_sum _ (fun i _ =>
      (hW.aemeasurable i).indicator (f.measurableSet_fiber i))
  have hm := ht.ennreal_toNNReal
  obtain ⟨g,⟨fs,hfs⟩,hg⟩ := hm.aestronglyMeasurable
  have h : AEMeasurable (fun ω => W (τ ω).toNNReal ω) P := by
    apply aemeasurable_of_tendsto_metrizable_ae' (f := fun n ω => W (fs n ω) ω) (fun n => he (fs n))
    filter_upwards [hW.cont,hg] with ω hw eq
    change (τ ω).toNNReal = g ω at eq
    rw [eq]
    exact (hw.tendsto _).comp (hfs ω)
  unfold price
  have gmeas : Measurable (fun z : ℝ × ℝ≥0 => Real.exp (σ * z.1 - σ^2 * (z.2 : ℝ) / 2) + a) := by fun_prop
  exact gmeas.comp_aemeasurable (h.prodMk hm)
