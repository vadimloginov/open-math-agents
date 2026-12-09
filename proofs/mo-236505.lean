import OMAStatements.S_mo_236505
import Mathlib

-- Problem: mo-236505
-- Upstream: https://mathoverflow.net/questions/236505
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux236505

open MeasureTheory ProbabilityTheory InformationTheory Set

lemma kl_bound {α : Type*} [MeasurableSpace α] (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (A : Set α) (hA : MeasurableSet A) (cA cB : ℝ)
    (hcA : 0 < cA) (hcB : 0 < cB)
    (h1 : ∀ s, MeasurableSet s → P (s ∩ A) ≤ ENNReal.ofReal cA * Q (s ∩ A))
    (h2 : ∀ s, MeasurableSet s → P (s \ A) ≤ ENNReal.ofReal cB * Q (s \ A)) :
    (klDiv P Q).toReal ≤ P.real A * Real.log cA + P.real Aᶜ * Real.log cB ∨
      (klDiv P Q).toReal = 0 := by
  by_cases hPQ : P ≪ Q
  swap
  · right; simp [klDiv_of_not_ac hPQ]
  by_cases hint : Integrable (llr P Q) P
  swap
  · right; simp [klDiv_of_not_integrable hint]
  left
  rw [toReal_klDiv_of_measure_eq hPQ (by simp)]
  classical
  have hle : P.rnDeriv Q ≤ᵐ[Q] fun x => if x ∈ A then ENNReal.ofReal cA else ENNReal.ofReal cB := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (P.measurable_rnDeriv Q) ?_
    intro s hs _
    refine (Measure.setLIntegral_rnDeriv_le s).trans ?_
    rw [← measure_inter_add_sdiff s hA, ← lintegral_inter_add_sdiff _ s hA]
    have e1 : ∫⁻ x in s ∩ A, (if x ∈ A then ENNReal.ofReal cA else ENNReal.ofReal cB) ∂Q
        = ENNReal.ofReal cA * Q (s ∩ A) := by
      rw [setLIntegral_congr_fun (hs.inter hA) (g := fun _ => ENNReal.ofReal cA)]
      · simp
      · intro x hx; simp [hx.2]
    have e2 : ∫⁻ x in s \ A, (if x ∈ A then ENNReal.ofReal cA else ENNReal.ofReal cB) ∂Q
        = ENNReal.ofReal cB * Q (s \ A) := by
      rw [setLIntegral_congr_fun (hs.diff hA) (g := fun _ => ENNReal.ofReal cB)]
      · simp
      · intro x hx; simp [hx.2]
    rw [e1, e2]
    exact add_le_add (h1 s hs) (h2 s hs)
  have hg : ∫ x, (A.indicator (fun _ => Real.log cA) x + Aᶜ.indicator (fun _ => Real.log cB) x) ∂P
      = P.real A * Real.log cA + P.real Aᶜ * Real.log cB := by
    rw [integral_add, integral_indicator_const _ hA, integral_indicator_const _ hA.compl]
    · simp [smul_eq_mul]
    · exact (integrable_const _).indicator hA
    · exact (integrable_const _).indicator hA.compl
  rw [← hg]
  refine integral_mono_ae hint ?_ ?_
  · exact ((integrable_const _).indicator hA).add ((integrable_const _).indicator hA.compl)
  · filter_upwards [hPQ.ae_le hle, Measure.rnDeriv_pos hPQ] with x hx hpos
    have hne : P.rnDeriv Q x ≠ ⊤ := by
      intro h; rw [h] at hx; split_ifs at hx <;> simp at hx
    have hpos' : 0 < (P.rnDeriv Q x).toReal := ENNReal.toReal_pos hpos.ne' hne
    rw [llr_def]
    by_cases hxA : x ∈ A
    · simp only [hxA, if_true] at hx
      simp only [indicator_of_mem hxA, Set.indicator_of_notMem (show x ∉ Aᶜ from fun h => h hxA),
        add_zero]
      exact Real.log_le_log hpos' (ENNReal.toReal_le_of_le_ofReal hcA.le hx)
    · simp only [hxA, if_false] at hx
      simp only [Set.indicator_of_notMem hxA, indicator_of_mem (show x ∈ Aᶜ from hxA), zero_add]
      exact Real.log_le_log hpos' (ENNReal.toReal_le_of_le_ofReal hcB.le hx)

noncomputable def U (M : ℝ) : Measure ℝ := volume.restrict (Ioc M (M + 1))

instance (M : ℝ) : IsProbabilityMeasure (U M) := ⟨by simp [U]⟩

noncomputable def PP (δ M : ℝ) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (1 - δ) • (U 0).prod (U 0) + ENNReal.ofReal δ • (U M).prod (U M)

lemma PP_prob {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (M : ℝ) : IsProbabilityMeasure (PP δ M) := by
  constructor
  simp only [PP, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) h0.le]
  simp

lemma PP_integral {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (M : ℝ) (f g : ℝ → ℝ) (hf : Continuous f)
    (hg : Continuous g) :
    Integrable (fun p : ℝ × ℝ => f p.1 * g p.2) (PP δ M) ∧
    ∫ p : ℝ × ℝ, f p.1 * g p.2 ∂(PP δ M) =
      (1 - δ) * ((∫ x in (0:ℝ)..1, f x) * ∫ x in (0:ℝ)..1, g x) +
      δ * ((∫ x in M..(M + 1), f x) * ∫ x in M..(M + 1), g x) := by
  have hi : ∀ N : ℝ, Integrable (fun p : ℝ × ℝ => f p.1 * g p.2) ((U N).prod (U N)) :=
    fun N => Integrable.mul_prod hf.integrableOn_Ioc hg.integrableOn_Ioc
  have hv : ∀ N : ℝ, ∫ p : ℝ × ℝ, f p.1 * g p.2 ∂((U N).prod (U N)) =
      (∫ x in N..(N + 1), f x) * ∫ x in N..(N + 1), g x := by
    intro N
    rw [integral_prod_mul, intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
    rfl
  have hi0 := (hi 0).smul_measure (c := ENNReal.ofReal (1 - δ)) ENNReal.ofReal_ne_top
  have hiM := (hi M).smul_measure (c := ENNReal.ofReal δ) ENNReal.ofReal_ne_top
  refine ⟨hi0.add_measure hiM, ?_⟩
  rw [PP, integral_add_measure hi0 hiM, integral_smul_measure, integral_smul_measure, hv, hv,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal h0.le]
  simp [smul_eq_mul]

lemma PP_map_fst (δ M : ℝ) :
    (PP δ M).map Prod.fst = ENNReal.ofReal (1 - δ) • U 0 + ENNReal.ofReal δ • U M := by
  simp [PP, Measure.map_add, measurable_fst, Measure.map_smul]

lemma PP_map_snd (δ M : ℝ) :
    (PP δ M).map Prod.snd = ENNReal.ofReal (1 - δ) • U 0 + ENNReal.ofReal δ • U M := by
  simp [PP, Measure.map_add, measurable_snd, Measure.map_smul]

lemma PP_ac (δ M : ℝ) : PP δ M ≪ volume := by
  have h : ∀ N : ℝ, (U N).prod (U N) ≪ (volume : Measure (ℝ × ℝ)) := by
    intro N
    rw [Measure.volume_eq_prod, U, Measure.prod_restrict]
    exact Measure.restrict_le_self.absolutelyContinuous
  exact Measure.AbsolutelyContinuous.add_left ((h 0).smul_left _) ((h M).smul_left _)

lemma PP_kl {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (M : ℝ) (hM : 1 ≤ M) :
    (klDiv (PP δ M) (((PP δ M).map Prod.fst).prod ((PP δ M).map Prod.snd))).toReal ≤
      Real.log (1 / (1 - δ)) + δ * Real.log (1 / δ) := by
  have := PP_prob h0 h1 M
  rw [PP_map_fst, PP_map_snd]
  set m := ENNReal.ofReal (1 - δ) • U 0 + ENNReal.ofReal δ • U M with hm
  have hmp : IsProbabilityMeasure m := by
    constructor
    simp only [hm, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) h0.le]
    simp
  set A : Set (ℝ × ℝ) := Iic 1 ×ˢ univ with hAdef
  have hA : MeasurableSet A := measurableSet_Iic.prod MeasurableSet.univ
  have hMA : ((U M).prod (U M)) A = 0 := by
    rw [hAdef, Measure.prod_prod, U, Measure.restrict_apply measurableSet_Iic]
    have : Iic (1:ℝ) ∩ Ioc M (M + 1) = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false]
      intro h; linarith [h.1, h.2.1]
    simp [this]
  have h0A : ((U 0).prod (U 0)) Aᶜ = 0 := by
    have : Aᶜ = Ioi (1:ℝ) ×ˢ (univ : Set ℝ) := by
      ext x; simp [hAdef]
    rw [this, Measure.prod_prod, U, Measure.restrict_apply measurableSet_Ioi]
    have : Ioi (1:ℝ) ∩ Ioc 0 (0 + 1) = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioc, mem_empty_iff_false, iff_false]
      intro h; linarith [h.1, h.2.2]
    rw [this]; simp
  have hQ0 : (ENNReal.ofReal (1 - δ) * ENNReal.ofReal (1 - δ)) • (U 0).prod (U 0) ≤ m.prod m := by
    have hle : ENNReal.ofReal (1 - δ) • U 0 ≤ m := Measure.le_add_right le_rfl
    calc _ = (ENNReal.ofReal (1 - δ) • U 0).prod (ENNReal.ofReal (1 - δ) • U 0) := by
          rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
      _ ≤ m.prod m := Measure.prod_mono hle hle
  have hQM : (ENNReal.ofReal δ * ENNReal.ofReal δ) • (U M).prod (U M) ≤ m.prod m := by
    have hle : ENNReal.ofReal δ • U M ≤ m := Measure.le_add_left le_rfl
    calc _ = (ENNReal.ofReal δ • U M).prod (ENNReal.ofReal δ • U M) := by
          rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
      _ ≤ m.prod m := Measure.prod_mono hle hle
  have hd : 0 < 1 - δ := by linarith
  have key := kl_bound (PP δ M) (m.prod m) A hA (1 / (1 - δ)) (1 / δ) (by positivity)
    (by positivity) ?_ ?_
  · have hPA : (PP δ M).real A ≤ 1 := measureReal_le_one
    have hPAc : (PP δ M).real Aᶜ ≤ δ := by
      have : (PP δ M) Aᶜ ≤ ENNReal.ofReal δ := by
        simp only [PP, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, h0A,
          smul_eq_mul, mul_zero, zero_add]
        calc _ ≤ ENNReal.ofReal δ * 1 := by gcongr; exact prob_le_one
          _ = _ := mul_one _
      exact ENNReal.toReal_le_of_le_ofReal h0.le this
    have hl1 : 0 ≤ Real.log (1 / (1 - δ)) := Real.log_nonneg (by rw [le_div_iff₀ hd]; linarith)
    have hl2 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
    rcases key with key | key
    · refine key.trans ?_
      have a1 := mul_le_mul_of_nonneg_right hPA hl1
      have a2 := mul_le_mul_of_nonneg_right hPAc hl2
      linarith
    · rw [key]; positivity
  · intro s hs
    have e : (PP δ M) (s ∩ A) = ENNReal.ofReal (1 - δ) * ((U 0).prod (U 0)) (s ∩ A) := by
      simp [PP, measure_mono_null inter_subset_right hMA]
    have := hQ0 (s ∩ A)
    simp only [Measure.coe_smul, Pi.smul_apply, smul_eq_mul] at this
    rw [e]
    calc _ = ENNReal.ofReal (1 / (1 - δ)) * (ENNReal.ofReal (1 - δ) * ENNReal.ofReal (1 - δ) *
            ((U 0).prod (U 0)) (s ∩ A)) := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            one_div_mul_cancel hd.ne']
          simp
      _ ≤ _ := by gcongr
  · intro s hs
    have e : (PP δ M) (s \ A) = ENNReal.ofReal δ * ((U M).prod (U M)) (s \ A) := by
      simp [PP, measure_mono_null (show s \ A ⊆ Aᶜ from fun x hx => hx.2) h0A]
    have := hQM (s \ A)
    simp only [Measure.coe_smul, Pi.smul_apply, smul_eq_mul] at this
    rw [e]
    calc _ = ENNReal.ofReal (1 / δ) * (ENNReal.ofReal δ * ENNReal.ofReal δ *
            ((U M).prod (U M)) (s \ A)) := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            one_div_mul_cancel h0.ne']
          simp
      _ ≤ _ := by gcongr

lemma PP_moments {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (M : ℝ) :
    MemLp Prod.fst 2 (PP δ M) ∧ MemLp Prod.snd 2 (PP δ M) ∧
    cov[Prod.fst, Prod.snd; PP δ M] = δ * (1 - δ) * M ^ 2 ∧
    Var[Prod.fst; PP δ M] = 1 / 12 + δ * (1 - δ) * M ^ 2 ∧
    Var[Prod.snd; PP δ M] = 1 / 12 + δ * (1 - δ) * M ^ 2 := by
  have := PP_prob h0 h1 M
  have c1 : Continuous (fun _ : ℝ => (1 : ℝ)) := continuous_const
  have cx : Continuous (fun x : ℝ => x) := continuous_id
  have cq : Continuous (fun x : ℝ => x ^ 2) := by fun_prop
  have i1 : ∀ a b : ℝ, ∫ x in a..b, x = (b ^ 2 - a ^ 2) / 2 := fun a b => integral_id
  have i2 : ∀ a b : ℝ, ∫ x in a..b, x ^ 2 = (b ^ 3 - a ^ 3) / 3 := by
    intro a b; rw [integral_pow]; norm_num
  have i0 : ∀ a b : ℝ, ∫ _ in a..b, (1 : ℝ) = b - a := fun a b => by simp
  obtain ⟨-, ex⟩ := PP_integral h0 h1 M _ _ cx c1
  obtain ⟨-, ey⟩ := PP_integral h0 h1 M _ _ c1 cx
  obtain ⟨ixx, exx⟩ := PP_integral h0 h1 M _ _ cq c1
  obtain ⟨iyy, eyy⟩ := PP_integral h0 h1 M _ _ c1 cq
  obtain ⟨-, exy⟩ := PP_integral h0 h1 M _ _ cx cx
  simp only [i0, i1, i2, mul_one, one_mul] at ex ey exx eyy exy ixx iyy
  have mx : MemLp Prod.fst 2 (PP δ M) :=
    (memLp_two_iff_integrable_sq measurable_fst.aestronglyMeasurable).2 ixx
  have my : MemLp Prod.snd 2 (PP δ M) :=
    (memLp_two_iff_integrable_sq measurable_snd.aestronglyMeasurable).2 iyy
  refine ⟨mx, my, ?_, ?_, ?_⟩
  · rw [covariance_eq_sub mx my]
    simp only [Pi.mul_apply]
    rw [ex, ey, exy]; ring
  · rw [variance_eq_sub mx]
    simp only [Pi.pow_apply]
    rw [ex, exx]; ring
  · rw [variance_eq_sub my]
    simp only [Pi.pow_apply]
    rw [ey, eyy]; ring

end OMA.Aux236505

open MeasureTheory ProbabilityTheory InformationTheory in
theorem OMA.solution : type_of% @OMA.S_mo_236505.main := by
  intro ε hε
  set t : ℝ := min (ε / 4) (1 / 2) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 2 := min_le_right _ _
  have ht2 : t ≤ ε / 4 := min_le_left _ _
  set δ : ℝ := t ^ 2 with hδ
  have h0 : 0 < δ := by positivity
  have hδt : δ ≤ t / 2 := by rw [hδ]; nlinarith
  have h1 : δ < 1 := by linarith
  have hd : 0 < 1 - δ := by linarith
  set M : ℝ := max 1 (1 / (ε * (δ * (1 - δ)))) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : 1 / (ε * (δ * (1 - δ))) ≤ M := le_max_right _ _
  obtain ⟨mx, my, hc, hvx, hvy⟩ := OMA.Aux236505.PP_moments h0 h1 M
  refine ⟨OMA.Aux236505.PP δ M, OMA.Aux236505.PP_prob h0 h1 M, OMA.Aux236505.PP_ac δ M, mx, my,
    ?_, ?_⟩
  · rw [hc, hvx, hvy, Real.sqrt_mul_self (by positivity)]
    set c := δ * (1 - δ) * M ^ 2 with hcdef
    have hcε : 1 ≤ c * ε := by
      have hp : 0 < ε * (δ * (1 - δ)) := by positivity
      rw [div_le_iff₀ hp] at hM2
      have : M ≤ M ^ 2 := by nlinarith
      have hp2 : 0 ≤ ε * (δ * (1 - δ)) := hp.le
      nlinarith [mul_le_mul_of_nonneg_right this hp2]
    have hcpos : 0 < c := by positivity
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · refine (OMA.Aux236505.PP_kl h0 h1 M hM1).trans_lt ?_
    have e1 : Real.log (1 / (1 - δ)) ≤ 1 / (1 - δ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have e1' : 1 / (1 - δ) - 1 ≤ t := by
      rw [sub_le_iff_le_add, div_le_iff₀ hd]; nlinarith
    have e2 : δ * Real.log (1 / δ) ≤ 2 * t := by
      have : Real.log (1 / δ) = 2 * Real.log (1 / t) := by
        rw [hδ, one_div, ← inv_pow, Real.log_pow, one_div]; norm_num
      rw [this]
      have e3 : Real.log (1 / t) ≤ 1 / t - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have e4 : δ * (1 / t) = t := by rw [hδ]; field_simp
      nlinarith
    linarith
