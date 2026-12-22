import OMAStatements.S_mo_348715
import Mathlib
-- ID: mo-348715
-- UTC: 2026-12-22T19:59:48Z
-- SHA: 6ec7f5a90d0833f8a98a4dbfab407cb2f9c241ac
-- Model: GPT-6

open OMA.S_mo_348715
open MeasureTheory Set TopologicalSpace Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_348715.main := by
  classical
  intro E _ _ _ m _
  obtain ⟨b, hb, _, hbase⟩ := exists_countable_basis E
  let : Countable b := hb.to_subtype
  let C (s : Finset b) : Set E := ⋂ j ∈ s, (j.val)ᶜ
  have closed (s : Finset b) : IsClosed (C s) :=
    isClosed_iInter fun j => isClosed_iInter fun _ => (hbase.isOpen j.property).isClosed_compl
  have hpi : IsPiSystem (range C) := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
    refine ⟨s ∪ t, ?_⟩
    ext x
    simp [C, or_imp, forall_and]
  have gen : m = MeasurableSpace.generateFrom (range C) := by
    apply le_antisymm
    · rw [BorelSpace.measurable_eq (α := E), hbase.borel_eq_generateFrom]
      apply MeasurableSpace.generateFrom_le
      intro U hU
      have h := MeasurableSpace.measurableSet_generateFrom
        (mem_range_self (f := C) {⟨U, hU⟩})
      simpa only [C, Finset.mem_singleton, iInter_iInter_eq_left, compl_compl] using h.compl
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨s, rfl⟩
      exact (closed s).measurableSet
  let I := Finset b × ℕ
  let g (i : I) := thickenedIndicator (δ := (1 : ℝ) / (i.2 + 1)) (by positivity) (C i.1)
  let f (i : I) : BoundedContinuousFunction E ℝ :=
    BoundedContinuousFunction.comp NNReal.toReal NNReal.isometry_coe.lipschitz (g i)
  let J (i : I) (μ : ProbabilityMeasure E) := ∫ x, f i x ∂μ.toMeasure
  have bound (i : I) (μ : ProbabilityMeasure E) : ‖J i μ‖ ≤ 1 := by
    have H (x : E) : ‖f i x‖ ≤ 1 := by
      change ‖(g i x : ℝ)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast (show g i x ≤ 1 from thickenedIndicator_le_one _ _ _)
    simpa [J] using norm_integral_le_of_norm_le_const
      (μ := μ.toMeasure) (f := ⇑(f i)) (ae_of_all _ H)
  have sep (μ ν : ProbabilityMeasure E) (h : ∀ i, J i μ = J i ν) : μ = ν := by
    apply ProbabilityMeasure.toMeasure_injective
    refine ext_of_generate_finite _ gen hpi ?_ (by simp)
    rintro _ ⟨s, rfl⟩
    have lim (ξ : ProbabilityMeasure E) :
        Tendsto (fun n => J (s, n) ξ) atTop (𝓝 (ξ.toMeasure.real (C s))) :=
      tendsto_integral_thickenedIndicator_of_isClosed ξ.toMeasure (closed s)
        (δs := fun n => (1 : ℝ) / (n + 1)) (fun _ => by positivity)
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (tendsto_nhds_unique (lim μ) ((lim ν).congr (fun n => (h (s,n)).symm)))
  obtain ⟨w, hw, _, hs, _⟩ := NNReal.exists_pos_sum_of_countable one_ne_zero I
  have summ := (NNReal.hasSum_coe.mpr hs).summable
  let V := fun _ : I => ℝ
  let T (i : I) (μ : ProbabilityMeasure E) : lp V 2 :=
    lp.single 2 i ((w i : ℝ) * J i μ)
  have major (i : I) (μ : ProbabilityMeasure E) : ‖T i μ‖ ≤ (w i : ℝ) := by
    unfold T
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_mul,
      Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact mul_le_of_le_one_right (NNReal.coe_nonneg _) (bound i μ)
  let F (μ : ProbabilityMeasure E) := ∑' i, T i μ
  have cont : Continuous F := by
    refine continuous_tsum (f := T) ?_ summ major
    intro i
    exact (lp.isometry_single (E := V) (p := 2) i).continuous.comp
      (continuous_const.mul (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (f i)))
  have coord (μ : ProbabilityMeasure E) (i : I) : F μ i = (w i : ℝ) * J i μ := by
    change lp.evalCLM ℝ V 2 i (∑' j, T j μ) = _
    have ht : Summable (fun j => T j μ) := .of_norm_bounded summ (fun j => major j μ)
    rw [ContinuousLinearMap.map_tsum _ ht, tsum_eq_single i]
    · exact lp.single_apply_self (E := V) 2 i ((w i : ℝ) * J i μ)
    · intro j hj
      exact lp.single_apply_ne (E := V) 2 j ((w j : ℝ) * J j μ) (Ne.symm hj)
  have inj : Function.Injective F := by
    intro μ ν e
    apply sep μ ν
    intro i
    apply mul_left_cancel₀ (show (w i : ℝ) ≠ 0 from (NNReal.coe_pos.mpr (hw i)).ne')
    rw [← coord, ← coord, e]
  refine ⟨MetricSpace.induced F inj inferInstance, ?_, ?_⟩
  · exact (cont.comp continuous_fst).dist (cont.comp continuous_snd)
  intro Q θ hn hc hQ
  have cv : Convex ℝ (F '' Q) := by
    rintro _ ⟨μ, hμ, rfl⟩ _ ⟨ν, hν, rfl⟩ a d ha hd had
    let a' : ℝ≥0 := ⟨a, ha⟩
    let d' : ℝ≥0 := ⟨d, hd⟩
    have hsum : a' + d' = 1 := NNReal.eq had
    refine ⟨_, hQ hμ hν a' d' hsum, ?_⟩
    apply lp.ext
    funext i
    change F (mixture a' d' hsum μ ν) i = a * F μ i + d * F ν i
    rw [coord, coord, coord]
    have mix : J i (mixture a' d' hsum μ ν) = a * J i μ + d * J i ν := by
      change (∫ x, f i x ∂((a' : ℝ≥0∞) • μ.toMeasure + (d' : ℝ≥0∞) • ν.toMeasure)) = _
      rw [integral_add_measure (((f i).integrable μ.toMeasure).smul_measure (c := (a' : ℝ≥0∞)) ENNReal.coe_ne_top)
        (((f i).integrable ν.toMeasure).smul_measure (c := (d' : ℝ≥0∞)) ENNReal.coe_ne_top),
        integral_smul_measure, integral_smul_measure, ENNReal.coe_toReal, ENNReal.coe_toReal]
      rfl
    rw [mix]
    ring
  obtain ⟨v, hv, he⟩ := exists_norm_eq_iInf_of_complete_convex (hn.image F)
    (hc.image cont).isComplete cv (F θ)
  obtain ⟨p, hp, rfl⟩ := hv
  refine ⟨p, hp, ?_⟩
  intro μ hμ
  have hi := (norm_eq_iInf_iff_real_inner_le_zero cv (mem_image_of_mem F hp)).mp he
    (F μ) (mem_image_of_mem F hμ)
  change dist (F p) (F θ) ^ 2 + dist (F μ) (F p) ^ 2 ≤ dist (F μ) (F θ) ^ 2
  rw [dist_comm (F p), dist_comm (F μ) (F θ), dist_eq_norm, dist_eq_norm, dist_eq_norm]
  have e := norm_sub_sq_real (F θ - F p) (F μ - F p)
  rw [sub_sub_sub_cancel_right] at e
  linarith
