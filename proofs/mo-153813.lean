import OMAStatements.S_mo_153813
import Mathlib

-- Problem: mo-153813
-- Upstream: https://mathoverflow.net/questions/153813
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux153813

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem optimal {α : Type*} [MeasurableSpace α] (μ : Measure α) (p : α → ℝ≥0∞)
    (hp : Measurable p) (τ : ℝ≥0) (hτ : 0 < τ) (A : Set α) (hA : MeasurableSet A)
    (hle : (μ.withDensity p) {x | (τ : ℝ≥0∞) ≤ p x} ≤ (μ.withDensity p) A)
    (hfin : (μ.withDensity p) {x | (τ : ℝ≥0∞) ≤ p x} ≠ ∞) :
    μ {x | (τ : ℝ≥0∞) ≤ p x} ≤ μ A := by
  set S := {x | (τ : ℝ≥0∞) ≤ p x} with hSdef
  have hS : MeasurableSet S := measurableSet_le measurable_const hp
  set P := μ.withDensity p
  have ha : (τ : ℝ≥0∞) * μ (S \ A) ≤ P (S \ A) := by
    rw [withDensity_apply _ (hS.diff hA), ← setLIntegral_const]
    exact setLIntegral_mono hp (fun x hx => hx.1)
  have hb : P (A \ S) ≤ (τ : ℝ≥0∞) * μ (A \ S) := by
    rw [withDensity_apply _ (hA.diff hS), ← setLIntegral_const]
    refine setLIntegral_mono measurable_const (fun x hx => ?_)
    have : ¬ ((τ : ℝ≥0∞) ≤ p x) := hx.2
    exact (not_le.1 this).le
  have hc : P (S \ A) ≤ P (A \ S) := by
    have h1 := measure_inter_add_sdiff (μ := P) S hA
    have h2 := measure_inter_add_sdiff (μ := P) A hS
    rw [Set.inter_comm] at h2
    have hne : P (S ∩ A) ≠ ∞ := ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_left)
    refine (ENNReal.add_le_add_iff_left hne).1 ?_
    rw [h1, h2]; exact hle
  have hd : μ (S \ A) ≤ μ (A \ S) :=
    (ENNReal.mul_le_mul_iff_right (by exact_mod_cast hτ.ne') ENNReal.coe_ne_top).1
      ((ha.trans hc).trans hb)
  calc μ S = μ (S ∩ A) + μ (S \ A) := (measure_inter_add_sdiff S hA).symm
    _ ≤ μ (A ∩ S) + μ (A \ S) := by rw [Set.inter_comm]; gcongr
    _ = μ A := measure_inter_add_sdiff A hS

end OMA.Aux153813

open scoped ENNReal NNReal in
open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_153813.main := by
  intro n p hp hint hnull α hα0 hα1
  set μ : Measure (Fin n → ℝ) := volume with hμ
  set P := μ.withDensity p with hPdef
  have hPuniv : P Set.univ = 1 := by
    rw [hPdef, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hint
  have : IsProbabilityMeasure P := ⟨hPuniv⟩
  have hac : P ≪ μ := withDensity_absolutelyContinuous μ p
  have hinfμ : μ {x | p x = ∞} = 0 := by
    have h := ae_lt_top hp (by rw [hint]; exact ENNReal.one_ne_top)
    rw [ae_iff] at h
    simpa [not_lt, top_le_iff] using h
  have hinf : P {x | p x = ∞} = 0 := hac hinfμ
  have hzero : P {x | p x = 0} = 0 := by
    rw [hPdef, withDensity_apply _ (measurableSet_eq_fun hp measurable_const)]
    refine le_antisymm ?_ (zero_le)
    calc ∫⁻ x in {x | p x = 0}, p x ∂μ ≤ ∫⁻ x in {x | p x = 0}, 0 ∂μ :=
          setLIntegral_mono measurable_const (fun x hx => le_of_eq hx)
      _ = 0 := by simp
  have hnullP : ∀ t : ℝ≥0, 0 < t → P {x | p x = (t : ℝ≥0∞)} = 0 :=
    fun t ht => hac (hnull t ht)
  have h0inf : P ({x | p x = 0} ∪ {x | p x = ∞}) = 0 := measure_union_null hzero hinf
  set f : (Fin n → ℝ) → ℝ := fun x => (p x).toReal with hfdef
  have hf : Measurable f := hp.ennreal_toReal
  set ν : Measure ℝ := P.map f with hνdef
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hf.aemeasurable
  have hν : ∀ s, MeasurableSet s → ν s = P (f ⁻¹' s) := fun s hs => Measure.map_apply hf hs
  have hatom : ∀ a : ℝ, ν {a} = 0 := by
    intro a
    rw [hν _ (measurableSet_singleton a)]
    rcases lt_trichotomy a 0 with ha | ha | ha
    · have : f ⁻¹' {a} = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro h
        have := ENNReal.toReal_nonneg (a := p x)
        simp only [hfdef] at h
        linarith
      rw [this, measure_empty]
    · subst ha
      refine measure_mono_null (fun x hx => ?_) h0inf
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hfdef] at hx
      rcases (ENNReal.toReal_eq_zero_iff (p x)).1 hx with h | h
      · exact Or.inl h
      · exact Or.inr h
    · refine measure_mono_null (fun x hx => ?_) (hnullP a.toNNReal (Real.toNNReal_pos.2 ha))
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hfdef] at hx
      have hne : p x ≠ ∞ := by
        intro h; rw [h] at hx; simp at hx; linarith
      show p x = ENNReal.ofReal a
      rw [← hx, ENNReal.ofReal_toReal hne]
  set F := cdf ν with hFdef
  have hFcont : Continuous F := by
    refine continuous_iff_continuousAt.2 fun a => ?_
    refine (F.mono.continuousAt_iff_leftLim_eq_rightLim).2 ?_
    rw [F.rightLim_eq]
    have h := F.measure_singleton a
    rw [hFdef, measure_cdf, hatom, eq_comm, ENNReal.ofReal_eq_zero] at h
    exact le_antisymm (F.mono.leftLim_le le_rfl) (by linarith)
  have hF0 : F 0 = 0 := by
    rw [hFdef, cdf_eq_real, measureReal_def, hν _ measurableSet_Iic]
    have : P (f ⁻¹' Set.Iic 0) = 0 := by
      refine measure_mono_null (fun x hx => ?_) h0inf
      simp only [Set.mem_preimage, Set.mem_Iic, hfdef] at hx
      have := le_antisymm hx ENNReal.toReal_nonneg
      rcases (ENNReal.toReal_eq_zero_iff (p x)).1 this with h | h
      · exact Or.inl h
      · exact Or.inr h
    rw [this]; rfl
  obtain ⟨b, hb, hb0⟩ :=
    (((tendsto_order.1 (tendsto_cdf_atTop ν)).1 α hα1).and (Filter.eventually_ge_atTop 0)).exists
  obtain ⟨t, ⟨ht0, -⟩, hFt⟩ :=
    intermediate_value_Icc hb0 hFcont.continuousOn (show α ∈ Set.Icc (F 0) (F b) from
      ⟨by rw [hF0]; exact hα0.le, hb.le⟩)
  have htpos : 0 < t := by
    rcases ht0.lt_or_eq with h | h
    · exact h
    · subst h; rw [hF0] at hFt; linarith
  set τ : ℝ≥0 := t.toNNReal with hτdef
  have hτpos : 0 < τ := Real.toNNReal_pos.2 htpos
  have hτ : (τ : ℝ≥0∞) = ENNReal.ofReal t := rfl
  have hIic : ν (Set.Iic t) = ENNReal.ofReal α := by
    rw [← hFt, hFdef, cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hIoi : ν (Set.Ioi t) = ENNReal.ofReal (1 - α) := by
    rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, hIic,
      ENNReal.ofReal_sub 1 hα0.le, ENNReal.ofReal_one]
  have hSmeas : MeasurableSet {x | (τ : ℝ≥0∞) ≤ p x} := measurableSet_le measurable_const hp
  have hPS : P {x | (τ : ℝ≥0∞) ≤ p x} = ENNReal.ofReal (1 - α) := by
    rw [← hIoi, hν _ measurableSet_Ioi]
    apply le_antisymm
    · have hsub : {x | (τ : ℝ≥0∞) ≤ p x} ⊆
          f ⁻¹' Set.Ioi t ∪ ({x | p x = (τ : ℝ≥0∞)} ∪ {x | p x = ∞}) := by
        intro x hx
        by_cases h1 : p x = ∞
        · exact Or.inr (Or.inr h1)
        by_cases h2 : p x = τ
        · exact Or.inr (Or.inl h2)
        left
        simp only [Set.mem_preimage, Set.mem_Ioi, hfdef]
        have : (τ : ℝ≥0∞) < p x := lt_of_le_of_ne hx (Ne.symm h2)
        rw [hτ] at this
        exact (ENNReal.ofReal_lt_iff_lt_toReal htpos.le h1).1 this
      calc P {x | (τ : ℝ≥0∞) ≤ p x}
          ≤ P (f ⁻¹' Set.Ioi t ∪ ({x | p x = (τ : ℝ≥0∞)} ∪ {x | p x = ∞})) := measure_mono hsub
        _ ≤ P (f ⁻¹' Set.Ioi t) + P ({x | p x = (τ : ℝ≥0∞)} ∪ {x | p x = ∞}) :=
          measure_union_le _ _
        _ = P (f ⁻¹' Set.Ioi t) := by
          rw [measure_union_null (hnullP τ hτpos) hinf, add_zero]
    · refine measure_mono (fun x hx => ?_)
      simp only [Set.mem_preimage, Set.mem_Ioi, hfdef] at hx
      have hne : p x ≠ ∞ := by
        intro h; rw [h] at hx; simp at hx; linarith
      show (τ : ℝ≥0∞) ≤ p x
      rw [hτ]
      exact (ENNReal.ofReal_le_iff_le_toReal hne).2 hx.le
  refine ⟨τ, hτpos, hPS, fun A hA hPA => ?_⟩
  exact OMA.Aux153813.optimal μ p hp τ hτpos A hA (hPS ▸ hPA) (measure_ne_top _ _)
