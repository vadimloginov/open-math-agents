import OMAStatements.S_mo_122407
import Mathlib

-- Problem: mo-122407
-- Upstream: https://mathoverflow.net/questions/122407
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open OMA.S_mo_122407

namespace OMA.Aux_mo_122407

lemma line {f d : ℝ → ℝ} (hd : Continuous d) (hf : ∀ t, HasDerivAt f (d t) t)
    {s : Set ℝ} (hs : MeasurableSet s) (h0 : volume s = 0) :
    ∀ᵐ t, f t ∈ s → d t = 0 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  rw [ae_iff]
  apply measure_null_of_locally_null
  intro x hx
  have hn : d x ≠ 0 := fun h => hx fun _ => h
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hd.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hn))
  have hi : InjOn f (Ioo a b) := by
    rcases hn.lt_or_gt with h | h
    · apply (strictAntiOn_of_deriv_neg (convex_Ioo a b) hc.continuousOn ?_).injOn
      intro y hy
      rw [(hf y).deriv]
      by_contra! h'
      obtain ⟨z,hz,hz'⟩ := (convex_Ioo a b).isPreconnected.intermediate_value
        hab (interior_subset hy) hd.continuousOn ⟨h.le,h'⟩
      exact hsub hz hz'
    · apply (strictMonoOn_of_deriv_pos (convex_Ioo a b) hc.continuousOn ?_).injOn
      intro y hy
      rw [(hf y).deriv]
      by_contra! h'
      obtain ⟨z,hz,hz'⟩ := (convex_Ioo a b).isPreconnected.intermediate_value
        (interior_subset hy) hab hd.continuousOn ⟨h',h.le⟩
      exact hsub hz hz'
  let A := Ioo a b ∩ f ⁻¹' s
  have hm : MeasurableSet A := measurableSet_Ioo.inter (hc.measurable hs)
  refine ⟨A, mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨_, Ioo_mem_nhds hab.1 hab.2, fun y hy => ⟨hy.1, by
      by_contra h
      exact hy.2 fun e => (h e).elim⟩⟩, ?_⟩
  have he := lintegral_image_eq_lintegral_abs_deriv_mul hm
    (fun t _ => (hf t).hasDerivWithinAt) (hi.mono inter_subset_left) (fun _ => 1)
  have hz : volume (f '' A) = 0 := measure_mono_null (image_subset_iff.mpr inter_subset_right) h0
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul, hz, mul_one] at he
  have hae := (lintegral_eq_zero_iff (hd.abs.measurable.ennreal_ofReal)).mp he.symm
  by_contra h
  have : NeZero (volume.restrict A) := ⟨by simpa using h⟩
  obtain ⟨y,hy,hy'⟩ := ((ae_restrict_mem hm).and hae).exists
  exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (hsub hy.1))).ne' hy'

lemma direction {n : ℕ} (u : Point n → ℝ) (hu : ContDiff ℝ 1 u)
    {s : Set ℝ} (hs : MeasurableSet s) (h0 : volume s = 0) (v : Point n) :
    ∀ᵐ x, u x ∈ s → fderiv ℝ u x v = 0 := by
  let P := fun x => u x ∈ s → fderiv ℝ u x v = 0
  have hd := (hu.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))
  have hm : MeasurableSet {x | P x} :=
    (hu.continuous.measurable hs).compl.union (hd.measurable (measurableSet_singleton 0)) |>.congr
      (by ext x; simp [P, imp_iff_not_or])
  have ha : ∀ᵐ x : Point n, ∀ᵐ t : ℝ, P (x + t • v) := by
    refine Eventually.of_forall fun x => line (f := fun t => u (x + t • v))
      (d := fun t => fderiv ℝ u (x + t • v) v) (hd.comp (by fun_prop)) ?_ hs h0
    intro t
    have ht : HasDerivAt (fun r : ℝ => x + r • v) v t := by
      simpa using (((hasDerivAt_id' t).smul_const v).const_add x)
    exact (hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t ht
  obtain ⟨t, ht⟩ := ((Measure.ae_ae_comm
    (p := fun (x : Point n) (t : ℝ) => P (x + t • v))
    ((show Measurable (fun z : Point n × ℝ => z.1 + z.2 • v) by fun_prop) hm)).mp ha).exists
  filter_upwards [(quasiMeasurePreserving_add_right volume (-(t • v))).ae ht] with x hx
  simpa only [neg_add_cancel_right] using hx

lemma splitGraph {n : ℕ} (μ : Measure (ℝ × Point n)) [SigmaFinite μ]
    (h : μ.fst ≪ volume) :
    ∃ σ : Kernel ℝ (Point n), IsSFiniteKernel σ ∧ Measure.compProd volume σ = μ := by
  obtain ⟨ν, hν, h₁, h₂⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  have hν' : ν.fst ≪ volume := (h₂.map measurable_fst).trans h
  let κ := ν.condKernel
  let ρ := Measure.compProd volume κ
  have : SigmaFinite ρ := by
    apply SigmaFinite.of_map ρ measurable_fst.aemeasurable
    change SigmaFinite (Measure.compProd volume κ).fst
    rw [Measure.fst_compProd]
    infer_instance
  have hac : μ ≪ ρ := by
    apply h₁.trans
    have he : Measure.compProd ν.fst κ = ν := ν.disintegrate κ
    exact he ▸ (show Measure.compProd ν.fst κ ≪ ρ from hν'.compProd_left κ)
  let f := fun (t : ℝ) (x : Point n) => ((μ.rnDeriv ρ (t,x)).toNNReal : ℝ≥0∞)
  have hm : Measurable (Function.uncurry f) :=
    (μ.measurable_rnDeriv ρ).ennreal_toNNReal.coe_nnreal_ennreal
  have hi : IsSFiniteKernel (κ.withDensity f) :=
    Kernel.IsSFiniteKernel.withDensity κ fun _ _ => ENNReal.coe_ne_top
  refine ⟨_, hi, ?_⟩
  rw [Measure.compProd_withDensity hm]
  refine Eq.trans (withDensity_congr_ae ?_) (μ.withDensity_rnDeriv_eq ρ hac)
  filter_upwards [μ.rnDeriv_lt_top ρ] with p hp
  exact ENNReal.coe_toNNReal hp.ne

end OMA.Aux_mo_122407

open OMA.Aux_mo_122407

theorem OMA.solution : type_of% @OMA.S_mo_122407.main := by
  intro n k X hX _ u hu
  let J := horizontalJacobian X u
  have hd := hu.continuous_fderiv one_ne_zero
  have hJ : Measurable J := by
    have hc (i : Fin k) := hd.clm_apply (hX i).continuous
    unfold J horizontalJacobian
    exact (Continuous.sqrt (continuous_finsetSum _ fun i _ => (hc i).pow 2)).measurable.ennreal_ofReal
  let G := fun x => (u x, x)
  have hg : Measurable G := hu.continuous.measurable.prodMk measurable_id
  let μ := (volume.withDensity J).map G
  have : SigmaFinite (volume.withDensity J) :=
    SigmaFinite.withDensity_of_ne_top (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)
  have : SigmaFinite μ := (hg.measurableEmbedding fun _ _ h => congrArg Prod.snd h).sigmaFinite_map
  have hac : μ.fst ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [Measure.fst_apply hs, Measure.map_apply hg (measurable_fst hs)]
    apply measure_eq_zero_iff_ae_notMem.mpr
    rw [ae_withDensity_iff hJ]
    filter_upwards [ae_all_iff.mpr (fun i : Fin n =>
      direction u hu hs h0 (Pi.basisFun ℝ (Fin n) i))] with x hx
    intro hn hu'
    have hz : (fderiv ℝ u x).toLinearMap = 0 := by
      apply (Pi.basisFun ℝ (Fin n)).ext
      exact fun i => hx i hu'
    have hz' : fderiv ℝ u x = 0 := by
      ext v
      exact DFunLike.congr_fun hz v
    exact hn (by simp [J, horizontalJacobian, hz'])
  obtain ⟨σ,hσ,he⟩ := splitGraph μ hac
  refine ⟨σ,hσ,?_,?_,he⟩
  · apply Measure.ae_ae_of_ae_compProd (p := fun p => u p.2 = p.1 ∧ 0 < J p.2)
    rw [he]
    apply ae_map_iff hg.aemeasurable
      ((measurableSet_eq_fun (hu.continuous.measurable.comp measurable_snd) measurable_fst).inter
        (measurableSet_lt measurable_const (hJ.comp measurable_snd))) |>.mpr
    rw [ae_withDensity_iff hJ]
    exact Eventually.of_forall fun _ h => ⟨rfl, pos_iff_ne_zero.mpr h⟩
  · intro w hw
    refine Eq.trans ?_ (Measure.lintegral_compProd (μ := volume) (κ := σ) (hw.comp measurable_snd))
    rw [he]
    unfold μ
    rw [lintegral_map (hw.comp measurable_snd) hg]
    change _ = ∫⁻ x, w x ∂volume.withDensity J
    rw [lintegral_withDensity_eq_lintegral_mul _ hJ hw]
    exact lintegral_congr fun x => mul_comm _ _
