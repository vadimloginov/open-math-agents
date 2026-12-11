import OMAStatements.S_mo_391529
import Mathlib

-- Problem: mo-391529
-- Upstream: https://mathoverflow.net/questions/391529
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_391529

open OMA.S_mo_391529 MeasureTheory Measure Set
open scoped ENNReal NNReal ContDiff Pointwise

lemma changed_apply {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] (e : E n ≃L[ℝ] V) (d : ℕ) (a : ℝ≥0)
    {s : Set (E n)} (hs : MeasurableSet s) :
    changedHausdorff e d a s = (a : ℝ≥0∞) * μH[(d : ℝ)] (e '' s) := by
  rw [changedHausdorff, Measure.map_apply e.symm.continuous.measurable hs,
    hausdorff, Measure.coe_nnreal_smul_apply]
  have h : e.symm ⁻¹' s = e '' s := (e.toEquiv.image_eq_preimage_symm s).symm
  rw [h]

lemma changed_bounds {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] (e : E n ≃L[ℝ] V) (d : ℕ) (a : ℝ≥0)
    (s : Set (E n)) :
    ∃ k l : ℝ≥0,
      (changedHausdorff e d a).restrict s ≤ (k : ℝ≥0∞) • (hausdorff (E n) d a).restrict s ∧
      (hausdorff (E n) d a).restrict s ≤ (l : ℝ≥0∞) • (changedHausdorff e d a).restrict s := by
  refine ⟨‖e.toContinuousLinearMap‖₊ ^ d, ‖e.symm.toContinuousLinearMap‖₊ ^ d, ?_, ?_⟩
  · rw [← Measure.restrict_smul]
    apply Measure.restrict_mono Subset.rfl
    apply Measure.le_iff.mpr
    intro t ht
    rw [changed_apply e d a ht, Measure.smul_apply, hausdorff, Measure.coe_nnreal_smul_apply]
    have h := e.lipschitz.hausdorffMeasure_image_le (d := (d : ℝ)) (by positivity) t
    rw [ENNReal.rpow_natCast] at h
    simp only [smul_eq_mul, ENNReal.coe_pow]
    calc
      _ ≤ (a : ℝ≥0∞) * ((‖e.toContinuousLinearMap‖₊ : ℝ≥0∞) ^ d * μH[(d : ℝ)] t) :=
        by gcongr
      _ = _ := by ac_rfl
  · rw [← Measure.restrict_smul]
    apply Measure.restrict_mono Subset.rfl
    apply Measure.le_iff.mpr
    intro t ht
    rw [Measure.smul_apply, hausdorff, Measure.coe_nnreal_smul_apply, changed_apply e d a ht]
    have h := e.symm.lipschitz.hausdorffMeasure_image_le (d := (d : ℝ)) (by positivity) (e '' t)
    rw [e.symm_image_image, ENNReal.rpow_natCast] at h
    simp only [smul_eq_mul, ENNReal.coe_pow]
    calc
      _ ≤ (a : ℝ≥0∞) * ((‖e.symm.toContinuousLinearMap‖₊ : ℝ≥0∞) ^ d * μH[(d : ℝ)] (e '' t)) :=
        by gcongr
      _ = _ := by ac_rfl

lemma scaled_haar {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] {a : ℝ≥0} (ha : 0 < a) :
    (hausdorff V (Module.finrank ℝ V) a).IsAddHaarMeasure := by
  unfold hausdorff
  change ((a : ℝ≥0∞) • (μH[(Module.finrank ℝ V : ℝ)] : Measure V)).IsAddHaarMeasure
  exact Measure.IsAddHaarMeasure.smul _ (by simpa using ha.ne') (by simp)

lemma changed_top {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] (e : E n ≃L[ℝ] V) {a : ℝ≥0} (ha : 0 < a) :
    ∃ c : ℝ≥0, 0 < c ∧ changedHausdorff e n a = c • hausdorff (E n) n a := by
  let _ : FiniteDimensional ℝ V := e.toLinearEquiv.finiteDimensional
  have hn : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  have hv : Module.finrank ℝ V = n := e.toLinearEquiv.finrank_eq.symm.trans hn
  have : (hausdorff (E n) n a).IsAddHaarMeasure := by
    simpa only [finrank_euclideanSpace_fin] using (scaled_haar (V := E n) ha)
  have : (hausdorff V n a).IsAddHaarMeasure := by
    simpa only [hv] using (scaled_haar (V := V) ha)
  have : (changedHausdorff e n a).IsAddHaarMeasure :=
    e.symm.isAddHaarMeasure_map (hausdorff V n a)
  exact ⟨_, addHaarScalarFactor_pos_of_isAddHaarMeasure (changedHausdorff e n a)
      (hausdorff (E n) n a), isAddLeftInvariant_eq_smul (changedHausdorff e n a) (hausdorff (E n) n a)⟩

lemma transport : GreenTransport := by
  unfold GreenTransport
  intro n V _ _ _ _ e a b ha hb Ω normal
  dsimp only
  intro hσ hGreen
  obtain ⟨c, hc, hμ⟩ := changed_top e ha
  have hμ' : (changedHausdorff e (n + 1) a).restrict Ω =
      c • (hausdorff (E (n + 1)) (n + 1) a).restrict Ω := by
    rw [hμ, Measure.restrict_smul]
  obtain ⟨k, l, hk, hl⟩ := changed_bounds e n b (frontier Ω)
  let ν₀ := (hausdorff (E (n + 1)) n b).restrict (frontier Ω)
  let ν := (changedHausdorff e n b).restrict (frontier Ω)
  change SigmaFinite ν₀ at hσ
  have : SigmaFinite ν₀ := hσ
  have : SigmaFinite (k • ν₀) := inferInstance
  have : SigmaFinite ν := Measure.sigmaFinite_of_le (k • ν₀) hk
  have h01 : ν₀ ≪ ν := Measure.absolutelyContinuous_of_le_smul hl
  have h10 : ν ≪ ν₀ := Measure.absolutelyContinuous_of_le_smul hk
  refine ⟨c, hc, hμ', h01, h10, ?_, ?_⟩
  · change ∀ᵐ x ∂ν, 0 < (c : ℝ) * (ν₀.rnDeriv ν x).toReal
    filter_upwards [h10.ae_le (Measure.rnDeriv_pos h01), Measure.rnDeriv_lt_top ν₀ ν]
      with x hx hxt
    exact mul_pos (by exact_mod_cast hc) (ENNReal.toReal_pos hx.ne' hxt.ne)
  · intro f g hf hg
    have h := hGreen f g hf hg
    rw [hμ', integral_smul_nnreal_measure, integral_smul_nnreal_measure]
    simp only [inner_smul_right]
    have hflux :
        (∫ x, f x * ((c : ℝ) * (ν₀.rnDeriv ν x).toReal *
            inner ℝ (grad (closure Ω) g x) (normal x)) ∂ν) =
          (c : ℝ) * (∫ x, f x * inner ℝ (grad (closure Ω) g x) (normal x) ∂ν₀) := by
      calc
        _ = ∫ x, (c : ℝ) * ((ν₀.rnDeriv ν x).toReal *
            (f x * inner ℝ (grad (closure Ω) g x) (normal x))) ∂ν := by
              congr 1
              funext x
              ring
        _ = _ := by rw [integral_const_mul, integral_toReal_rnDeriv_mul h01]
    rw [hflux, h]
    change (c : ℝ) * (_ - _) = (c : ℝ) * _ - (c : ℝ) * _
    ring


lemma dilation_measure (d : ℕ) (a : ℝ≥0) :
    changedHausdorff diskDilation d a = (2 : ℝ≥0) ^ d • hausdorff (E 2) d a := by
  ext s hs
  rw [changed_apply diskDilation d a hs, Measure.coe_nnreal_smul_apply,
    hausdorff, Measure.coe_nnreal_smul_apply]
  have himage : diskDilation '' s = (2 : ℝ) • s := by
    change (fun x : E 2 => (2 : ℝ) • x) '' s = _
    rfl
  rw [himage, Measure.hausdorffMeasure_smul₀ (by positivity) (by norm_num : (2 : ℝ) ≠ 0),
    NNReal.rpow_natCast, Real.nnnorm_two]
  rw [Measure.nnreal_smul_coe_apply]
  ac_rfl

lemma disk_smooth : ContDiff ℝ ∞ diskQuadratic := by
  unfold diskQuadratic
  exact contDiff_const.mul (contDiff_norm_sq ℝ)

lemma closure_disk : closure unitDisk = Metric.closedBall (0 : E 2) 1 :=
  closure_ball _ one_ne_zero

lemma disk_uniqueDiff : UniqueDiffOn ℝ (closure unitDisk) := by
  rw [closure_disk]
  apply uniqueDiffOn_convex (convex_closedBall _ _)
  rw [interior_closedBall _ one_ne_zero]
  exact ⟨0, Metric.mem_ball_self zero_lt_one⟩

lemma disk_grad (x : E 2) (hx : x ∈ closure unitDisk) :
    grad (closure unitDisk) diskQuadratic x = x := by
  have hderiv : HasFDerivAt diskQuadratic (innerSL ℝ x) x := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)
    have hs : (1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ x) = innerSL ℝ x := by
      ext y
      simp [two_smul]
      ring
    rw [hs] at h
    exact h
  unfold grad
  rw [hderiv.hasFDerivWithinAt.fderivWithin (disk_uniqueDiff x hx)]
  apply PiLp.ext
  intro i
  change innerSL ℝ x (EuclideanSpace.single i 1) = x i
  rw [innerSL_apply_apply, EuclideanSpace.inner_single_right]
  simp

lemma disk_lap (x : E 2) (hx : x ∈ closure unitDisk) :
    laplacian (closure unitDisk) diskQuadratic x = 2 := by
  have hEq : EqOn (grad (closure unitDisk) diskQuadratic) id (closure unitDisk) :=
    fun y hy => disk_grad y hy
  have hderiv := ((hasFDerivAt_id (𝕜 := ℝ) x).hasFDerivWithinAt.congr hEq (hEq hx)).fderivWithin
    (disk_uniqueDiff x hx)
  unfold laplacian
  rw [hderiv]
  change (∑ i : Fin 2, (EuclideanSpace.single i (1 : ℝ)) i) = 2
  simp

lemma grad_const_disk (x : E 2) : grad (closure unitDisk) (fun _ => 1) x = 0 := by
  unfold grad
  rw [fderivWithin_const_apply]
  apply PiLp.ext
  intro i
  change (0 : E 2 →L[ℝ] ℝ) (EuclideanSpace.single i 1) = 0
  simp

lemma disk_bulk_positive {a : ℝ≥0} (ha : 0 < a) :
    0 < ∫ x in unitDisk, laplacian (closure unitDisk) diskQuadratic x ∂hausdorff (E 2) 2 a := by
  let μ := hausdorff (E 2) 2 a
  have : μ.IsAddHaarMeasure := by
    simpa only [finrank_euclideanSpace_fin] using (scaled_haar (V := E 2) ha)
  have heq :
      (∫ x in unitDisk, laplacian (closure unitDisk) diskQuadratic x ∂μ) =
        ∫ _ in unitDisk, (2 : ℝ) ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet (μ := μ) (s := unitDisk)]
      with x hx
    exact disk_lap x (subset_closure hx)
  change 0 < ∫ x in unitDisk, laplacian (closure unitDisk) diskQuadratic x ∂μ
  rw [heq, integral_const, measureReal_restrict_apply_univ, smul_eq_mul, measureReal_def]
  have hp : 0 < μ unitDisk :=
    Metric.isOpen_ball.measure_pos μ ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have ht : μ unitDisk < (⊤ : ℝ≥0∞) :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      ((isCompact_closedBall (0 : E 2) 1).measure_lt_top (μ := μ))
  exact mul_pos (ENNReal.toReal_pos hp.ne' ht.ne) (by norm_num)

lemma disk_obstruction : UnitDiskFluxObstruction := by
  unfold UnitDiskFluxObstruction
  refine ⟨disk_smooth, ?_, ?_⟩
  · intro x hx
    refine ⟨?_, disk_grad x (frontier_subset_closure hx)⟩
    change x ∈ frontier (Metric.ball (0 : E 2) 1) at hx
    rw [frontier_ball _ one_ne_zero] at hx
    simpa [Metric.mem_sphere, dist_zero_right] using hx
  · intro a b ha hb
    dsimp only
    have hm := dilation_measure 2 a
    have hn := dilation_measure 1 b
    norm_num at hm hn
    rw [hm, hn, Measure.restrict_smul, Measure.restrict_smul]
    refine ⟨rfl, rfl, disk_bulk_positive ha, ?_⟩
    have hz : ∀ (ρ : Measure (E 2)),
        (∫ x, inner ℝ (grad (closure unitDisk) (fun _ => 1) x)
          (grad (closure unitDisk) diskQuadratic x) ∂ρ) = 0 := by
      intro ρ
      simp only [grad_const_disk, inner_zero_left, integral_zero]
    simp only [hz, integral_smul_nnreal_measure]
    have hp := disk_bulk_positive ha
    intro h h'
    change (0 : ℝ) = (2 : ℝ) * _ - (4 : ℝ) * _ at h'
    linarith

end OMA.Aux_mo_391529

theorem OMA.solution : type_of% @OMA.S_mo_391529.main := by
  exact ⟨OMA.Aux_mo_391529.transport, OMA.Aux_mo_391529.disk_obstruction⟩
