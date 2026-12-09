import OMAStatements.S_mo_161039
import Mathlib

-- Problem: mo-161039
-- Upstream: https://mathoverflow.net/questions/161039
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux161039

open MeasureTheory Set

theorem key {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (m : E) (σ c : ℝ) (hc : 0 ≤ c)
    (S : Set (Metric.sphere (0 : E) 1)) (hS : MeasurableSet S) :
      (μ.withDensity (fun x : E =>
          ENNReal.ofReal (c * Real.exp (-‖x - m‖ ^ 2 / (2 * σ)))))
        {x | x ≠ 0 ∧ ∃ u ∈ S, (u : E) = ‖x‖⁻¹ • x}
      = ∫⁻ u in S, (ENNReal.ofReal (c * Real.exp (-‖m‖ ^ 2 / (2 * σ))) *
          (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1) *
            Real.exp (-(r ^ 2 - 2 * r * inner ℝ m (u : E)) / (2 * σ)))))
        ∂μ.toSphere := by
  set f : E → ENNReal := fun x => ENNReal.ofReal (c * Real.exp (-‖x - m‖ ^ 2 / (2 * σ))) with hf
  set T : Set E := {x | x ≠ 0 ∧ ∃ u ∈ S, (u : E) = ‖x‖⁻¹ • x}
  have hfm : Measurable f := by
    simp only [hf]; fun_prop
  have hT : MeasurableSet T := by
    have : T = {0}ᶜ ∩ (fun x : E => ‖x‖⁻¹ • x) ⁻¹' (Subtype.val '' S) := by
      ext x
      simp only [T, mem_image, mem_preimage, mem_inter_iff, mem_compl_singleton_iff]
      rfl
    rw [this]
    refine (measurableSet_singleton _).compl.inter ?_
    refine (Measurable.smul measurable_norm.inv measurable_id) ?_
    exact (Metric.isClosed_sphere.measurableSet).subtype_image hS
  have h0 : MeasurableSet ({0}ᶜ : Set E) := (measurableSet_singleton _).compl
  let e := homeomorphUnitSphereProd E
  have hmp := μ.measurePreserving_homeomorphUnitSphereProd
  have hpt : ∀ (u : Metric.sphere (0 : E) 1) (r : Ioi (0 : ℝ)),
      T.indicator f (r.1 • (u : E)) = S.indicator (fun u => f (r.1 • (u : E))) u := by
    intro u r
    have hr : 0 < r.1 := r.2
    have hu : ‖(u : E)‖ = 1 := by simp
    have hne : r.1 • (u : E) ≠ 0 := smul_ne_zero hr.ne' (by intro h; simp [h] at hu)
    have hnorm : ‖r.1 • (u : E)‖ = r.1 := by rw [norm_smul, hu, Real.norm_of_nonneg hr.le, mul_one]
    have hdir : ‖r.1 • (u : E)‖⁻¹ • (r.1 • (u : E)) = u := by
      rw [hnorm, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    by_cases huS : u ∈ S
    · rw [indicator_of_mem huS, indicator_of_mem]
      exact ⟨hne, u, huS, hdir.symm⟩
    · rw [indicator_of_notMem huS, indicator_of_notMem]
      rintro ⟨_, v, hv, hv'⟩
      rw [hdir] at hv'
      exact huS (Subtype.ext hv' ▸ hv)
  rw [withDensity_apply _ hT, ← lintegral_indicator hT,
    show ∫⁻ a, T.indicator f a ∂μ = ∫⁻ a in {0}ᶜ, T.indicator f a ∂μ by
      rw [restrict_compl_singleton],
    ← lintegral_subtype_comap h0]
  have step : ∫⁻ y : ({0}ᶜ : Set E), T.indicator f (y : E) ∂(μ.comap Subtype.val)
      = ∫⁻ p, T.indicator f ((e.symm p : E)) ∂(μ.toSphere.prod
          (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
    rw [← hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)]
    simp [e]
  rw [step, lintegral_prod]
  swap
  · refine Measurable.aemeasurable ?_
    exact (hfm.indicator hT).comp (measurable_subtype_coe.comp e.symm.continuous.measurable)
  simp only [e, homeomorphUnitSphereProd_symm_apply_coe, hpt]
  have hin : ∀ u : Metric.sphere (0 : E) 1,
      ∫⁻ r, S.indicator (fun u : Metric.sphere (0 : E) 1 => f (r.1 • (u : E))) u
        ∂(Measure.volumeIoiPow (Module.finrank ℝ E - 1))
      = S.indicator (fun u => ∫⁻ r, f (r.1 • (u : E))
        ∂(Measure.volumeIoiPow (Module.finrank ℝ E - 1))) u := by
    intro u
    by_cases huS : u ∈ S <;> simp [huS]
  simp only [hin]
  rw [lintegral_indicator hS]
  refine lintegral_congr fun u => ?_
  rw [Measure.volumeIoiPow,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (g := fun r : Ioi (0 : ℝ) => f (r.1 • (u : E))) (hfm.comp (by fun_prop))]
  simp only [Pi.mul_apply]
  rw [lintegral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f (r • (u : E))),
    ← lintegral_const_mul']
  swap; · exact ENNReal.ofReal_ne_top
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  have hu : ‖(u : E)‖ = 1 := by simp
  simp only [hf]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ c * Real.exp (-‖m‖ ^ 2 / (2 * σ))),
    ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
  congr 1
  have hsq : ‖r • (u : E) - m‖ ^ 2 = (r ^ 2 - 2 * r * inner ℝ m (u : E)) + ‖m‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, hu, Real.norm_of_nonneg hr.le, inner_smul_left,
      real_inner_comm]
    simp; ring
  rw [hsq]
  have : -((r ^ 2 - 2 * r * inner ℝ m (u : E)) + ‖m‖ ^ 2) / (2 * σ)
      = -‖m‖ ^ 2 / (2 * σ) + -(r ^ 2 - 2 * r * inner ℝ m (u : E)) / (2 * σ) := by ring
  rw [this, Real.exp_add]
  ring

end OMA.Aux161039

theorem OMA.solution : type_of% @OMA.S_mo_161039.main := by
  intro n hn m σ hσ S hS
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn)
  have h := OMA.Aux161039.key (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) m σ
    ((2 * Real.pi * σ) ^ (-(n : ℝ) / 2)) (by positivity) S hS
  rw [finrank_euclideanSpace_fin] at h
  exact h
