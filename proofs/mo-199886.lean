import OMAStatements.S_mo_199886
import Mathlib

-- Problem: mo-199886
-- Upstream: https://mathoverflow.net/questions/199886
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_199886.main := by
  intro n m α x v hc h
  obtain ⟨d, hd, hz⟩ := h
  by_contra hn
  let f := fun t : Fin m → ℝ => α x v * α (x + ∑ i, t i • v i) v
  have cf : Continuous f := continuous_const.mul (hc.comp (by fun_prop :
    Continuous (fun t : Fin m → ℝ => x + ∑ i, t i • v i)))
  have hp : 0 < f 0 := by simpa [f] using mul_self_pos.mpr hn
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_lt continuous_const cf) 0 hp
  obtain ⟨e, he, hem⟩ := exists_between (lt_min hd hr)
  let s := Icc (0 : Fin m → ℝ) (fun _ => e)
  have hs : ∀ t ∈ s, 0 < f t := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    refine lt_of_le_of_lt ?_ (lt_min_iff.mp hem).2
    exact (pi_norm_le_iff_of_nonneg he.le).mpr fun i => by
      rw [Real.norm_eq_abs, abs_of_nonneg (ht.1 i)]
      exact ht.2 i
  have hv : 0 < volume s := by
    unfold s
    rw [Real.volume_Icc_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
      (ENNReal.ofReal_pos.mpr (by simpa using he)).ne')
  have hi : 0 < ∫ t in s, f t := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht => (hs t ht).le)
      (cf.continuousOn.integrableOn_compact isCompact_Icc)).mpr ?_
    exact hv.trans_le (measure_mono fun t ht => ⟨(hs t ht).ne', ht⟩)
  have hz' := hz e he (lt_min_iff.mp hem).1
  rw [← show s = univ.pi (fun _ : Fin m => Icc (0 : ℝ) e) from
    (pi_univ_Icc (x := (0 : Fin m → ℝ)) (y := fun _ => e)).symm] at hz'
  unfold f at hi
  rw [integral_const_mul, hz', mul_zero] at hi
  exact lt_irrefl _ hi
