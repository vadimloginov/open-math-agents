import OMAStatements.S_mo_322052
import Mathlib

-- Problem: mo-322052
-- Upstream: https://mathoverflow.net/questions/322052
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Filter Set Topology MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_322052.main := by
  intro L u ux uxx ut gR gL hL hu hut hxx _ _ ht hx he hi hb
  have flux (t : ℝ) :
      (∫ x in (0 : ℝ)..L, u t x) = ∫ s in (0 : ℝ)..t, (gR s - gL s) := by
    have time (x : ℝ) : (∫ s in (0 : ℝ)..t, ut s x) = u t x := by
      have hc : Continuous (fun s => ut s x) :=
        hut.comp (continuous_id.prodMk continuous_const)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => u s x) (fun s _ => ht s x) (hc.intervalIntegrable _ _), hi, sub_zero]
    have space (s : ℝ) : (∫ x in (0 : ℝ)..L, ut s x) = gR s - gL s := by
      simp_rw [he]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := ux s) (fun x _ => hx s x) ((hxx s).intervalIntegrable _ _),
        (hb s).1, (hb s).2]
    have hInt : IntegrableOn ut.uncurry (uIoc 0 t ×ˢ uIoc 0 L) :=
      (hut.continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set
          (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
    simp_rw [← time, ← space]
    exact (intervalIntegral_intervalIntegral_swap hInt).symm
  have bound (f : ℝ → ℝ) (C : ℝ) (h : ∀ x ∈ Icc 0 L, |f x| ≤ C) :
      |∫ x in (0 : ℝ)..L, f x| ≤ C * L := by
    have h' : ∀ x ∈ uIoc 0 L, ‖f x‖ ≤ C := by
      rw [uIoc_of_le hL.le]
      exact fun x hx' => by simpa using h x (Ioc_subset_Icc_self hx')
    simpa [Real.norm_eq_abs, abs_of_pos hL] using
      intervalIntegral.norm_integral_le_of_norm_le_const h'
  refine ⟨flux, ?_, ?_⟩
  · intro C h t ht'
    rw [← flux]
    exact bound _ C (h t ht')
  intro c h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨T, hT⟩ := h (ε / 2 / L) (by positivity)
  filter_upwards [eventually_ge_atTop T] with t ht'
  have hc : Continuous (u t) := hu.comp (continuous_const.prodMk continuous_id)
  have heq : (∫ x in (0 : ℝ)..L, u t x - c) = (∫ x in (0 : ℝ)..L, u t x) - c * L := by
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const]
    simp [mul_comm]
  rw [Real.dist_eq, ← flux, ← heq]
  refine (bound (fun x => u t x - c) _ (hT t ht')).trans_lt ?_
  rw [div_mul_cancel₀ _ hL.ne']
  exact half_lt_self hε
