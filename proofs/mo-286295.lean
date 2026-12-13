import OMAStatements.S_mo_286295
import Mathlib

-- Problem: mo-286295
-- Upstream: https://mathoverflow.net/questions/286295
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory Filter

theorem OMA.solution : type_of% @OMA.S_mo_286295.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    specialize h 1
    norm_num at h
  · intro u
    split_ifs <;> linarith! (config := { splitNe := true })
  intro t C ht hi ho hc hz
  have bound : ∀ ε > 0, ∫ s in Set.Icc 0 t, ∫ u in Set.Icc 0 t, C ε s u ≤ 2 * ε * t := by
    intro ε he
    have hcst (a : ℝ) : IntegrableOn (fun _ : ℝ => a) (Set.Icc 0 t) :=
      integrableOn_const (isCompact_Icc.measure_lt_top.ne)
    refine le_trans (setIntegral_mono_on (ho ε he) (hcst (2 * ε)) measurableSet_Icc ?_) ?_
    · intro s hs
      let I := Set.Icc (s - ε) (s + ε)
      have hm : MeasurableSet I := measurableSet_Icc
      refine le_trans (setIntegral_mono_on (hi ε he s hs) ((hcst 1).indicator hm)
        measurableSet_Icc ?_) ?_
      · intro u _
        by_cases hu : u ∈ I
        · rw [Set.indicator_of_mem hu]
          exact hc ε he s u
        · rw [Set.indicator_of_notMem hu, hz ε he s u (by
            by_contra! h
            obtain ⟨h₁, h₂⟩ := abs_lt.mp h
            exact hu ⟨by linarith, by linarith⟩)]
      · rw [setIntegral_indicator hm, setIntegral_const, smul_eq_mul, mul_one]
        refine (measureReal_mono (Set.inter_subset_right (s := Set.Icc 0 t) (t := I))
          (isCompact_Icc.measure_lt_top.ne)).trans ?_
        unfold I
        rw [Real.volume_real_Icc]
        exact max_le (by linarith) (by linarith)
    · rw [setIntegral_const, Real.volume_real_Icc, sub_zero, max_eq_left ht, smul_eq_mul,
        mul_comm t]
  refine ⟨bound, fun hn => ?_⟩
  have lim : Tendsto (fun ε : ℝ => 2 * ε * t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h : Continuous (fun ε : ℝ => 2 * ε * t) := by fun_prop
    simpa only [mul_zero, zero_mul] using (h.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (eventually_mem_set.mpr self_mem_nhdsWithin |>.mono hn)
    (eventually_mem_set.mpr self_mem_nhdsWithin |>.mono bound)
