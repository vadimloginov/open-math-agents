import OMAStatements.S_mo_300231
import Mathlib

-- Problem: mo-300231
-- Upstream: https://mathoverflow.net/questions/300231
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory ProbabilityTheory OMA.S_mo_300231

theorem OMA.solution : type_of% @OMA.S_mo_300231.main := by
  classical
  let b : HilbertBasis ℕ ℝ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ H)
  let v : H := b 0
  have hv : v ≠ 0 := b.orthonormal.ne_zero 0
  have hp : IsProbabilityMeasure P := by unfold P; infer_instance
  refine ⟨⟨b⟩, hp, ?_, ⟨le_top⟩, 1, one_pos, fun _ _ => 0,
    fun t _ => t • v, fun _ x _ => if x = 0 then 0 else 1,
    fun _ _ => v, fun _ _ _ => 0, ?_, ?_, ?_, ?_⟩
  · constructor
    intro s _
    exact s.to_countable.measurableSet
  · refine ⟨fun _ => rfl, fun _ _ => measurable_const,
      fun _ => continuousOn_const, ?_⟩
    intro s _ t _ _
    constructor
    · simp [P, gaussianReal_zero_var]
    · simp only [MeasurableSpace.comap_const]
      unfold P
      exact indep_bot_left _
  · intro t _ _
    exact ⟨intervalIntegrable_const, by simp [intervalIntegral.integral_const]⟩
  · intro t _ x _
    exact ⟨intervalIntegrable_const, by simp⟩
  · rintro ⟨Z, he, hc⟩
    simp only [Filter.EventuallyEq, P, ae_dirac_eq, Filter.eventually_pure] at he hc
    have h0 := he 0 (by simp)
    have h1 := he 1 (by simp)
    simp [hv] at h0 h1
    obtain ⟨t, ht, hm⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hc
      (show (1 / 2 : ℝ) ∈ Set.Icc (Z 0 PUnit.unit) (Z 1 PUnit.unit) by
        rw [← h0, ← h1]
        norm_num)
    have h := he t ht
    change Z t PUnit.unit = 1 / 2 at hm
    rw [hm] at h
    split at h <;> norm_num at h
