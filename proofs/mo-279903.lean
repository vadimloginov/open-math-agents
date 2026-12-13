import OMAStatements.S_mo_279903
import Mathlib

-- Problem: mo-279903
-- Upstream: https://mathoverflow.net/questions/279903
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_279903.main := by
  intro E _ _ _ _ Ric hc hp
  let := FiniteDimensional.proper ℝ E
  obtain ⟨x, hx, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr (by norm_num)) hc.continuousOn
  have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
  have bound : ∀ v : E, Ric x x * ‖v‖ ^ 2 ≤ Ric v v := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    have hn := norm_pos_iff.mpr hv
    have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
      simp [norm_smul, hn.ne']
    have h : Ric x x ≤ Ric (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hmin hu
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg ‖v‖)
      _ = Ric v v := by field_simp
  refine ⟨Ric x x, hp x ?_, bound, ?_⟩
  · intro he
    simp [he] at hx1
  · intro G f hf g v
    simpa only [hf] using bound (f g v)
