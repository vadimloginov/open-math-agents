import OMAStatements.S_mo_349838
import Mathlib

-- ID: mo-349838
-- UTC: 2026-12-22T17:06:22Z
-- SHA: 11a0afe5c518c0ec0c8009419fd920cc2f2042d7
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_mo_349838.main := by
  intro θ _ _
  have hn : (fun _ : ℝ => (1 : ℝ)) ≠ 0 := by
    intro he
    simpa using congrFun he 0
  constructor
  · constructor
    · rintro ⟨f, _, _, _, hf⟩
      simpa using hf 0
    · intro hz
      refine ⟨fun _ => 1, fun _ => rfl, contDiff_const, hn, ?_⟩
      intro h
      rw [intervalIntegral.integral_mul_const, hz, zero_mul]
  · constructor
    · rintro ⟨f, _, _, _, hf⟩
      simpa using hf 0
    · intro hz
      refine ⟨fun _ => 1, fun _ => rfl, ?_, hn, ?_⟩
      · intro x _
        exact analyticAt_const
      · intro h
        rw [intervalIntegral.integral_mul_const, hz, zero_mul]
