import OMAStatements.S_mo_157952
import Mathlib

-- Problem: mo-157952
-- Upstream: https://mathoverflow.net/questions/157952
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_157952.main := by
  intro G _ _ _ _ _ _ K₀
  refine ⟨inferInstance, MeasureTheory.Measure.haarMeasure_self, ?_⟩
  intro mu _ _
  constructor
  · intro h
    have := MeasureTheory.Measure.haarMeasure_unique mu K₀
    rw [this, h, one_smul]
  · rintro rfl
    exact MeasureTheory.Measure.haarMeasure_self
