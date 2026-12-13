import OMAStatements.S_mo_342969
import Mathlib

-- Problem: mo-342969
-- Upstream: https://mathoverflow.net/questions/342969
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_342969.main := by
  intro X _ w θ hw
  dsimp only
  constructor
  · constructor
    simp [MeasureTheory.Measure.sum_apply, hw]
  · intro A hA
    simp only [MeasureTheory.Measure.sum_apply _ hA, MeasureTheory.Measure.smul_apply,
      smul_eq_mul, MeasureTheory.Measure.dirac_apply' _ hA]
