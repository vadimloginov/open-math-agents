import OMAStatements.S_mo_296312
import Mathlib

-- Problem: mo-296312
-- Upstream: https://mathoverflow.net/questions/296312
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_296312.main := by
  intro α _ μ f hf hm
  exact MeasureTheory.lintegral_iSup hf hm
