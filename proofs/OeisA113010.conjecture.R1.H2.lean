import OMAReductions.R_OeisA113010_conjecture_R1
import Mathlib

-- Step OeisA113010.conjecture.R1.H2: hypothesis H2 of reduction OeisA113010.conjecture.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : OMA.R_OeisA113010_conjecture_R1.H2 := by
  unfold OMA.R_OeisA113010_conjecture_R1.H2
  constructor <;> norm_num
