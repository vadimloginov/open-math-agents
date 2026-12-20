import OMAReductions.R_arxiv_2305_17864_R1
import Mathlib

-- Step arxiv-2305.17864.R1.H1: hypothesis H1 of reduction arxiv-2305.17864.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_arxiv_2305_17864


theorem OMA.solution : OMA.R_arxiv_2305_17864_R1.H1 := by
  intro h
  have hn := h 2 4 109 (Or.inr rfl) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬ 0 ≤ OMA.S_arxiv_2305_17864.twiceLaguerre 2 4 109) hn
