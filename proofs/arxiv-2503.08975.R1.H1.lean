import OMAReductions.R_arxiv_2503_08975_R1
import Mathlib

-- Step arxiv-2503.08975.R1.H1: hypothesis H1 of reduction arxiv-2503.08975.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_arxiv_2503_08975


theorem OMA.solution : OMA.R_arxiv_2503_08975_R1.H1 := by
  unfold OMA.R_arxiv_2503_08975_R1.H1
  rw [Finset.disjoint_iff_ne]
  decide +kernel
