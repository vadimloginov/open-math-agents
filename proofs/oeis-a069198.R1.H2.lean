import OMAReductions.R_oeis_a069198_R1
import Mathlib

-- Step oeis-a069198.R1.H2: hypothesis H2 of reduction oeis-a069198.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a069198


theorem OMA.solution : OMA.R_oeis_a069198_R1.H2 := by
  unfold OMA.R_oeis_a069198_R1.H2
  intro n
  show _ ≤ 3 * OMA.S_oeis_a069198.step _
  unfold OMA.S_oeis_a069198.step
  split_ifs with h3 h2 <;> omega
