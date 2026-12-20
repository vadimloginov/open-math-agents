import OMAReductions.R_wp_what_is_the_smallest_skewes_s_number_R1
import Mathlib

-- Step wp-what-is-the-smallest-skewes-s-number.R1.H1: hypothesis H1 of reduction wp-what-is-the-smallest-skewes-s-number.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open intervalIntegral
open OMA.S_wp_what_is_the_smallest_skewes_s_number


theorem OMA.solution : OMA.R_wp_what_is_the_smallest_skewes_s_number_R1.H1 := by
  unfold OMA.R_wp_what_is_the_smallest_skewes_s_number_R1.H1
  intro y hy
  by_contra! h
  unfold OMA.S_wp_what_is_the_smallest_skewes_s_number.skewesNumber at hy
  exact (not_le_of_gt hy) (Nat.sInf_le h)
