import OMAReductions.R_Erdos365_erdos_365_parts_ii_R3
import Mathlib

-- Step Erdos365.erdos_365.parts.ii.R3.H1: hypothesis H1 of reduction Erdos365.erdos_365.parts.ii.R3 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Filter Finset


theorem OMA.solution : OMA.R_Erdos365_erdos_365_parts_ii_R3.H1 := by
  unfold OMA.R_Erdos365_erdos_365_parts_ii_R3.H1
  intro n m hn hnm hm z hz
  have h : (2*n*m+n+m)^2 = (2*z)^2 + (m-n)^2 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm.le
    rw [Nat.add_sub_cancel_left]
    linear_combination 4 * hz
  have hlt : 2*z < 2*n*m+n+m := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    have hp : 0 < (m-n)^2 := pow_pos (by omega) _
    omega
  have hu := Nat.pow_le_pow_left (show 2*z+1 ≤ 2*n*m+n+m by omega) 2
  have hd : (m-n)^2 ≤ 4*n*(m-n) := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  have he := Nat.sub_add_cancel hnm.le
  nlinarith [congrArg (fun t => 4*n*t) he, Nat.mul_le_mul_left (4*n) (show 1 ≤ n by omega),
    Nat.pow_le_pow_left (show 2*z ≤ 2*n*m+n+m-1 by omega) 2]
