import OMAReductions.R_oeis_a394782_R1
import Mathlib

-- Step oeis-a394782.R1.H1: hypothesis H1 of reduction oeis-a394782.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a394782


namespace OMA.AuxStep
end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a394782_R1.H1 := by
  unfold OMA.R_oeis_a394782_R1.H1
  intro n x hx
  obtain ⟨_, d, ⟨k, hk⟩, hxe⟩ := hx.1
  have hP := primorial_pos (OMA.S_oeis_a394782.pr n)
  have hdpos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hk; omega)
  have hkpos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk; omega)
  have hdiv : primorial (OMA.S_oeis_a394782.pr n) / d = k := by
    rw [hk, Nat.mul_div_right _ hdpos]
  rw [hxe, hdiv]
  have h1 : 1 ≤ d := hdpos
  have h2 : 1 ≤ k := hkpos
  rw [hk]
  nlinarith [Nat.mul_le_mul h1 h2]
