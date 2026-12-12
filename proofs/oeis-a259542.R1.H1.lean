import OMAReductions.R_oeis_a259542_R1
import Mathlib

-- Step oeis-a259542.R1.H1: hypothesis H1 of reduction oeis-a259542.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a259542


namespace OMA.AuxStep

open OMA.S_oeis_a259542

theorem odd_last (n : ℕ) : Odd ((pre n).getLastD 0) := by
  induction n with
  | zero => exact odd_one
  | succ n ih =>
    let p := pre n
    let x := p.getLastD 0
    let s := {m : ℕ | 0 < m ∧ m ∉ p ∧ ∃ k : ℕ, x + m = k * (k + 1)}
    have hs : s.Nonempty := by
      let k := x + p.sum + 1
      have hk : x + p.sum < k * (k + 1) := by
        rw [mul_add, mul_one]
        dsimp [k]
        omega
      refine ⟨k * (k + 1) - x, by omega, ?_, k, by omega⟩
      intro hm
      have := List.le_sum_of_mem hm
      omega
    obtain ⟨_, _, k, he⟩ := Nat.sInf_mem hs
    rw [pre, List.getLastD_concat]
    change Odd (sInf s)
    have h : Even (x + sInf s) := he.symm ▸ Nat.even_mul_succ_self k
    exact (Nat.even_add'.mp h).mp ih

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a259542_R1.H1 := by
  intro n _
  exact OMA.AuxStep.odd_last (n - 1)
