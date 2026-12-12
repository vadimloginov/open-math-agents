import OMAReductions.R_oeis_a259542_R1
import Mathlib

-- Step oeis-a259542.R1.H2: hypothesis H2 of reduction oeis-a259542.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a259542


namespace OMA.AuxStep
open OMA.S_oeis_a259542

lemma earlier (i n : ℕ) (h : i ≤ n) : (pre i).getLastD 0 ∈ pre n := by
  induction n, h using Nat.le_induction with
  | base =>
    cases i with
    | zero => simp [pre]
    | succ i => simp [pre]
  | succ n _ ih =>
    rw [pre]
    exact List.mem_append_left _ ih

lemma fresh (p : List ℕ) :
    sInf {m : ℕ | 0 < m ∧ m ∉ p ∧ ∃ k : ℕ, p.getLastD 0 + m = k * (k + 1)} ∉ p := by
  suffices h : {m : ℕ | 0 < m ∧ m ∉ p ∧ ∃ k : ℕ, p.getLastD 0 + m = k * (k + 1)}.Nonempty from
    (Nat.sInf_mem h).2.1
  let k := p.sum + p.getLastD 0 + 1
  have hk : k ≤ k * (k + 1) := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨k * (k + 1) - p.getLastD 0, by omega, ?_, k, by omega⟩
  intro hm
  have := List.le_sum_of_mem hm
  omega

lemma unequal {i j : ℕ} (h : i < j) : (pre i).getLastD 0 ≠ (pre j).getLastD 0 := by
  obtain _ | n := j
  · omega
  simp [pre]
  intro e
  apply fresh (pre n)
  have hm := earlier i n (by omega)
  simp at hm ⊢
  exact e ▸ hm

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a259542_R1.H2 := by
  intro i hi j hj e
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  rcases lt_trichotomy (i - 1) (j - 1) with h | h | h
  · exact (OMA.AuxStep.unequal h e).elim
  · omega
  · exact (OMA.AuxStep.unequal h e.symm).elim
