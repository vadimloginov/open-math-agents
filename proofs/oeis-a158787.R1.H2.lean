import OMAReductions.R_oeis_a158787_R1
import Mathlib

-- Step oeis-a158787.R1.H2: hypothesis H2 of reduction oeis-a158787.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a158787


namespace OMA.AuxStep

open OMA.S_oeis_a158787

lemma fresh (l : List ℕ) : OMA.S_oeis_a158787.next l ∉ l := by
  let a := l.getD 1 0 + l.getD 0 0
  let t := a + l.sum + 1
  have ht : a + l.sum < t * t := by
    have h : 1 ≤ t := by unfold t; omega
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right t h)
  have he : {m : ℕ | 0 < m ∧ m ∉ l ∧ IsSquare (a + m)}.Nonempty := by
    refine ⟨t * t - a, by omega, ?_, t, by omega⟩
    intro hm
    have := List.le_sum_of_mem hm
    omega
  exact (Nat.sInf_mem he).2.1

lemma distinct (k : ℕ) : (terms k).Nodup := by
  induction k with
  | zero => simp [terms]
  | succ k ih => exact List.nodup_cons.mpr ⟨fresh _, ih⟩

lemma size (k : ℕ) : (terms k).reverse.length = k + 2 := by
  rw [List.length_reverse]
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih, Nat.add_assoc]

lemma entry (n k : ℕ) (hn : 1 ≤ n) (hk : n ≤ k) :
    c n = (terms k).reverse[n - 1]'(by rw [size]; omega) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [c, if_neg (by omega), List.getD_eq_getElem _ _ (by rw [size]; omega)]
  | succ k hk ih =>
    simp only [terms, List.reverse_cons]
    rw [List.getElem_append_left (by rw [size]; omega)]
    exact ih

end OMA.AuxStep

open OMA.AuxStep in
theorem OMA.solution : OMA.R_oeis_a158787_R1.H2 := by
  intro i hi j hj h
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  rw [entry i (i + j) hi (by omega), entry j (i + j) hj (by omega)] at h
  have hd := List.nodup_reverse.mpr (distinct (i + j))
  have := hd.getElem_inj_iff.mp h
  omega
