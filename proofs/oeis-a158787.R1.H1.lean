import OMAReductions.R_oeis_a158787_R1
import Mathlib

-- Step oeis-a158787.R1.H1: hypothesis H1 of reduction oeis-a158787.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a158787


namespace OMA.AuxStep

open OMA.S_oeis_a158787

lemma next_pos (l : List ℕ) : 0 < OMA.S_oeis_a158787.next l := by
  let s := l.getD 1 0 + l.getD 0 0
  let k := s + l.sum + 1
  have hk : k ≤ k * k := Nat.le_mul_of_pos_right k (by unfold k; omega)
  have h : s + l.sum < k * k := lt_of_lt_of_le (Nat.lt_succ_self _) hk
  have hex : {m : ℕ | 0 < m ∧ m ∉ l ∧ IsSquare (s + m)}.Nonempty := by
    refine ⟨k * k - s, by omega, ?_, k, by omega⟩
    intro hm
    have := List.single_le_sum (fun x _ => Nat.zero_le x) _ hm
    omega
  exact (Nat.sInf_mem hex).1

lemma terms_spec (n : ℕ) : (terms n).length = n + 2 ∧ ∀ x ∈ terms n, 0 < x := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    rw [terms]
    refine ⟨by simp [ih.1], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact next_pos _
    · exact ih.2 x hx

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a158787_R1.H1 := by
  unfold OMA.R_oeis_a158787_R1.H1
  intro n hn
  change 1 ≤ n at hn
  change 1 ≤ OMA.S_oeis_a158787.c n
  obtain ⟨hlen, hpos⟩ := OMA.AuxStep.terms_spec n
  have hi : n - 1 < (OMA.S_oeis_a158787.terms n).reverse.length := by
    rw [List.length_reverse, hlen]
    omega
  rw [OMA.S_oeis_a158787.c, if_neg (by omega), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi]
  exact hpos _ (List.mem_reverse.mp (List.getElem_mem hi))
