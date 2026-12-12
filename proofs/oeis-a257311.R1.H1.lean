import OMAReductions.R_oeis_a257311_R1
import Mathlib

-- Step oeis-a257311.R1.H1: hypothesis H1 of reduction oeis-a257311.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a257311


namespace OMA.AuxStep

open OMA.S_oeis_a257311

lemma valid (k : ℕ) :
    4 ∈ terms k ∧ (terms k).headD 0 ≠ 4 ∧ (terms k).headD 0 ∈ terms k ∧
    ∀ x ∈ terms k, Nat.Prime (x - 2) := by
  induction k with
  | zero =>
    simp [terms, Nat.prime_two, Nat.prime_three]
  | succ k ih =>
    obtain ⟨four, ne, mem, allp⟩ := ih
    let q := (terms k).headD 0
    have hp : Nat.Prime (q - 2) := allp _ mem
    have hq : 2 ≤ q := by have := hp.two_le; omega
    have odd : Odd q := by
      rw [Nat.odd_iff]
      change q ≠ 4 at ne
      rcases hp.eq_two_or_odd with h | h <;> omega
    obtain ⟨p, gt, prime, cong⟩ := Nat.forall_exists_prime_gt_and_modEq
      (terms k).sum (show q ≠ 0 by omega)
      ((Nat.coprime_self_sub_left hq).mpr (Nat.coprime_two_left.mpr odd))
    have div : q ∣ p + 2 := by
      have e := cong.add_right 2
      rw [Nat.sub_add_cancel hq] at e
      exact Nat.dvd_of_mod_eq_zero (Eq.trans e (Nat.mod_self q))
    have spec : 2 ≤ OMA.S_oeis_a257311.next (terms k) ∧
        Nat.Prime (OMA.S_oeis_a257311.next (terms k) - 2) ∧
        OMA.S_oeis_a257311.next (terms k) ∉ terms k ∧
        1 < Nat.gcd (OMA.S_oeis_a257311.next (terms k)) q := by
      unfold OMA.S_oeis_a257311.next
      apply Nat.sInf_mem (s := {m : ℕ | 2 ≤ m ∧ (m - 2).Prime ∧ m ∉ terms k ∧
        1 < Nat.gcd m q})
      refine ⟨p + 2, by omega, by simpa using prime, ?_, ?_⟩
      · intro h
        have := List.le_sum_of_mem h
        omega
      · exact lt_of_lt_of_le (show 1 < q by omega)
          (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd div dvd_rfl))
    rw [terms]
    refine ⟨List.mem_cons_of_mem _ four, ?_, List.mem_cons_self, ?_⟩
    · intro h
      change OMA.S_oeis_a257311.next (terms k) = 4 at h
      apply spec.2.2.1
      rw [h]
      exact four
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact spec.2.1
      · exact allp x h

end OMA.AuxStep

open OMA.S_oeis_a257311 in
theorem OMA.solution : OMA.R_oeis_a257311_R1.H1 := by
    intro n hn
    change 1 ≤ n at hn
    change Nat.Prime (a n - 2)
    have len (k : ℕ) : (terms k).length = k + 2 := by
      induction k with
      | zero => rfl
      | succ k ih => simp [terms, ih]
    have bound : n - 1 < (terms n).reverse.length := by
      rw [List.length_reverse, len]
      omega
    rw [a, if_neg (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem bound]
    exact (OMA.AuxStep.valid n).2.2.2 _ (List.mem_reverse.mp (List.getElem_mem bound))
