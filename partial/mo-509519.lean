import OMAStatements.S_mo_509519
import Mathlib
-- ID: mo-509519
-- UTC: 2026-12-26T09:31:55Z
-- SHA: 3b0aa46e3d183eb2847c2ca14ecf98786ac3a31d
-- Model: GPT-6
-- It remains to exclude the simultaneous first occurrence of an empty
-- open interval of length a and a singleton half-open interval of length 2a.
open Nat OMA.S_mo_509519

theorem OMA.partial_1 (i : ℕ) :
    IsRecord i ↔ ∀ x : ℕ, 2 ≤ x → x < nth Nat.Prime i →
      ∃ y : ℕ, y.Prime ∧ x < y ∧ y < x + gap i := by
  have inf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have mono := Nat.nth_strictMono inf
  constructor
  · intro h x hx hi
    let j := Nat.count Nat.Prime (x+1)
    have hj : j ≤ i := (Nat.count_le_iff_le_nth inf).2 hi
    have low : x+1 ≤ nth Nat.Prime j := Nat.le_nth_count inf _
    have hj0 : 0 < j := (Nat.lt_nth_iff_count_lt inf).2 (by
      rw [Nat.nth_prime_zero_eq_two]; omega)
    have prev : nth Nat.Prime (j-1) < x+1 :=
      (Nat.lt_nth_iff_count_lt inf).1 (show j-1 < j by omega)
    have bound := h (j-1) (by omega)
    unfold gap at bound
    rw [Nat.sub_add_cancel hj0] at bound
    refine ⟨_, Nat.prime_nth_prime j, low, ?_⟩
    unfold gap
    omega
  · intro h j hj
    obtain ⟨y,hy,lo,hi⟩ := h _ (Nat.prime_nth_prime j).two_le (mono hj)
    have k := (Nat.lt_nth_iff_count_lt inf).2 lo
    have le := mono.monotone (show j+1 ≤ Nat.count Nat.Prime y from k)
    rw [Nat.nth_count hy] at le
    unfold gap at *
    omega

theorem OMA.partial_2 (i : ℕ) (h : IsRecord i) :
    IsRecord (i+1) ↔
      Nat.count Nat.Prime (nth Nat.Prime i + 2 * gap i + 1) = i+1+1 := by
  have inf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have mono := Nat.nth_strictMono inf
  have inc : nth Nat.Prime i < nth Nat.Prime (i+1) := mono (Nat.lt_succ_self i)
  have lower : i+1 < Nat.count Nat.Prime (nth Nat.Prime i + 2 * gap i + 1) :=
    (Nat.lt_nth_iff_count_lt inf).2 (by unfold gap; omega)
  constructor
  · intro recd
    have g := recd i (by omega)
    apply le_antisymm _ lower
    apply (Nat.count_le_iff_le_nth inf).2
    unfold gap at *
    omega
  · intro eq
    have b := (Nat.count_le_iff_le_nth inf).1 eq.le
    have g : gap i < gap (i+1) := by
      unfold gap at *
      omega
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
    · exact lt_trans (h j hj') g
    · exact g
