import OMAStatements.S_mo_489184
import Mathlib

-- Problem: mo-489184
-- Upstream: https://mathoverflow.net/questions/489184
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_489184
open Finset

theorem B (n m : ℕ) (hm : m ≤ n) :
    ∑ j ∈ range (n + 1), n.choose j ^ 2 * j.choose m = n.choose m * (2 * n - m).choose (n - m) := by
  have e : n + 1 = m + (n - m + 1) := by omega
  rw [e, Finset.sum_range_add]
  rw [Finset.sum_eq_zero (fun j hj => by
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj), mul_zero]), zero_add]
  have V := Nat.add_choose_eq (n - m) n (n - m)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (n - m).choose a * n.choose b)] at V
  rw [show 2 * n - m = n - m + n by omega, V, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mem_range] at ha
  have h1 : n.choose (m + a) * (m + a).choose m = n.choose m * (n - m).choose a := by
    rw [Nat.choose_mul (Nat.le_add_right m a), Nat.add_sub_cancel_left]
  have h2 : n.choose (n - m - a) = n.choose (m + a) := by
    rw [← Nat.choose_symm (by omega : m + a ≤ n)]; congr 1; omega
  rw [h2, pow_two]
  calc n.choose (m + a) * n.choose (m + a) * (m + a).choose m
      = n.choose (m + a) * (n.choose (m + a) * (m + a).choose m) := by ring
    _ = _ := by rw [h1]; ring

theorem A (n i j : ℕ) (hi : i ≤ n) :
    (i + j).choose i = ∑ m ∈ range (n + 1), i.choose m * j.choose m := by
  have V := Nat.add_choose_eq j i i
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => j.choose a * i.choose b)] at V
  have h := Finset.sum_subset (Finset.range_mono (by omega : i + 1 ≤ n + 1))
    (f := fun m => i.choose m * j.choose m) (fun m _ hm => by
      have := Finset.mem_range.not.mp hm
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul])
  rw [add_comm, V, ← h]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mem_range] at ha
  rw [Nat.choose_symm (by omega)]; ring

end OMA.Aux_mo_489184

theorem OMA.solution : type_of% @OMA.S_mo_489184.main := by
  intro n
  have R : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (Nat.choose n i) ^ 2 * (Nat.choose n j) ^ 2 * Nat.choose (i + j) i =
      ∑ m ∈ Finset.range (n + 1), (n.choose m * (2 * n - m).choose (n - m)) *
        (n.choose m * (2 * n - m).choose (n - m)) := by
    calc ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (Nat.choose n i) ^ 2 * (Nat.choose n j) ^ 2 * Nat.choose (i + j) i
        = ∑ i ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          (n.choose i ^ 2 * i.choose m) * (n.choose j ^ 2 * j.choose m) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j hj
          rw [OMA.Aux_mo_489184.A n i j (by rw [Finset.mem_range] at hi; omega), Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m _
          ring
      _ = ∑ m ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          (n.choose i ^ 2 * i.choose m) * (n.choose j ^ 2 * j.choose m) := Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl
          intro m hm
          rw [← Finset.sum_mul_sum,
            OMA.Aux_mo_489184.B n m (by rw [Finset.mem_range] at hm; omega)]
  rw [R, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [show n + 1 - 1 - k = n - k by omega, Nat.choose_symm (by omega),
    show n + (n - k) = 2 * n - k by omega]
  ring
