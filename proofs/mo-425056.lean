import OMAStatements.S_mo_425056
import Mathlib

-- Problem: mo-425056
-- Upstream: https://mathoverflow.net/questions/425056
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux425056

open Finset

theorem pascal_partial (N m : ℕ) :
    ∑ i ∈ range (m + 1), (N + 1).choose i
      = ∑ i ∈ range (m + 1), N.choose i + ∑ i ∈ range m, N.choose i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => N.choose i) (m + 1),
      sum_range_succ (fun i => N.choose i) m, Nat.choose_succ_succ']
    ring

theorem coeff_nat (k d : ℕ) :
    ∑ n ∈ range (k + d + 1), n.choose k * 2 ^ (k + d - n)
      = ∑ i ∈ range (d + 1), (k + d + 1).choose i := by
  induction d with
  | zero =>
    simp only [add_zero]
    rw [sum_range_succ, sum_eq_zero]
    · simp
    · intro n hn
      rw [mem_range] at hn
      simp [Nat.choose_eq_zero_of_lt hn]
  | succ d ih =>
    have h1 : ∑ n ∈ range (k + (d + 1) + 1), n.choose k * 2 ^ (k + (d + 1) - n)
        = 2 * ∑ n ∈ range (k + d + 1), n.choose k * 2 ^ (k + d - n)
          + (k + d + 1).choose k := by
      rw [show k + (d + 1) + 1 = (k + d + 1) + 1 by ring, sum_range_succ, mul_sum]
      congr 1
      · apply sum_congr rfl
        intro n hn
        rw [mem_range] at hn
        rw [show k + (d + 1) - n = (k + d - n) + 1 by omega, pow_succ]
        ring
      · rw [show k + (d + 1) - (k + d + 1) = 0 by omega]
        simp
    rw [h1, ih, show k + (d + 1) + 1 = (k + d + 1) + 1 by ring,
      pascal_partial (k + d + 1) (d + 1), sum_range_succ (fun i => (k + d + 1).choose i) (d + 1),
      show (k + d + 1).choose (d + 1) = (k + d + 1).choose k by
        rw [show k + d + 1 = k + (d + 1) by ring, Nat.choose_symm_add]]
    ring

theorem coeff_nat' (K k : ℕ) (hk : k ≤ K) :
    ∑ n ∈ range (K + 1), n.choose k * 2 ^ (K - n)
      = ∑ j ∈ range (K - k + 1), (K + 1).choose (K - k - j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [coeff_nat, show k + d - k = d by omega]
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  congr 1

theorem gen (a : ℕ → ℂ) (K : ℕ) :
    ∑ n ∈ range (K + 1), (1 / (2:ℂ) ^ (n + 1)) * ∑ k ∈ range (n + 1), ((n.choose k : ℂ) * a k)
    = (1 / (2:ℂ) ^ (K + 1)) * ∑ n ∈ range (K + 1), a n *
        ∑ k ∈ range (K - n + 1), (((K + 1).choose (K - n - k) : ℕ) : ℂ) := by
  have step1 : ∀ n ∈ range (K + 1),
      (1 / (2:ℂ) ^ (n + 1)) * ∑ k ∈ range (n + 1), ((n.choose k : ℂ) * a k)
        = ∑ k ∈ range (K + 1), (1 / (2:ℂ) ^ (n + 1)) * ((n.choose k : ℂ) * a k) := by
    intro n hn
    rw [mem_range] at hn
    rw [mul_sum]
    apply sum_subset
    · intro x hx; rw [mem_range] at *; omega
    · intro x _ hx
      rw [mem_range] at hx
      simp [Nat.choose_eq_zero_of_lt (by omega : n < x)]
  rw [sum_congr rfl step1, sum_comm, mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  have hc := congrArg (fun x : ℕ => (x : ℂ)) (coeff_nat' K k (by omega))
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc
  rw [← hc, mul_sum, mul_sum]
  apply sum_congr rfl
  intro n hn
  rw [mem_range] at hn
  have h : (2:ℂ) ^ (K + 1) = 2 ^ (K - n) * 2 ^ (n + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [h]
  field_simp

end OMA.Aux425056

theorem OMA.solution : type_of% @OMA.S_mo_425056.main := by
  intro s K
  congr 1
  simp only [mul_div_assoc]
  exact OMA.Aux425056.gen (fun k => (-1) ^ k / ((k:ℂ) + 1) ^ s) K
