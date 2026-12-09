import OMAStatements.S_mo_137395
import Mathlib

-- Problem: mo-137395
-- Upstream: https://mathoverflow.net/questions/137395
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux137395
open OMA.S_mo_137395

theorem T0 (k n : ℕ) : tensorPowDim degOneDim k n = if n = k then 1 else 0 := by
  induction k generalizing n with
  | zero => simp [tensorPowDim]
  | succ k ih =>
    simp only [tensorPowDim, degOneDim, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' (Finset.range (n + 1)) 1]
    simp only [Finset.mem_range, ih]
    split_ifs <;> omega

theorem R0 (n : ℕ) (hn : 1 ≤ n) : redTensorDim degOneDim n = 1 := by
  unfold redTensorDim
  simp only [T0]
  rw [Finset.sum_ite_eq]
  simp [hn]

theorem R0' (n : ℕ) : redTensorDim degOneDim n = if 1 ≤ n then 1 else 0 := by
  split_ifs with h
  · exact R0 n h
  · have : n = 0 := by omega
    subst this; rfl

theorem T1_zero (k : ℕ) : tensorPowDim (redTensorDim degOneDim) (k + 1) 0 = 0 := by
  simp [tensorPowDim, R0']

theorem T1_rec (k n : ℕ) : tensorPowDim (redTensorDim degOneDim) (k + 1) n =
    ∑ i ∈ Finset.range n, tensorPowDim (redTensorDim degOneDim) k (n - (i + 1)) := by
  rw [tensorPowDim, Finset.sum_range_succ']
  simp [R0']

theorem T1 (k n : ℕ) : tensorPowDim (redTensorDim degOneDim) (k + 1) (n + 1) = n.choose k := by
  induction n generalizing k with
  | zero =>
    rw [T1_rec]
    cases k with
    | zero => simp [tensorPowDim]
    | succ k => simp [T1_zero]
  | succ n ih =>
    have pascal : ∀ j, tensorPowDim (redTensorDim degOneDim) (j + 1) (n + 2) =
        tensorPowDim (redTensorDim degOneDim) (j + 1) (n + 1) +
        tensorPowDim (redTensorDim degOneDim) j (n + 1) := by
      intro j
      rw [T1_rec, T1_rec, Finset.sum_range_succ']
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; omega
    cases k with
    | zero =>
      rw [pascal, ih 0]
      simp [tensorPowDim]
    | succ k =>
      rw [pascal, ih (k + 1), ih k, Nat.choose_succ_succ, add_comm]

theorem R1 (n : ℕ) : redTensorDim (redTensorDim degOneDim) (n + 1) = 2 ^ n := by
  unfold redTensorDim
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  rw [show n + 1 + 1 - 1 = n + 1 by omega, ← Nat.sum_range_choose]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [add_comm 1 k]
  exact T1 k n

end OMA.Aux137395

open OMA.Aux137395 OMA.S_mo_137395 in
theorem OMA.solution : type_of% @OMA.S_mo_137395.main := by
  refine ⟨R0, fun n hn => ?_, fun h => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [R1]; simp
  · have := congrFun h 2
    rw [R1 1, R0 2 (by norm_num)] at this
    norm_num at this
