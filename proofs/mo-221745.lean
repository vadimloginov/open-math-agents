import OMAStatements.S_mo_221745
import Mathlib

-- Problem: mo-221745
-- Upstream: https://mathoverflow.net/questions/221745
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_221745

namespace OMA.Aux_mo_221745

lemma factor (n : Nat) (hn : 1 ≤ n) :
    2 ^ v2Nat n * oddPartNat n = n ∧ oddPartNat n % 2 = 1 ∧
    ∀ v m : Nat, 2 ^ v * m = n → m % 2 = 1 → v = v2Nat n ∧ m = oddPartNat n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [v2Nat, oddPartNat]
    by_cases h : n = 0 ∨ n % 2 = 1
    · rw [dif_pos h, dif_pos h]
      refine ⟨by simp, by omega, ?_⟩
      rintro (_ | v) m e hm
      · simp at e
        exact ⟨rfl, e⟩
      · rw [pow_succ', mul_assoc] at e
        omega
    · rw [dif_neg h, dif_neg h]
      obtain ⟨e, ho, hu⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨?_, ho, ?_⟩
      · rw [pow_add, pow_one, mul_assoc, e]
        omega
      rintro (_ | v) m eq hm
      · simp at eq
        omega
      · rw [pow_succ', mul_assoc] at eq
        obtain ⟨hv, he⟩ := hu v m (by omega) hm
        exact ⟨by omega, he⟩

lemma mapped (l : List Nat) (hl : ∀ a ∈ l, 1 ≤ a) :
    l.map (fun a => 2 ^ v2Nat a * oddPartNat a) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, (factor a (hl a (by simp))).1, ih (by aesop)]

lemma plus (x y : Int) : redInt2 (x + y) = xor (redInt2 x) (redInt2 y) := by
  unfold redInt2
  rw [Int.add_emod]
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> decide

lemma times (x y : Int) : redInt2 (x * y) = (redInt2 x && redInt2 y) := by
  unfold redInt2
  rw [Int.mul_emod]
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> decide

lemma conjInv : ∀ P Q : Mat2F2, mat2F2Mul P Q = mat2F2Id → ∀ A : Mat2F2,
    mat2F2Tr (mat2F2Mul (mat2F2Mul P A) Q) = mat2F2Tr A ∧
    mat2F2Det (mat2F2Mul (mat2F2Mul P A) Q) = mat2F2Det A := by
  decide +kernel

lemma orders : ∀ M : Mat2F2, mat2F2Det M = true →
      (mat2F2Tr M = false → mat2F2Mul M M = mat2F2Id) ∧
      (mat2F2Tr M = true → M ≠ mat2F2Id ∧ mat2F2Pow M 3 = mat2F2Id) ∧
      mat2F2Pow M 6 = mat2F2Id := by
  decide +kernel

lemma comm : ∀ A B : Mat2F2, mat2F2Det A = true → mat2F2Det B = true →
    mat2F2Tr A = false → mat2F2Tr B = false → mat2F2Tr (mat2F2Mul A B) = false →
    mat2F2Mul A B = mat2F2Mul B A := by
  decide +kernel

end OMA.Aux_mo_221745

open OMA.Aux_mo_221745

theorem OMA.solution : type_of% @OMA.S_mo_221745.main := by
  refine ⟨⟨factor, ?_⟩, ⟨by decide, ?_, ?_, fun P Q A h => conjInv P Q h A⟩, orders, ?_⟩
  · intro a b ha hb e
    rwa [mapped a ha, mapped b hb]
  · intro A B
    simp only [redMat2, mat2ZMul, mat2F2Mul, plus, times]
  · intro A
    have neg (x : Int) : redInt2 (-x) = redInt2 x := by
      unfold redInt2
      congr 1
      omega
    simp only [mat2F2Tr, mat2F2Det, redMat2, mat2ZTr, mat2ZDet, sub_eq_add_neg,
      plus, neg, times, and_self]
  · intro G mul ρ hom det
    refine ⟨fun ht => ⟨fun g => (orders _ (det g)).1 (ht g), ?_⟩,
      fun g => (orders _ (det g)).2.1⟩
    intro g h
    apply comm _ _ (det g) (det h) (ht g) (ht h)
    rw [← hom]
    exact ht _
