import Mathlib
-- ID: is-there-a-number-that-is-a-palindrome-in-four-consecutive-n-p-0119
-- UTC: 2026-12-23T21:11:44Z
-- SHA: 9db1b2f79b3d2cda7bc04721d07fb9a874a471f9
-- Model: GPT-6
-- Longer representations remain open.
open Nat
theorem OMA.partial_1 (b n : ℕ) (p : (digits b n).reverse = digits b n)
    (h : Even (digits b n).length) : b + 1 ∣ n := by
  rw [dvd_iff_dvd_ofDigits (b+1) b (-1 : ℤ) (by simp) n, ofDigits_neg_one]
  let dig := (digits b n).map fun n : ℕ => (n : ℤ)
  replace h : Even dig.length := by simpa [dig]
  have e : dig.reverse = dig := by simp [dig, ← List.map_reverse, p]
  refine ⟨0, (?_ : dig.alternatingSum = 0)⟩
  have := dig.alternatingSum_reverse
  rw [e, _root_.pow_succ', h.neg_one_pow, mul_one, neg_one_zsmul] at this
  exact eq_zero_of_neg_eq this.symm

theorem OMA.partial_2 (n b : ℕ) (hn : 1 ≤ n) (hb : 2 ≤ b)
    (p : ∀ i < 4, 2 ≤ (digits (b+i) n).length ∧
      (digits (b+i) n).reverse = digits (b+i) n) : (b+2)^2 ≤ n := by
  by_contra! h
  have d (i : ℕ) (hi : 2 ≤ i) (hi' : i < 4) : b+i+1 ∣ n := by
    apply OMA.partial_1 _ _ (p i hi').2
    have l := (digits_length_le_iff (b := b+i) (k := 2) (by omega) n).2
      (lt_of_lt_of_le h (by gcongr))
    rw [le_antisymm l (p i hi').1]
    exact ⟨1,rfl⟩
  have c : Nat.Coprime (b+2+1) (b+3+1) := Nat.coprime_self_add_right.mpr (by simp)
  have := Nat.le_of_dvd hn (c.mul_dvd_of_dvd_of_dvd (d 2 le_rfl (by decide)) (d 3 (by decide) (by decide)))
  nlinarith
#print axioms OMA.partial_1
#print axioms OMA.partial_2
