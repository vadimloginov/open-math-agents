import Mathlib
-- ID: the-k-fold-erdos-szemeredi-sum-product-conjecture-for-intege-p-0090
-- UTC: 2026-12-23T21:13:50Z
-- SHA: 9db1b2f79b3d2cda7bc04721d07fb9a874a471f9
-- Model: GPT-6
-- It remains to prove the superlinear bound for sets of one sign.
open scoped Pointwise
open Finset
theorem OMA.partial_1 (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (he : (k : ℝ) - ε ≤ 1)
    (A : Finset ℤ) (ha : A.Nonempty) :
    ((k • A).card + (A ^ k).card : ℝ) > 1 * (A.card : ℝ) ^ ((k : ℝ) - ε) := by
  have h : (1 : ℝ) ≤ A.card := by exact_mod_cast ha.card_pos
  have t := Real.rpow_le_rpow_of_exponent_le h he
  rw [Real.rpow_one] at t
  rw [one_mul]
  have s : (A.card : ℝ) ≤ (k • A).card := by
    exact_mod_cast (card_le_card_nsmul (s := A) (n := k) (by omega))
  have p : 0 < (A ^ k).card := (ha.pow).card_pos
  exact lt_of_le_of_lt (t.trans s) (lt_add_of_pos_right _ (by positivity))

theorem OMA.partial_2 (k : ℕ) (r c : ℝ) (hr : 0 ≤ r) (hc : 0 < c)
    (H : ∀ B : Finset ℤ, B.Nonempty → ((∀ x ∈ B, 0 ≤ x) ∨ (∀ x ∈ B, x < 0)) →
      ((k • B).card + (B ^ k).card : ℝ) > c * (B.card : ℝ) ^ r)
    (A : Finset ℤ) (ha : A.Nonempty) :
    ((k • A).card + (A ^ k).card : ℝ) > c / 2 ^ r * (A.card : ℝ) ^ r := by
  have e : ∃ B : Finset ℤ, B ⊆ A ∧ A.card ≤ 2 * B.card ∧
      ((∀ x ∈ B, 0 ≤ x) ∨ (∀ x ∈ B, x < 0)) := by
    have t := A.card_filter_add_card_filter_not (fun x => 0 ≤ x)
    by_cases h : A.card ≤ 2 * (A.filter (fun x => 0 ≤ x)).card
    · exact ⟨_, filter_subset _ _, h, Or.inl fun x hx => (mem_filter.mp hx).2⟩
    · exact ⟨A.filter (fun x => ¬0 ≤ x), filter_subset _ _, by omega,
        Or.inr fun x hx => lt_of_not_ge (mem_filter.mp hx).2⟩
  obtain ⟨B,hb,hs,hsg⟩ := e
  have hp := ha.card_pos
  have ht : (A.card : ℝ) ≤ 2 * B.card := by exact_mod_cast hs
  calc
    c / 2 ^ r * (A.card : ℝ) ^ r ≤ c / 2 ^ r * (2 * (B.card : ℝ)) ^ r := by
      gcongr
    _ = c * (B.card : ℝ) ^ r := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    _ < _ := (H B (card_pos.mp (by omega)) hsg).trans_le (by
      exact add_le_add (by exact_mod_cast card_le_card (nsmul_subset_nsmul_left (n := k) hb))
        (by exact_mod_cast card_le_card (pow_subset_pow_left (n := k) hb)))
#print axioms OMA.partial_1
#print axioms OMA.partial_2
