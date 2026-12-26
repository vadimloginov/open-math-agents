import Mathlib
-- ID: mo-504184
-- UTC: 2026-12-26T09:32:38Z
-- SHA: 3b0aa46e3d183eb2847c2ca14ecf98786ac3a31d
-- Model: GPT-6
-- The remaining issue is to exclude bad prime factors above B as well.
theorem OMA.partial_1 (B : ℕ) :
    ∃ x : ℕ, B < x ∧ (∀ q : ℕ, q.Prime → q ≤ B → ¬ q ∣ x^2 + 1) ∧
      ∃ p : ℕ, B < p ∧ p.Prime ∧ p % 12 = 5 ∧ p ∣ x^2 + 1 := by
  obtain ⟨p, hB, hp, hm⟩ := Nat.forall_exists_prime_gt_and_modEq B
    (q := 12) (a := 5) (by decide) (by decide)
  change p % 12 = 5 % 12 at hm
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  let f := B.factorial
  have hf : (f : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => (Nat.not_le.mpr hB) ((hp.dvd_factorial).mp h)
  let a := (r / (f : ZMod p)).val
  let x := (a + p) * f
  refine ⟨x, lt_of_lt_of_le (show B < a + p by omega)
    (Nat.le_mul_of_pos_right _ (Nat.factorial_pos B)), ?_, p, hB, hp, hm, ?_⟩
  · intro q hq hle hd
    have hx : q ∣ x := dvd_mul_of_dvd_right (Nat.dvd_factorial hq.pos hle) _
    exact hq.not_dvd_one ((Nat.dvd_add_right (dvd_pow hx (by decide : 2 ≠ 0))).mp hd)
  · rw [← ZMod.natCast_eq_zero_iff]
    have hx : (x : ZMod p) = r := by
      simp [x, a, div_mul_cancel₀ _ hf]
    push_cast
    rw [hx, pow_two, ← hr, neg_add_cancel]
