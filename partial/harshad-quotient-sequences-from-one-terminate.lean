import OMAStatements.S_harshad_quotient_sequences_from_one_terminate
import Mathlib
-- ID: harshad-quotient-sequences-from-one-terminate
-- UTC: 2026-12-23T21:48:14Z
-- SHA: 8929108a1f3f70ce9d826c3ae696d41d404d0a19
-- Model: GPT-6
open OMA.S_harshad_quotient_sequences_from_one_terminate

-- This forces growing prime powers but does not exclude such growth.
theorem OMA.partial_1 {a : ℕ → ℕ} {b p n : ℕ} (h : IsInfiniteHarshadSeq b a)
    (hp : p.Prime) (hb : b % p = 1) (hn : ¬ a n ≡ 1 [MOD p]) (k : ℕ) :
    p ^ k ∣ a (n + k) := by
  suffices p ^ k ∣ a (n + k) ∧ ¬ a (n + k) ≡ 1 [MOD p] from this.1
  induction k with
  | zero => exact ⟨by simp, hn⟩
  | succ k ih =>
    let d := digitSum b (a (n + k + 1))
    have he : a (n + k + 1) = a (n + k) * d := (h _).2
    have hc : a (n + k) * d ≡ 1 * d [MOD p] := by
      rw [← he, one_mul]
      exact Nat.modEq_digits_sum p b hb _
    have hd : p ∣ d := by
      by_contra ht
      exact ih.2 (hc.cancel_right_of_coprime (hp.coprime_iff_not_dvd.mpr ht))
    rw [Nat.add_succ n k, he, pow_succ]
    refine ⟨mul_dvd_mul ih.1 hd, fun hm => ?_⟩
    have hz := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd (a (n + k)))
    exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (hm.symm.trans hz))
