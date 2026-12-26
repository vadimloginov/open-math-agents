import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.NumberTheory.PowModTotient
-- ID: mo-315828
-- UTC: 2026-12-26T09:15:30Z
-- Source: 9a845704e3f38145661c09b724460d10d418177e
-- Model: GPT-6
-- Missing: produce a separating modulus for every possible prime exponent.
theorem OMA.partial_1 (n b e : ℕ) (hb : 2 ≤ b) (he : 2 ≤ e)
    (h : Fintype.card (Nat.Partition n) = b ^ e) :
    ∃ q : ℕ, q.Prime ∧ q ∣ e ∧ 2 ^ q ≤ Fintype.card (Nat.Partition n) ∧
      ∀ m : ℕ, 1 < m → (Fintype.card (Nat.Partition n)).Coprime m →
        q ∣ m.totient → Fintype.card (Nat.Partition n) ^ (m.totient / q) % m = 1 := by
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (show e ≠ 1 by omega)
  rw [h]
  refine ⟨q, hq, hd, le_trans (Nat.pow_le_pow_left hb q)
    (Nat.pow_le_pow_right (by omega) (Nat.le_of_dvd (by omega) hd)), ?_⟩
  obtain ⟨k, hk⟩ := hd
  rw [hk, mul_comm q k, pow_mul]
  intro m hm hc hd'
  rw [← pow_mul, Nat.mul_div_cancel' hd']
  exact Nat.pow_totient_mod_eq_one hm
    (Nat.Coprime.of_dvd_left (dvd_pow_self _ hq.ne_zero) hc)
#print axioms OMA.partial_1
