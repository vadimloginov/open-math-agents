import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.PowModTotient
-- ID: mo-452005
-- UTC: 2026-12-26T09:17:07Z
-- Source: 9a845704e3f38145661c09b724460d10d418177e
-- Model: GPT-6
-- This excludes common prime factors with the exponent. Infinitude remains open.
theorem OMA.partial_1 (n : ℕ) (hn : 0 < n)
    (hc : (2 ^ n + 1).Coprime (2 ^ n + 1).totient) :
    n.Coprime (2 ^ n + 1) := by
  apply Nat.coprime_of_dvd
  intro p hp hpn hpm
  have ho : Odd p := Odd.of_dvd_nat (by
    obtain ⟨k, hk⟩ := dvd_pow_self (2 : ℕ) hn.ne'
    exact ⟨k, by rw [hk]⟩ : Odd (2 ^ n + 1)) hpm
  obtain ⟨k, rfl⟩ := hpn
  rw [mul_comm p k, pow_mul] at hc hpm
  have hx : ¬ p ∣ 2 ^ k := fun h => hp.not_dvd_one
    ((Nat.dvd_add_right (dvd_pow h hp.ne_zero)).mp hpm)
  have he := Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr hx).symm
  have hcon := he.mul_right (2 ^ k)
  rw [← pow_succ, Nat.totient_prime hp, Nat.sub_add_cancel hp.one_le, one_mul] at hcon
  have hd : p ∣ 2 ^ k + 1 := ((hcon.add_right 1).dvd_iff (dvd_refl p)).mp hpm
  have hs : p ^ 2 ∣ (2 ^ k) ^ p + 1 := by
    have hl := Nat.emultiplicity_pow_add_pow hp ho hd hx ho
    rw [one_pow] at hl
    rw [pow_dvd_iff_le_emultiplicity, hl]
    have aux (a : ℕ) (ha : p ∣ a) : (1 : ℕ∞) ≤ emultiplicity p a := by
      have hh : p ^ 1 ∣ a := by simpa using ha
      simpa using pow_dvd_iff_le_emultiplicity.mp hh
    rw [show (↑(2 : ℕ) : ℕ∞) = 1 + 1 by rfl]
    exact add_le_add (aux _ hd) (aux p (dvd_refl p))
  have ht := Nat.totient_dvd_of_dvd hs
  rw [pow_two, Nat.totient_mul_of_prime_of_dvd hp (dvd_refl p)] at ht
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpm (dvd_trans (dvd_mul_right _ _) ht) hc
#print axioms OMA.partial_1
