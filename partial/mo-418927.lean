import OMAStatements.S_mo_418927
-- ID: mo-418927
-- UTC: 2026-12-26T09:22:29Z
-- SHA: 66cb8143291ca14c4c7aa3485e7df61292ffb015
-- Model: GPT-6
-- Necessary restriction on every exact prime power. An infinite family
-- satisfying all the divisibilities simultaneously is still missing.
theorem OMA.partial_1 {p a m : ℕ} (hp : p.Prime) (hc : p.Coprime m)
    (h : (p^(a+1)*m).totient ∣ ∑ d ∈ (p^(a+1)*m).divisors, d) :
    p^a ∣ ∑ d ∈ m.divisors, d := by
  have c := hc.pow_left (a+1)
  rw [Nat.totient_mul c, Nat.totient_prime_pow_succ hp, c.sum_divisors_mul] at h
  have cop : p.Coprime (∑ d ∈ (p^(a+1)).divisors, d) := by
    rw [← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.sigma_one_apply_prime_pow hp, Finset.sum_range_succ']
    simp only [pow_succ', ← Finset.mul_sum, pow_zero]
    rw [add_comm, Nat.coprime_add_mul_left_right]
    exact Nat.coprime_one_right _
  exact (cop.pow_left a).dvd_of_dvd_mul_left
    (dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) h)
