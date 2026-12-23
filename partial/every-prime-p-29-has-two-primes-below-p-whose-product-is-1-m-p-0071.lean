import OMAStatements.S_every_prime_p_29_has_two_primes_below_p_whose_product_is_1_m_p_0071
import Mathlib
-- ID: every-prime-p-29-has-two-primes-below-p-whose-product-is-1-m-p-0071
-- UTC: 2026-12-23T21:11:08Z
-- SHA: e7a1179ed3e106d4a1f8bfcbca7f833f9f5f17d0
-- Model: unknown
-- It remains to produce a suitable k for every prime p > 29.
-- Above the square root of p it suffices to find a composite p*k+1
-- with no prime divisor at most k.

open OMA.S_every_prime_p_29_has_two_primes_below_p_whose_product_is_1_m_p_0071

theorem OMA.partial_1 (p : ℕ) (hp : 2 ≤ p) :
    1 ≤ R p ↔ ∃ k : ℕ, 0 < k ∧ k < p ∧ k < (p*k+1).minFac ∧
      ((p*k+1) / (p*k+1).minFac).Prime := by
  unfold R
  rw [Nat.succ_le_iff, Finset.card_pos]
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    obtain ⟨hab,hm⟩ := Finset.mem_filter.mp h
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hab
    obtain ⟨la,pa⟩ := Nat.mem_primesBelow.mp h₁
    obtain ⟨lb,pb⟩ := Nat.mem_primesBelow.mp h₂
    change a*b ≡ 1 [MOD p] at hm
    change a < p at la
    change b < p at lb
    change a.Prime at pa
    change b.Prime at pb
    have big : 1 < a*b := by nlinarith [pa.two_le,pb.two_le]
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' big.le).mp hm.symm
    have eq : p*k+1 = a*b := by omega
    have kl : 0 < k := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at eq; omega
    have ka : k < a := by nlinarith
    have kb : k < b := by nlinarith
    refine ⟨k,kl,ka.trans la,?_⟩
    rw [eq]
    have pm := Nat.minFac_prime big.ne'
    rcases pm.dvd_mul.mp (Nat.minFac_dvd (a*b)) with h|h
    · rw [(Nat.prime_dvd_prime_iff_eq pm pa).mp h, Nat.mul_div_cancel_left _ pa.pos]
      exact ⟨ka,pb⟩
    · rw [(Nat.prime_dvd_prime_iff_eq pm pb).mp h, Nat.mul_div_cancel _ pb.pos]
      exact ⟨kb,pa⟩
  · rintro ⟨k,hk,lk,ha,pb⟩
    let a := (p*k+1).minFac
    let b := (p*k+1)/a
    change k < a at ha
    change b.Prime at pb
    have pa : a.Prime := Nat.minFac_prime (by nlinarith)
    have eq : a*b = p*k+1 := Nat.mul_div_cancel' (Nat.minFac_dvd _)
    have ab : a ≤ b := Nat.minFac_le_of_dvd pb.two_le (show b ∣ p*k+1 by rw [← eq]; exact dvd_mul_left _ _)
    have lb : b < p := by nlinarith
    refine ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Nat.mem_primesBelow.mpr ⟨ab.trans_lt lb,pa⟩,Nat.mem_primesBelow.mpr ⟨lb,pb⟩⟩,?_⟩⟩
    change a*b ≡ 1 [MOD p]
    rw [eq]
    exact ((Nat.modEq_iff_dvd' (Nat.le_add_left 1 (p*k))).mpr
      (by rw [Nat.add_sub_cancel]; exact dvd_mul_right _ _)).symm

theorem OMA.partial_2 (p k : ℕ) (hp : 2 ≤ p) (hk : k < p) (hs : p ≤ k^2)
    (hc : ¬ (p*k+1).Prime) (hr : k < (p*k+1).minFac) : 1 ≤ R p := by
  have kl : 0 < k := by nlinarith
  refine (OMA.partial_1 p hp).mpr ⟨k,kl,hk,hr,?_⟩
  let a := (p*k+1).minFac
  let b := (p*k+1)/a
  change k < a at hr
  change b.Prime
  have eq : a*b = p*k+1 := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have bp : 0 < b := by nlinarith
  have bn : b ≠ 1 := by
    intro h
    have e : a = p*k+1 := by simpa [h] using eq
    exact hc (e ▸ (show a.Prime from Nat.minFac_prime (by nlinarith)))
  have lb : b < p := by nlinarith
  by_contra h
  have div : b.minFac ∣ p*k+1 := dvd_trans (Nat.minFac_dvd b)
    (by rw [← eq]; exact dvd_mul_left _ _)
  have le : a ≤ b.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime bn).two_le div
  nlinarith [Nat.minFac_sq_le_self bp h]
